import Statutes.Source

/-! # Highways, motor-vehicles, ports, inland-shipping, and postal statutes

Exact statutory age thresholds, speed/weight/licence/survey validity periods, port-trust
governance/quorums/terms, notice/appeal/limitation clocks, and offence/penalty ceilings across
six major federal highways, motor-vehicles, ports, inland-shipping, and postal statutes, each
rule anchored directly above its definition to the cited page of its official primary-source PDF:

1. **National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)** — extends to the whole
   of Pakistan (s. 1(2), p. 6); covers national highways and motorways: driver minimum/maximum
   ages (`18`/`21`/`60`), heavy-transport 3-year prerequisite, licence currency (`1`/`5` years),
   renewal/appeal/disqualification clocks, registration/fitness clocks, accident/citation/
   compensation clocks, 2-year demerit-point thresholds (`> 10` warning, `> 20` suspension),
   Fifth Schedule speed limits, Sixth Schedule axle/gross weight & tyre pressure limits, and
   Chapter VI / Tenth / Twelfth Schedule penalties.
2. **Provincial Motor Vehicles Ordinance, 1965 (West Pakistan Ordinance XIX of 1965)** —
   promulgated by the Governor of West Pakistan under Article 79(1) of the 1962 Constitution
   and adapted by the Federal Adaptation of Laws Order, 1975 (P.O. No. 4 of 1975); s. 1(2) as
   printed says `"It extends to the whole of Pakistan"` (p. 8). The cited official edition also
   prints federal amendments expressly restricted to the Islamabad Capital Territory (including
   ss. 7A, 47A and the Thirteenth Schedule by Act XXV of 2017; s. 116A by Ord. XLI of 2001 and
   Act IX of 2013; and s. 101-A by Act XXXII of 2026) as well as s. 112AA (Act LIII of 2021).
   Any later provincial amendments outside this federal print are outside this model.
3. **Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)** — vests the Port of Karachi in
   "The Trustees of the Port of Karachi", amended up to Ordinance XXXI of 2000 and Ordinance
   XXX of 2001: 11-member Board of Trustees, 2-year trustee terms, 1-year Vice-Chairman, quorum
   (`≥ 4` for Board, `≥ 2/3` for committees) and casting vote, disqualifications and vacation,
   contract/lease sanction thresholds, 19/20 municipal property tax ratio, wharf/warehouse/
   unclaimed-goods/auction/distraint clocks, budget/audit clocks, 1-month notice & 6-month suit
   limitation (s. 87), and penalty ceilings up to Rs. 10,000,000 for marine pollution.
4. **Ports Act, 1908 (Act XV of 1908)** — extends to First Schedule ports (Karachi and
   Mohammad bin-Qasim in Part III) and ports extended by notification (s. 1(2), p. 4): 60-day
   commencement delay for port-due/hospital-due increases, ballast (≤ 3/4), non-cargo (≤ 1/2),
   and yacht/stress-of-weather (0) port-due rules, First Schedule rates and frequencies,
   pilotage (`≥ 200` / `100 < t < 200` tons) vs fire-pump (`> 200` tons) thresholds (where
   specially extended), arrival
   report (`24 hours`), distraint/sale (`5 days`), wreck recovery (`+20%`, `6 months`, `3 years`),
   and vessel-master/port offence ceilings (ss. 6(3), 8–32, 39–62).
5. **Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)** — extends to the whole
   of Pakistan (s. 1(2), p. 6): survey declaration (`14 days`, Rs. 5/day delay forfeiture),
   certificate of survey validity (`1 year` or shorter stated period), second survey (`2`
   surveyors, `≤ 2×` fee), registry surrender (`10 days`), nominal horse-power certificate tiers
   (`< 40`, `40..99`, `≥ 100` NHP, plus `≤ 170` NHP s. 22A licences subject to stated cap,
   vessel/voyage applicability and underlying-certificate currency, and s. 28 Provincial
   Government orders requiring Act certificates from MSA holders), Court of Investigation
   (`2..4` members, `2` assessors, `48-hour` witness detention cap), Inland Waterways Control
   Board (`3` members), Schedules I & IA tonnage fee tiers, and Chapter VII / s. 74E penalties.
6. **Post Office Act, 1898 (Act VI of 1898)** — extends to the whole of Pakistan and applies
   to all citizens of Pakistan and persons in the service of Government wherever they may be
   (s. 1(2), p. 6): exclusive Federal Government privilege over letters and postcards and its
   three exceptions & collection proviso (s. 4), express carrier/vessel/aircraft prohibitions
   (s. 5), registered newspaper `31-day` publication interval (s. 9(2)), `2-month` detained-
   article release applications (s. 27B(3)), insured-article double compensation cap (s. 33),
   `1-year` undelivered-property detention (s. 39(b)), unclaimed money-order forfeiture bar
   (s. 44(2)), substantive immunity for wrong payment of a money order occurring after 1 year
   from issue (s. 48(d)), and postal-officer and general offences (ss. 49–70, 72, 74(2)).

Conventions. Elapsed clocks use natural numbers with explicit chronological lower bounds
(`trigger ≤ action`) where calendar timestamps are compared; ages are completed years; prison
ceilings are converted to months (`1 year = 12 months`). Every definition models only the
quoted primary-source text, not subordinate rules or unprinted amendments.

## Primary-source findings & anomalies verified directly in these PDFs
* **Provincial Motor Vehicles Ordinance, 1965 — no drivers' working-hour caps in this PDF:**
  Section 65 is omitted (`Omitted by West Pakistan Ordinance No. IX of 1970, s. 13`, p. 44),
  and section 69 is the Chapter IV rule-making power (p. 48); the Ordinance contains no daily,
  weekly, or rest-period caps for drivers. Section 4(1)(iv) fixes a **22-year** minimum age
  for heavy transport vehicles (distinct from 21 for other transport vehicles), and s. 4(2)(a)
  prints `"about the age of fifty years"` (sic, for above fifty).
* **National Highways Safety Ordinance, 2000 — internal print/table anomalies:**
  (a) In the Fifth Schedule (p. 49), the rural Minimum Speed column prints `65` for Motorway
  and ditto marks (`"`) down through `Gravel road`, whose Maximum is `50` km/h (`65 > 50`).
  (b) Section 2(x) prints `"delivery vehicle"` registered laden weight cap as `twenty-five
  thousand kilograms` (25,000 kg), overlapping `"heavy transport vehicle"` (`> 6,500 kg`,
  s. 2(xviii)).
  (c) Section 25(1) cross-references `"sub-section (1) of section 29"` instead of s. 24(1).
  (d) Tenth Schedule item 18 prescribes `Rs 5000-10000` for both unfit driving and DUI,
  conflicting with s. 69's `five hundred ... to one thousand rupees` for unfit driving.
  (e) Eleventh Schedule (p. 74) skips serial 43; Twelfth Schedule (pp. 75–76) heads its fine
  column `"Points"` and leaves items 14(ii) and 15–18 blank.
  (f) Goods overloading (`< 15%` in 12th Sch. item 4 vs `in excess of 15%` in s. 75(1)) and
  passenger overloading (`< 30%` in 12th Sch. item 2 vs `in excess of 30%` in s. 75(1)) leave
  exact `15%` and `30%` unallocated between the two schedules.
* **Karachi Port Trust Act, 1886 — no named statutory "demurrage" clock:** The Act leaves rate
  and storage/demurrage scales to s. 43; the statutory cargo clocks are `5 clear days` wharf
  removal to warehouse (s. 49), `30 days` unclaimed-goods auction (s. 50A(2)), `2 months`
  lien auction with `10 days'` notice and `24 hours` perishable proviso (s. 50), `1 year`
  surplus claim (s. 51), and `15 days` vessel distraint sale (s. 52). Section 28A(3) prints
  `"nineteenth-twentieths"` (19/20) for municipal property tax.
* **Ports Act, 1908 — procedural ss. 55–56 & exact 200-ton boundary:** Sections 55–56 provide
  Magistrate jurisdiction/distress and costs of conviction rather than separate penalty ceilings;
  the general rule-disobedience ceiling is Rs. 50,000 in s. 54 (amended by Act XXVIII of 1975).
  In ports to which each section is specially extended, section 31(1) requires a pilot,
  harbourmaster, or specified assistant at `200 tons or upwards` (`200 ≤ tons`, subject to
  Gazette sailing-vessel exemptions), whereas s. 32(1) requires a fire force-pump only for
  vessels `exceeding ... 200 tons` (`200 < tons`).
* **Inland Mechanically Propelled Vessels Act, 1917 — no 24-hour accident clock & HP vs tonnage:**
  Section 32 fixes no 24-hour clock for casualty reports — the master must report `"forthwith"`
  to the nearest police station (p. 20). Master and engineer certificate tiers (ss. 25–27, 22A)
  depend purely on **nominal horse-power** (`< 40`, `40 ≤ hp < 100`, `≥ 100`, `≤ 170` licence);
  **tonnage** tiers appear in Schedules I and IA (survey and registration fees, where every
  Schedule IA fee is exactly double Schedule I, and the printed rows repeat interior boundaries
  `200, 350, 700, 1000, 1500` across adjacent tiers).
* **Post Office Act, 1898 — per-letter vs flat repeat crossover & s. 72 sanction split:**
  Section 58(1) prints `"fifty rupees or every such letter"` (sic). Both ss. 58(2) and 59(2)
  cap subsequent convictions at a flat Rs. 500, whereas first convictions under ss. 58(1) and
  59(1) are Rs. 50 *per letter*, so for `11` or more letters the first-offence ceiling exceeds
  the subsequent-offence ceiling (`50 * n > 500`). Section 5(c) (aircraft crew) carries no
  goods-letter exception, unlike ss. 5(a)–(b). Section 72 requires DG/PMG sanction for
  s. 54(a)–(b) but omits s. 54(c).

All public theorems are kernel-checked with zero axioms.
-/

namespace Statutes.HighwaysPortsAndPostal

private def nhsoPdf : String :=
  "pdfs/administrator79f454ff038827bacaf1758984d449f7-40b5c502ff88.pdf"

private def pmvoPdf : String :=
  "pdfs/administratorfcc61bd4cc647332fccbdffad801bab8-c46b42ca4c06.pdf"

private def kptPdf : String :=
  "pdfs/administratordfb16c171ac87d08adbd4f0e8a51a954-dbcecd15091a.pdf"

private def portsPdf : String :=
  "pdfs/administrator733f7a2d37e1edec33dbe8f6650c707a-3ced543cee36.pdf"

private def impvPdf : String :=
  "pdfs/administrator3d8b6c9589ba4d9a1fdcea968397639d-cb4c680a17e6.pdf"

private def postPdf : String :=
  "pdfs/administrator76aadf17aac1b3e1809b622fc6afdce5-97e746b59308.pdf"

/-! ## 0. Shared vocabulary & zero-axiom constructive helpers -/

/-- Maximum imprisonment ceiling in months (`1 year = 12 months`).
`simple` is used only where the statute expressly specifies simple imprisonment;
`term` covers "imprisonment" and "imprisonment of either description". -/
inductive PrisonCeiling where
  | none
  | simple (months : Nat)
  | term (months : Nat)
  deriving Repr, DecidableEq

/-- Statutory fine structure: absent, bare/unlimited ("with fine"), capped in rupees,
or bounded by both a statutory floor and ceiling (`band minRupees maxRupees`). -/
inductive FineCeiling where
  | none
  | unlimited
  | rupees (maxRupees : Nat)
  | band (minRupees maxRupees : Nat)
  deriving Repr, DecidableEq

/-- Component-level statutory penalty ceilings (maximum imprisonment term and fine structure).
This record captures the individual upper bounds of each punishment component; it does not
encode whether imprisonment and fine are statutory alternatives (`"or"`), mandatory conjunctive
(`"and"`), cumulative (`"or with both"`), or imposed only in default of fine payment. -/
structure PenaltyCeiling where
  prison : PrisonCeiling
  fine : FineCeiling
  deriving Repr, DecidableEq

def PenaltyCeiling.prisonMonths (p : PenaltyCeiling) : Nat :=
  match p.prison with
  | .none => 0
  | .simple m => m
  | .term m => m

def PenaltyCeiling.prisonAtMost (months : Nat) (p : PenaltyCeiling) : Bool :=
  decide (p.prisonMonths ≤ months)

def PenaltyCeiling.prisonAtLeast (months : Nat) (p : PenaltyCeiling) : Bool :=
  decide (months ≤ p.prisonMonths)

def PenaltyCeiling.fineAtMost (rupees : Nat) (p : PenaltyCeiling) : Bool :=
  match p.fine with
  | .none => true
  | .unlimited => false
  | .rupees r => decide (r ≤ rupees)
  | .band _ hi => decide (hi ≤ rupees)

def PenaltyCeiling.fineMin (p : PenaltyCeiling) : Nat :=
  match p.fine with
  | .band lo _ => lo
  | _ => 0

/-- Maximum statutory fine in rupees: `some 0` when no fine is authorised, `some cap` when a
fixed rupee ceiling or upper band limit applies, and `none` when the fine is statutorily
unlimited (`"with fine"`). -/
def PenaltyCeiling.fineMax (p : PenaltyCeiling) : Option Nat :=
  match p.fine with
  | .none => some 0
  | .unlimited => none
  | .rupees r => some r
  | .band _ hi => some hi

def PenaltyCeiling.fineBandWellFormed (p : PenaltyCeiling) : Bool :=
  match p.fine with
  | .band lo hi => decide (lo ≤ hi)
  | _ => true

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  by_cases hab : b ≤ a
  · exact absurd h (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hab))
  · exact Nat.lt_of_not_ge hab

/-- An action occurs within `limit` units of a trigger, with chronological guard
`trigger ≤ action`. -/
def withinWindow (limit trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- An action occurs on or after expiry of a `wait` period following `trigger`. -/
def afterWait (wait trigger action : Nat) : Bool :=
  decide (trigger + wait ≤ action)

/-- Strictly past a `wait` period (`trigger + wait < action`): used for "exceeding `n`"
and "not less than `n` clear days" (where `n` full days lie strictly between service and act). -/
def clearDaysElapsed (n startDay actDay : Nat) : Bool :=
  decide (startDay + n < actDay)

/-- Continuing penalty ceiling: base fine plus `perDay` for each day of continuing breach. -/
def continuingCap (base perDay days : Nat) : Nat :=
  base + perDay * days

/-- Exact rational two-thirds quorum check with non-empty committee guard (`0 < members`). -/
def twoThirdsQuorum (members present : Nat) : Bool :=
  decide (0 < members) && decide (present ≤ members) && decide (2 * members ≤ 3 * present)

/-- Ceiling of `2 * n / 3`, i.e. the least integer `q` with `2 * n ≤ 3 * q`. -/
def ceilTwoThirds (n : Nat) : Nat :=
  (2 * n + 2) / 3

theorem withinWindow_on_trigger (limit t : Nat) : withinWindow limit t t = true := by
  dsimp only [withinWindow]
  rw [decide_eq_true (Nat.le_refl t), decide_eq_true (Nat.le_add_right t limit)]
  rfl

theorem withinWindow_on_deadline (limit t : Nat) : withinWindow limit t (t + limit) = true := by
  dsimp only [withinWindow]
  rw [decide_eq_true (Nat.le_add_right t limit), decide_eq_true (Nat.le_refl (t + limit))]
  rfl

theorem withinWindow_before_trigger {limit t a : Nat} (h : a < t) :
    withinWindow limit t a = false := by
  dsimp only [withinWindow]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinWindow_past_deadline {limit t a : Nat} (h : t + limit < a) :
    withinWindow limit t a = false := by
  dsimp only [withinWindow]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases decide (t ≤ a) <;> rfl

theorem clearDaysElapsed_not_on_nth_day (n s : Nat) : clearDaysElapsed n s (s + n) = false :=
  decide_eq_false (Nat.lt_irrefl (s + n))

theorem clearDaysElapsed_earliest (n s : Nat) : clearDaysElapsed n s (s + n + 1) = true :=
  decide_eq_true (Nat.lt_succ_self (s + n))

theorem clearDaysElapsed_implies_afterWait {n s a : Nat} (h : clearDaysElapsed n s a = true) :
    afterWait n s a = true :=
  decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

theorem continuingCap_mono {base perDay d1 d2 : Nat} (h : d1 ≤ d2) :
    continuingCap base perDay d1 ≤ continuingCap base perDay d2 :=
  Nat.add_le_add_left (Nat.mul_le_mul_left perDay h) base

theorem twoThirdsQuorum_zero_members (present : Nat) : twoThirdsQuorum 0 present = false := rfl

theorem twoThirdsQuorum_full_attendance {m : Nat} (hm : 0 < m) : twoThirdsQuorum m m = true := by
  dsimp only [twoThirdsQuorum]
  rw [decide_eq_true hm, decide_eq_true (Nat.le_refl m)]
  have h23 : 2 * m ≤ 3 * m := Nat.mul_le_mul_right m (Nat.le_succ 2)
  rw [decide_eq_true h23]
  rfl

/-! ## 1. National Highways Safety Ordinance, 2000 (Ordinance XL of 2000) -/

def nhsoExtentText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 1(1)-(2)"
    pdfFile := nhsoPdf
    pdfPage := 6
    verbatim := "1. Short title, extent and commencement.__ (1) This Ordinance may be called the National Highways Safety Ordinance, 2000. | (2) It extends to the whole of Pakistan." }

def nhsoVehicleDefsText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 2(1)(x), (xviii)"
    pdfFile := nhsoPdf
    pdfPage := 7
    verbatim := "\"delivery vehicle\" means any goods vehicle the registered laden weight of which does not exceed twenty-five thousand kilograms; | \"heavy transport vehicle\" means a transport vehicle, the registered axle weight of which exceeds five thousand kilograms, or the registered laden weight of which exceeds six thousand five hundred kilograms;" }

def nhsoVehicleDefsContText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 2(1)(xx), (xxviii), (xxxii)"
    pdfFile := nhsoPdf
    pdfPage := 8
    verbatim := "\"invalid carriage\" means a motor vehicle the unladen weight of which does not exceed one thousand kilograms | \"moped\" means any two-wheeled or three-wheeled vehicle which is fitted with an internal combustion engine having a cylinder capacity not exceeding fifty cubic centimeters and maximum design speed not exceeding fifty kilometers per hour; | \"motor rickshaw\" means any motor vehicle with three wheels, constructed, adapted or used to carry not more than four persons including the driver, the unladen weight of which does not exceed eight hundred fifty kilograms;" }

/-- Numeric weight thresholds under s. 2(1)(xviii): registered axle weight `> 5,000 kg` or
registered laden weight `> 6,500 kg`. Assumes the vehicle is already a "transport vehicle"
within the meaning of the Ordinance. -/
def nhsoIsHeavyTransportVehicle (registeredAxleKg registeredLadenKg : Nat) : Bool :=
  decide (5000 < registeredAxleKg) || decide (6500 < registeredLadenKg)

/-- As printed in s. 2(1)(x), `"twenty-five thousand kilograms"` (25,000 kg), which overlaps
s. 2(1)(xviii)'s `> 6,500 kg` laden-weight floor for heavy transport vehicles. Assumes a goods
vehicle. -/
def nhsoDeliveryVehicleWeightPrinted (registeredLadenKg : Nat) : Bool :=
  decide (registeredLadenKg ≤ 25000)

/-- Numeric engine-capacity and design-speed thresholds under s. 2(1)(xxviii) (`≤ 50 cc` and
`≤ 50 km/h`). Assumes a two-wheeled or three-wheeled vehicle fitted with an internal combustion
engine. -/
def nhsoIsMoped (cylinderCc maxDesignKph : Nat) : Bool :=
  decide (cylinderCc ≤ 50) && decide (maxDesignKph ≤ 50)

/-- Numeric unladen-weight ceiling (`≤ 1,000 kg`) under s. 2(1)(xx) for an invalid carriage. -/
def nhsoIsInvalidCarriageWeight (unladenKg : Nat) : Bool := decide (unladenKg ≤ 1000)

/-- Numeric capacity (`≤ 4` persons including driver) and unladen-weight (`≤ 850 kg`) thresholds
under s. 2(1)(xxxii) for a three-wheeled motor rickshaw. -/
def nhsoIsMotorRickshawSpec (personsInclDriver unladenKg : Nat) : Bool :=
  decide (personsInclDriver ≤ 4) && decide (unladenKg ≤ 850)

/-- Demonstrates the printed statutory overlap between s. 2(1)(x) (`≤ 25,000 kg`) and
s. 2(1)(xviii) (`> 6,500 kg`), plus the exact moped/rickshaw/invalid-carriage boundaries. -/
theorem nhso_vehicle_definition_boundaries :
    nhsoIsHeavyTransportVehicle 5000 6500 = false ∧
    nhsoIsHeavyTransportVehicle 5001 6500 = true ∧
    nhsoIsHeavyTransportVehicle 5000 6501 = true ∧
    (nhsoDeliveryVehicleWeightPrinted 10000 = true ∧ nhsoIsHeavyTransportVehicle 4000 10000 = true) ∧
    nhsoIsMoped 50 50 = true ∧ nhsoIsMoped 51 50 = false ∧ nhsoIsMoped 50 51 = false ∧
    nhsoIsInvalidCarriageWeight 1000 = true ∧ nhsoIsInvalidCarriageWeight 1001 = false ∧
    nhsoIsMotorRickshawSpec 4 850 = true ∧ nhsoIsMotorRickshawSpec 5 850 = false ∧
    nhsoIsMotorRickshawSpec 4 851 = false := by
  decide +kernel

def nhsoDriverAgeText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 4(1)"
    pdfFile := nhsoPdf
    pdfPage := 12
    verbatim := "4. Age limit in connection with driving of road vehicle.___ (1) No person shall drive on a national highway- | (a) a motor cycle or a motor car, otherwise than as a paid employee unless he has attained the age of eighteen years; | (b) a transport vehicle, a public service vehicle, a motor car or an animal drawn vehicle as a paid employee unless he has attained the age of twenty-one years, and | (c) a transport vehicle above the age of sixty years." }

inductive NhsoDrivingRole where
  | privateMotorcycleOrCar
  | paidMotorCarOrAnimalDrawn
  | transportOrPsv
  deriving Repr, DecidableEq

/-- Exact driver age eligibility on a national highway under s. 4(1):
private motorcycle/car `≥ 18`; paid motor car/animal-drawn `≥ 21`; transport/PSV `21 ≤ age ≤ 60`. -/
def nhsoDriverAgeLawful (role : NhsoDrivingRole) (age : Nat) : Bool :=
  match role with
  | .privateMotorcycleOrCar => decide (18 ≤ age)
  | .paidMotorCarOrAnimalDrawn => decide (21 ≤ age)
  | .transportOrPsv => decide (21 ≤ age) && decide (age ≤ 60)

theorem nhso_driver_age_boundaries :
    nhsoDriverAgeLawful .privateMotorcycleOrCar 17 = false ∧
    nhsoDriverAgeLawful .privateMotorcycleOrCar 18 = true ∧
    nhsoDriverAgeLawful .paidMotorCarOrAnimalDrawn 20 = false ∧
    nhsoDriverAgeLawful .paidMotorCarOrAnimalDrawn 21 = true ∧
    nhsoDriverAgeLawful .transportOrPsv 20 = false ∧
    nhsoDriverAgeLawful .transportOrPsv 21 = true ∧
    nhsoDriverAgeLawful .transportOrPsv 60 = true ∧
    nhsoDriverAgeLawful .transportOrPsv 61 = false := by
  decide +kernel

theorem nhso_transport_driver_within_age_band (age : Nat)
    (h : nhsoDriverAgeLawful .transportOrPsv age = true) :
    21 ≤ age ∧ age ≤ 60 := by
  dsimp only [nhsoDriverAgeLawful] at h
  exact ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

theorem nhso_transport_driver_satisfies_private_floor (age : Nat)
    (h : nhsoDriverAgeLawful .transportOrPsv age = true) :
    nhsoDriverAgeLawful .privateMotorcycleOrCar age = true := by
  have h21 : 21 ≤ age := (nhso_transport_driver_within_age_band age h).1
  exact decide_eq_true (Nat.le_trans (by decide +kernel : 18 ≤ 21) h21)

def nhsoHtvPrereqText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 6(8)"
    pdfFile := nhsoPdf
    pdfPage := 13
    verbatim := "(8) No licence shall be issued to any applicant to drive a heavy transport vehicle unless he has held for a period of not less than three years, immediately preceding the making of the application, an effective licence to drive a road vehicle other than a motorcycle, an invalid person’s carriage or a road-roller." }

def nhsoHtvPriorLicenceEligible (priorLicenceYears : Nat) (excludedPriorClass : Bool) : Bool :=
  (!excludedPriorClass) && decide (3 ≤ priorLicenceYears)

def nhsoVisionAndSignTestText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Third Schedule item 4 and Fourth Schedule Part I"
    pdfFile := nhsoPdf
    pdfPage := 48
    verbatim := "4. Inability to distinguish with each eye at a distance of twenty-five meters in good daylight (with the aid of glasses, if worm) a series of seven letters and numerals in white on a black ground of the same size and arrangement as those of the registration mark of a motor car. | Sign test :___The candidate shall satisfy the examiner that he knows the meaning of the traffic signs specifically in the Seventh Schedule by giving nine correct answers to ten questions asked." }

def nhsoVisionDistanceMeters : Nat := 25
def nhsoVisionMarkLength : Nat := 7

def nhsoSignTestPassed (correct outOf : Nat) : Bool :=
  decide (outOf = 10) && decide (9 ≤ correct) && decide (correct ≤ outOf)

theorem nhso_htv_prereq_and_sign_test :
    nhsoHtvPriorLicenceEligible 2 false = false ∧
    nhsoHtvPriorLicenceEligible 3 false = true ∧
    nhsoHtvPriorLicenceEligible 5 true = false ∧
    nhsoSignTestPassed 8 10 = false ∧ nhsoSignTestPassed 9 10 = true ∧
    nhsoSignTestPassed 10 10 = true ∧ nhsoSignTestPassed 11 10 = false ∧
    nhsoVisionDistanceMeters = 25 ∧ nhsoVisionMarkLength = 7 := by
  decide +kernel

def nhsoLicenceCurrencyAndRenewalText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 10, 11(2), 11(4), 12(1)(b)"
    pdfFile := nhsoPdf
    pdfPage := 15
    verbatim := "10. Currency of licences.__ A licence issued under this Ordinance shall be effective initially for one year and for five years thereafter. | (2) A licence to drive a transport vehicle shall not be renewed so as to be effective for any period after the expiry of five years from the date of the medical certificate furnished by the licence holder under section 4 unless he furnishes a fresh medical certificate in Form \"B\" | enhanced fee may be prescribed where the application for renewal is made more than thirty days from the date of expiry of the licence: | Provided that if the application for renewal is made more than one year after the expiry of the licence, the licensing authority may refuse to renew the licence unless the applicant undergoes, and passes to its satisfaction, the test of competence specified in the Fourth Schedule. | if he is a paid employee, the time elapsed is not less than five years." }

def nhsoInitialLicenceYears : Nat := 1
def nhsoRenewalLicenceYears : Nat := 5

def nhsoTransportMedicalCertStillValid (certYear renewalEndYear : Nat) : Bool :=
  withinWindow 5 certYear renewalEndYear

def nhsoEnhancedRenewalFeeTriggered (expiryDay appDay : Nat) : Bool :=
  clearDaysElapsed 30 expiryDay appDay

def nhsoRenewalRetestMayBeRequired (expiryYear appYear : Nat) : Bool :=
  clearDaysElapsed 1 expiryYear appYear

def nhsoPaidEmployeeRetestAllowed (yearsSinceLastTest : Nat) : Bool :=
  decide (5 ≤ yearsSinceLastTest)

theorem nhso_licence_currency_and_renewal_clocks :
    nhsoInitialLicenceYears = 1 ∧ nhsoRenewalLicenceYears = 5 ∧
    nhsoTransportMedicalCertStillValid 2020 2025 = true ∧
    nhsoTransportMedicalCertStillValid 2020 2026 = false ∧
    nhsoEnhancedRenewalFeeTriggered 100 130 = false ∧
    nhsoEnhancedRenewalFeeTriggered 100 131 = true ∧
    nhsoRenewalRetestMayBeRequired 2020 2021 = false ∧
    nhsoRenewalRetestMayBeRequired 2020 2022 = true ∧
    nhsoPaidEmployeeRetestAllowed 4 = false ∧
    nhsoPaidEmployeeRetestAllowed 5 = true := by
  decide +kernel

def nhsoLicenceAppealsText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 13(3), 14(2)"
    pdfFile := nhsoPdf
    pdfPage := 16
    verbatim := "(3) Any person aggrieved by an order referred to in sub-section (1) may, within thirty days of the service on him of the order, prefer an appeal to the prescribed authority whose decision thereon shall be final. | (2) Any person aggrieved by an order of a licensing authority under this section may, within thirty days of the service on him of the order, prefer appeal to the prescribed authority" }

def nhsoDisqualificationRemovalText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 16(3)"
    pdfFile := nhsoPdf
    pdfPage := 17
    verbatim := "(3) Any person in respect of whom any disqualification order has been made for a period longer than six months, may at any time, after expiry of six months from the date of the order, apply to the court or other authority, by which the order was made, to remove the disqualification | Provided that, where an application has been made under this section, a second application thereunder shall not be entertained before the expiry of a further period of three months." }

def nhsoAppealTimely (serviceDay appealDay : Nat) : Bool :=
  withinWindow 30 serviceDay appealDay

/-- Under s. 16(3), a disqualification-removal application is only available where the
disqualification period exceeds 6 months and 6 months have expired since the order. -/
def nhsoFirstRemovalAppLawful (orderMonths orderMonth appMonth : Nat) : Bool :=
  decide (6 < orderMonths) && afterWait 6 orderMonth appMonth

def nhsoSecondRemovalAppLawful (firstAppMonth secondAppMonth : Nat) : Bool :=
  afterWait 3 firstAppMonth secondAppMonth

theorem nhso_disqualification_and_appeal_boundaries :
    nhsoAppealTimely 10 40 = true ∧ nhsoAppealTimely 10 41 = false ∧
    nhsoAppealTimely 10 9 = false ∧
    nhsoFirstRemovalAppLawful 6 0 7 = false ∧
    nhsoFirstRemovalAppLawful 7 0 5 = false ∧
    nhsoFirstRemovalAppLawful 7 0 6 = true ∧
    nhsoSecondRemovalAppLawful 6 8 = false ∧
    nhsoSecondRemovalAppLawful 6 9 = true := by
  decide +kernel

def nhsoTempRegText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 21(2)"
    pdfFile := nhsoPdf
    pdfPage := 18
    verbatim := "(2) A registration made under sub-section (1) shall be valid only for a period of one month and shall not be renewable." }

def nhsoFreshMarkText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 25(1)"
    pdfFile := nhsoPdf
    pdfPage := 19
    verbatim := "25. Assignment of fresh registration mark on removal to another Province.__ (1) When a road vehicle, not required to be registered in any part of Pakistan by virtue of sub-section (1) of section 29, is kept in the area for a period exceeding twelve months, the owner of the vehicle shall apply to the registering authority, within whose jurisdiction the vehicle then is, for the assignment of a new registration mark" }

def nhsoRegNoticeClocksText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 26(1), 26(3), 27(1), 28(1), 29(1)(b)"
    pdfFile := nhsoPdf
    pdfPage := 20
    verbatim := "he shall, within thirty days of any such change of address, intimate his new address | due to a temporary absence not intended to exceed one year in duration | Within thirty days of the transfer of ownership of any road vehicle registered under this chapter | the owner of the vehicle shall, within fourteen days of the making of any such alteration, report the alteration | Provided that it shall not be necessary to report any change in the unladen weight of the road vehicle consequent on the addition or removal of fittings or accessories, if such change does not exceed two per cent of the weight entered in the certificate of registration. | have remained unpaid for a period exceeding three months form the date of such fees or taxes were due;" }

def nhsoRegSuspensionAndDestructionText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 29(2), 29(5), 30(1)"
    pdfFile := nhsoPdf
    pdfPage := 21
    verbatim := "suspend, for a period not exceeding six months, the certificate of registration of a vehicle | in the commission of a cognizable offence punishable with imprisonment of five years or more. | Where the registration of a road vehicle has been suspended under sub-section (1) for a period of not less than one month | when the suspension is continued without interruption for a period of not less than six months, the registering authority within whose jurisdiction the vehicle was at the time the registration was suspended, may, if it is the original registering authority cancel the registration | 30. Cancellation of registration.__ (1) If a road vehicle has been destroyed, or has been rendered permanently incapable of use, the owner shall within a period not exceeding fifteen days report the fact to the registering authority" }

def nhsoRegAppealText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 31(1)"
    pdfFile := nhsoPdf
    pdfPage := 22
    verbatim := "may, within thirty days of the date on which he has received notice of such order, prefer appeal against the order in the prescribed manner to the prescribed authority." }

def nhsoFitnessCertText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 34(2), (4)"
    pdfFile := nhsoPdf
    pdfPage := 23
    verbatim := "(2) Subject to the provisions of sub-section (3), a certificate of fitness shall remain effective for one year unless a shorter period, not being in any case less than six months, is specified in the certificate by the authority issuing the certificate. | (4) The certificate of fitness shall automatically become invalid if the vehicle is involved in an accident resulting in loss of property damage exceeding five thousand rupees or personal injuries requiring hospitalization or death." }

def nhsoTempRegMonths : Nat := 1
def nhsoInterProvincialFreshMarkTriggered (monthsKept : Nat) : Bool := decide (12 < monthsKept)
def nhsoAddressChangeTimely (changeDay reportDay : Nat) : Bool := withinWindow 30 changeDay reportDay
def nhsoTempAbsenceExempt (intendedMonths : Nat) : Bool := decide (intendedMonths ≤ 12)
def nhsoTransferTimely (transferDay reportDay : Nat) : Bool := withinWindow 30 transferDay reportDay
def nhsoAlterationTimely (alterDay reportDay : Nat) : Bool := withinWindow 14 alterDay reportDay

/-- Exact 2% unladen-weight reporting exemption under s. 28(1) proviso (`0 < registeredKg`
guard): applies ONLY where the weight change is consequent on the addition or removal of
fittings or accessories AND does not exceed 2% of the registered unladen weight. -/
def nhsoWeightAlterationExempt (dueToFittingsOrAccessories : Bool)
    (registeredKg deltaKg : Nat) : Bool :=
  dueToFittingsOrAccessories && decide (0 < registeredKg) &&
    decide (100 * deltaKg ≤ 2 * registeredKg)

def nhsoUnpaidTaxSuspensionTriggered (monthsUnpaid : Nat) : Bool := decide (3 < monthsUnpaid)
def nhsoRegSuspensionSubsec2Lawful (months : Nat) : Bool := decide (months ≤ 6)
def nhsoRegSuspensionCancelEligible (uninterruptedMonths : Nat) : Bool :=
  decide (6 ≤ uninterruptedMonths)
def nhsoDestroyedReportTimely (destroyDay reportDay : Nat) : Bool :=
  withinWindow 15 destroyDay reportDay

/-- Under s. 34(2), a fitness certificate's validity is 12 months unless a shorter period of
at least 6 months is specified (`6 ≤ months ≤ 12`). -/
def nhsoFitnessValidityMonthsLawful (months : Nat) : Bool :=
  decide (6 ≤ months) && decide (months ≤ 12)

def nhsoFitnessAutoInvalidOnAccident (propertyDamageRupees : Nat)
    (hospitalization death : Bool) : Bool :=
  decide (5000 < propertyDamageRupees) || hospitalization || death

theorem nhso_registration_and_fitness_boundaries :
    nhsoTempRegMonths = 1 ∧
    nhsoInterProvincialFreshMarkTriggered 12 = false ∧
    nhsoInterProvincialFreshMarkTriggered 13 = true ∧
    nhsoAddressChangeTimely 5 35 = true ∧ nhsoAddressChangeTimely 5 36 = false ∧
    nhsoTempAbsenceExempt 12 = true ∧ nhsoTempAbsenceExempt 13 = false ∧
    nhsoAlterationTimely 10 24 = true ∧ nhsoAlterationTimely 10 25 = false ∧
    nhsoWeightAlterationExempt true 1000 20 = true ∧
    nhsoWeightAlterationExempt true 1000 21 = false ∧
    nhsoWeightAlterationExempt false 1000 10 = false ∧
    nhsoWeightAlterationExempt true 0 0 = false ∧
    nhsoUnpaidTaxSuspensionTriggered 3 = false ∧ nhsoUnpaidTaxSuspensionTriggered 4 = true ∧
    nhsoRegSuspensionSubsec2Lawful 6 = true ∧ nhsoRegSuspensionSubsec2Lawful 7 = false ∧
    nhsoRegSuspensionCancelEligible 5 = false ∧ nhsoRegSuspensionCancelEligible 6 = true ∧
    nhsoDestroyedReportTimely 1 16 = true ∧ nhsoDestroyedReportTimely 1 17 = false ∧
    nhsoFitnessValidityMonthsLawful 5 = false ∧ nhsoFitnessValidityMonthsLawful 6 = true ∧
    nhsoFitnessValidityMonthsLawful 12 = true ∧ nhsoFitnessValidityMonthsLawful 13 = false ∧
    nhsoFitnessAutoInvalidOnAccident 5000 false false = false ∧
    nhsoFitnessAutoInvalidOnAccident 5001 false false = true ∧
    nhsoFitnessAutoInvalidOnAccident 0 true false = true := by
  decide +kernel

def nhsoSpeedAndWeightSectionsText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 42(1), 43(1)"
    pdfFile := nhsoPdf
    pdfPage := 27
    verbatim := "Provided that such maximum speed shall in no case exceed the maximum fixed for the vehicle in the Fifth Schedule. | 43. Limits of weight and limitation on use:___ (1) No transport vehicle shall be driven in such a state that the total weight of the vehicle and its load including the weight of any trailer drawn by the vehicle and the load carried thereon or in such state that the weight carried on any axle of the vehicle or trailer exceeds the limits specified in the Sixth Schedule." }

def nhsoFifthScheduleText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Fifth Schedule"
    pdfFile := nhsoPdf
    pdfPage := 49
    verbatim := "(A) Rural area Motorway upto 130 65 4-lane highway “ 110 “ 3-lane highway “ 90 “ 2-lane road “ 80 “ Single lane road “ 70 “ Gravel road “ 50 “ (B) Urban Area Motorway upto 110 50 4-lane highway “ 90 -- 3-lane highway “ 80 -- 2-lane road “ 70 -- Single lane road “ 55 -- Gravel road “ 40 --" }

inductive NhsoHighwayType where
  | motorway
  | fourLane
  | threeLane
  | twoLane
  | singleLane
  | gravelRoad
  deriving Repr, DecidableEq

def nhsoMaxSpeedKph (urban : Bool) (h : NhsoHighwayType) : Nat :=
  match urban, h with
  | false, .motorway => 130
  | false, .fourLane => 110
  | false, .threeLane => 90
  | false, .twoLane => 80
  | false, .singleLane => 70
  | false, .gravelRoad => 50
  | true, .motorway => 110
  | true, .fourLane => 90
  | true, .threeLane => 80
  | true, .twoLane => 70
  | true, .singleLane => 55
  | true, .gravelRoad => 40

/-- Minimum speed as literally printed in the Fifth Schedule (including the rural ditto
marks down to gravel road, where `65 > 50`). `none` represents `--`. -/
def nhsoMinSpeedKphPrinted (urban : Bool) (h : NhsoHighwayType) : Option Nat :=
  match urban, h with
  | false, _ => some 65
  | true, .motorway => some 50
  | true, _ => none

/-- Urban maximum speed is strictly lower than rural maximum speed on every highway class. -/
theorem nhso_urban_speed_strictly_below_rural (h : NhsoHighwayType) :
    nhsoMaxSpeedKph true h < nhsoMaxSpeedKph false h := by
  cases h <;> decide +kernel

/-- Documents the Fifth Schedule printing anomaly: rural gravel road prints a minimum speed
of 65 km/h (via ditto marks) above its own maximum speed of 50 km/h, whereas urban motorway
satisfies `50 ≤ 110`. -/
theorem nhso_fifth_schedule_rural_gravel_anomaly :
    nhsoMinSpeedKphPrinted false .gravelRoad = some 65 ∧
    nhsoMaxSpeedKph false .gravelRoad = 50 ∧
    nhsoMaxSpeedKph false .gravelRoad < 65 ∧
    nhsoMinSpeedKphPrinted true .motorway = some 50 ∧
    50 ≤ nhsoMaxSpeedKph true .motorway := by
  decide +kernel

def nhsoSixthScheduleText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sixth Schedule"
    pdfFile := nhsoPdf
    pdfPage := 50
    verbatim := "TRUCK TYPES Maximum Gross Weight (tons) 1.2 17.5 1.22 27.5 1.2-2 29.5 1.2-22 39.5 1.22-2 39.5 1.22-22 49.5 1.2-2-2 41.5 1.2-2-22 51.5 1.22-2-2 51.5 1.22-2-22 61.5 1.2-222 48.5 1.22-222 58.5 Axle Load Limits for Single Axle=12 tons, Tandem Axle=22 tons, Tridem Axle=31 tons, Front Axle=5.5 tons Tire Pressure for Rear Axles=120 psi, Front Axle=100 psi" }

/-- Axle load limits in half-tons (`1 = 0.5 tons`) to keep exact integer arithmetic:
front = 5.5t (11), single = 12t (24), tandem = 22t (44), tridem = 31t (62). -/
def nhsoFrontAxleHalfTons : Nat := 11
def nhsoSingleAxleHalfTons : Nat := 24
def nhsoTandemAxleHalfTons : Nat := 44
def nhsoTridemAxleHalfTons : Nat := 62

def nhsoFrontTyreMaxPsi : Nat := 100
def nhsoRearTyreMaxPsi : Nat := 120

inductive NhsoTruckType where
  | t1_2
  | t1_22
  | t1_2_2
  | t1_2_22
  | t1_22_2
  | t1_22_22
  | t1_2_2_2
  | t1_2_2_22
  | t1_22_2_2
  | t1_22_2_22
  | t1_2_222
  | t1_22_222
  deriving Repr, DecidableEq

/-- Scheduled maximum gross weight in half-tons (`1 = 0.5 tons`). -/
def nhsoScheduledGrossHalfTons : NhsoTruckType → Nat
  | .t1_2 => 35        -- 17.5 t
  | .t1_22 => 55       -- 27.5 t
  | .t1_2_2 => 59      -- 29.5 t
  | .t1_2_22 => 79     -- 39.5 t
  | .t1_22_2 => 79     -- 39.5 t
  | .t1_22_22 => 99    -- 49.5 t
  | .t1_2_2_2 => 83    -- 41.5 t
  | .t1_2_2_22 => 103  -- 51.5 t
  | .t1_22_2_2 => 103  -- 51.5 t
  | .t1_22_2_22 => 123 -- 61.5 t
  | .t1_2_222 => 97    -- 48.5 t
  | .t1_22_222 => 117  -- 58.5 t

/-- Sum of constituent axle load limits (in half-tons) for each Sixth Schedule truck type. -/
def nhsoAxleSumHalfTons : NhsoTruckType → Nat
  | .t1_2 => nhsoFrontAxleHalfTons + nhsoSingleAxleHalfTons
  | .t1_22 => nhsoFrontAxleHalfTons + nhsoTandemAxleHalfTons
  | .t1_2_2 => nhsoFrontAxleHalfTons + 2 * nhsoSingleAxleHalfTons
  | .t1_2_22 => nhsoFrontAxleHalfTons + nhsoSingleAxleHalfTons + nhsoTandemAxleHalfTons
  | .t1_22_2 => nhsoFrontAxleHalfTons + nhsoTandemAxleHalfTons + nhsoSingleAxleHalfTons
  | .t1_22_22 => nhsoFrontAxleHalfTons + 2 * nhsoTandemAxleHalfTons
  | .t1_2_2_2 => nhsoFrontAxleHalfTons + 3 * nhsoSingleAxleHalfTons
  | .t1_2_2_22 => nhsoFrontAxleHalfTons + 2 * nhsoSingleAxleHalfTons + nhsoTandemAxleHalfTons
  | .t1_22_2_2 => nhsoFrontAxleHalfTons + nhsoTandemAxleHalfTons + 2 * nhsoSingleAxleHalfTons
  | .t1_22_2_22 => nhsoFrontAxleHalfTons + nhsoSingleAxleHalfTons + 2 * nhsoTandemAxleHalfTons
  | .t1_2_222 => nhsoFrontAxleHalfTons + nhsoSingleAxleHalfTons + nhsoTridemAxleHalfTons
  | .t1_22_222 => nhsoFrontAxleHalfTons + nhsoTandemAxleHalfTons + nhsoTridemAxleHalfTons

/-- Every single truck configuration in the Sixth Schedule has a scheduled gross weight
ceiling equal to the exact sum of its individual axle load limits. -/
theorem nhso_sixth_schedule_gross_equals_axle_sum (t : NhsoTruckType) :
    nhsoScheduledGrossHalfTons t = nhsoAxleSumHalfTons t := by
  cases t <;> rfl

theorem nhso_sixth_schedule_max_is_61_5_tons (t : NhsoTruckType) :
    nhsoScheduledGrossHalfTons t ≤ 123 := by
  cases t <;> decide +kernel

def nhsoPillionAndProductionText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 57(1), 58(2)"
    pdfFile := nhsoPdf
    pdfPage := 30
    verbatim := "57. Two wheeled motor vehicles.__ (1) No driver of a motorcycle driving on a national highway shall carry more than one person in addition to himself | if such person provides the original documents referred to in sub-section (1) within fifteen days at the concerned patrol post or to the same police officer: | Provided that the provisions of this sub-section(2) shall not apply to a driver driving as a paid employee or to the driver of a transport vehicle or to any person required to produce the certificate of registration or the certificate of fitness of a transport vehicle." }

def nhsoAccidentAndInspectionText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 61(d), 62 proviso"
    pdfFile := nhsoPdf
    pdfPage := 31
    verbatim := "report the circumstances of occurrence at the nearest patrol post as soon as possible and in any case within twenty-four hours of the occurrence; | Provided that the place to which the vehicle is removed shall be intimated to the owner of the vehicle and the vehicle shall be returned without unnecessary delay and in no case later than fortyeight hours of its removal." }

/-- Section 58(2) & proviso: 15-day delayed-production grace window at the concerned patrol
post or to the same police officer when original documents are not in possession on demand.
Immediate production on demand under s. 58(1) is ALWAYS compliant for every driver (including
paid and transport drivers); this predicate models ONLY the delayed-production grace window,
which is excluded for a paid employee, a transport-vehicle driver, or any person required to
produce the registration or fitness certificate of a transport vehicle. -/
def nhsoDocDelayedProductionGraceAvailable
    (isPaidOrTransportDriver isTransportRegOrFitnessDemand : Bool)
    (demandDay produceDay : Nat) : Bool :=
  (!isPaidOrTransportDriver) && (!isTransportRegOrFitnessDemand) &&
    withinWindow 15 demandDay produceDay

def nhsoAccidentReportDriverTimely (accidentHour reportHour : Nat) : Bool :=
  withinWindow 24 accidentHour reportHour

def nhsoInspectionReturnTimely (removalHour returnHour : Nat) : Bool :=
  withinWindow 48 removalHour returnHour

/-- Rider-count threshold only under s. 57(1): at most 1 pillion rider in addition to the
driver (`1 ≤ totalPersonsOnCycle ≤ 2`). Full compliance with s. 57(1)–(2) also requires the
passenger to sit on a proper seat securely fixed behind the driver's seat and both driver and
passenger to wear crash helmets. -/
def nhsoMotorcycleRiderCountLawful (totalPersonsOnCycle : Nat) : Bool :=
  decide (1 ≤ totalPersonsOnCycle) && decide (totalPersonsOnCycle ≤ 2)

theorem nhso_traffic_duty_clocks :
    nhsoMotorcycleRiderCountLawful 2 = true ∧ nhsoMotorcycleRiderCountLawful 3 = false ∧
    nhsoDocDelayedProductionGraceAvailable false false 10 25 = true ∧
    nhsoDocDelayedProductionGraceAvailable false false 10 26 = false ∧
    nhsoDocDelayedProductionGraceAvailable true false 10 10 = false ∧
    nhsoDocDelayedProductionGraceAvailable false true 10 15 = false ∧
    nhsoAccidentReportDriverTimely 100 124 = true ∧
    nhsoAccidentReportDriverTimely 100 125 = false ∧
    nhsoInspectionReturnTimely 10 58 = true ∧
    nhsoInspectionReturnTimely 10 59 = false := by
  decide +kernel

def nhsoChapter6Offences1Text : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 65(1), 67"
    pdfFile := nhsoPdf
    pdfPage := 32
    verbatim := "65. Offence relating to licences.__ (1) Whoever, being disqualified for holding or obtaining a licence, drives a motor vehicle or animal drawn vehicle, without valid licence, on a national highway shall be punishable with imprisonment for a term which may extend to six months or with fine which may extend to one thousand rupees, or with both. | 67. Driving recklessly or dangerously.__ | shall be punishable with imprisonment for a term which may extend to one month or with fine which shall not be less then five hundred rupees and may extend to one thousand rupees, or with both." }

def nhsoChapter6Offences2Text : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 68(1), 69(1), 70, 72, 73, 74"
    pdfFile := nhsoPdf
    pdfPage := 33
    verbatim := "68. Driving while under the influence of alcohol or drugs.__ (1) | shall be punishable with imprisonment for a term which may extend to one month or with fine which shall not be less than five thousand rupees and may extend to ten thousand rupees, or with both. | 69. Driving when mentally or physically unfit.__ (l) | imprisonment for a term which may extend to one month or fine which shall not be less than five hundred rupees and may extend to one thousand rupees, or with both. | 70. Racing and trial of speed.__ | imprisonment for a term which may extend to one month or with fine which shall not be less than one thousand rupees and may extend to two thousand rupees, or with both. | 72. Using vehicle in unsafe condition.__ | imprisonment for a term which may extend to one month or with fine which shall not be less than five hundred rupees and may extend to one thousand rupees, or with both. | 73. Using vehicle with shaded glass.__ | imprisonment for a term which may extend to one month or with fine which shall not be less than five hundred rupees and may extend to two thousand rupees, or with both. | 74. Offences relating to construction of vehicle.__ | imprisonment for a term which may extend to six months or with fine which shall not be less than five hundred rupees and may extend to one thousand rupees, or with both:" }

def nhsoChapter6Offences3Text : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 75(1), 76(1), 76(3), 76(4), 77, 78"
    pdfFile := nhsoPdf
    pdfPage := 34
    verbatim := "carrying in excess of fifteen per cent of the permissible load for a goods vehicle as laid down in the Sixth Schedule and in excess of thirty percent of the number of passengers prescribed for a passenger carrier, shall be punished with imprisonment for a term which may extend to one month or with fine which shall not be less than one thousand rupees and may extend to five thousand rupees, or with both. | 76. Offences relating to accidents.__ (1) | imprisonment for a term which may extend to six months or with fine which shall not be less than one thousand rupees and may extend to two thousand rupees, or with both. | (3) Whosoever suffers a property damage exceeding two thousand rupees or injury requiring medical treatment due to an accident shall report to the nearest patrol post the details of the accident within forty-eight hours, failing which he shall be punishable with a fine which may extend to five hundred rupees. | (4) The driver of a road vehicle or other person in charge of the vehicle involved in the accident resulting in death, bodily injury or property damage to other users of a national highway shall report the accident to the nearest patrol post and police station within twenty-four hours failing which he shall be punishable with imprisonment for a term which may extend to one month or with fine which shall not be less than one thousand rupees and may extend to two thousand rupees, or with both. | 77. Offences relating to disobedience of orders, obstruction and refusal of information.__ | imprisonment for a term which may extend to six months or with fine which shall not be less than one thousand rupees and may extend to two thousand rupees, or with both. | 78. Offences relating to prohibited appliances.__ | fine which shall not be less than five hundred rupees and may extend to one thousand rupees" }

def nhsoCitationAndGeneralPenaltyText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 79(5)-(6), 80"
    pdfFile := nhsoPdf
    pdfPage := 35
    verbatim := "(b) within twenty-four hours forward the second copy of the charge sheet to the prescribed agency where the offender has to deposit the fine; | (c) within twenty-four hours forward the third copy of the charge sheet to the central accounting office; | (6) Whoever is accused of violation of any provision of the Twelfth Schedule by a police officer in uniform, or any person authorized by the Government in this behalf, may within ten days, if he does not want to contest the charge, pay the prescribed fine | 80. General provision for punishment of offences not otherwise provided for.__ | fine which may extend to five hundred rupees, and if having been previously convicted of such an offence, for every such subsequent offence to a fine which may extend to one thousand rupees." }

def nhsoWarrantlessSpeedArrestText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Section 81(1)(g)"
    pdfFile := nhsoPdf
    pdfPage := 36
    verbatim := "(g) driving at a speed thirty per cent in excess of the specified speed limit;" }

def nhsoDemeritAndCompensationText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Sections 86(2)-(3), 87(1)(b)"
    pdfFile := nhsoPdf
    pdfPage := 37
    verbatim := "(2) When points accumulated against any person exceed ten within a two years' period, he shall be issued a warning listing the reported violations. | (3) When the points accumulated within a two years’ period exceed twenty, the licence of such person shall be suspended by a Superintendent Police of the National Highways and Pakistan Motorway Police for a period of six months extendable by another six months. | within thirty days of the accident." }

def nhsoTenthScheduleText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Tenth Schedule items 15, 16, 18"
    pdfFile := nhsoPdf
    pdfPage := 72
    verbatim := "15. Driving at speed forty kph higher than specified. Rs 750-1500 Up to one month | 16. Driving a transport vehicle not covered by a certificate of fitness. Rs 500-1000 Up to three month | 18. Driving when mentally or physically unfit to drive or under influence of drug or alcohol. Rs 5000-10000 Up to one month" }

def nhsoEleventhScheduleText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Eleventh Schedule items 1-6"
    pdfFile := nhsoPdf
    pdfPage := 72
    verbatim := "THE ELEVENTH SCHEDULE | POINT SYSTEM FOR TRAFFIC VIOLATIONS | (a) Death. 15 | (b) Serious bodily injury. 10 | (c) Minor bodily injury, 8 | (d) Property damage. 6 | 2. Failing to stop on the occurrence of an accident. 10 | 3. Driving with a suspended licence. 10 | 6. Driving under influence of drugs or alcohol. 8" }

def nhsoTwelfthScheduleText : StatutoryText :=
  { act := "National Highways Safety Ordinance, 2000 (Ordinance XL of 2000)"
    citation := "Twelfth Schedule Part I items 1, 2, 4"
    pdfFile := nhsoPdf
    pdfPage := 75
    verbatim := "THE TWELFTH SCHEDULE | STANDARD PENALTIES | 1. Exceeding speed limits by less than forty kph Rs 750/- | 2. Carrying passenger in a public service vehicle less than 30% in excess of the permissible limits. Rs 1500/- | 4. Carry goods less than 15 % in excess of permissible load. Rs 1000/-" }

inductive NhsoOffence where
  | drivingDisqualifiedS65
  | recklessDrivingS67
  | alcoholOrDrugsS68
  | mentallyPhysicallyUnfitS69
  | racingS70
  | unsafeConditionS72
  | shadedGlassS73
  | unsafeConstructionS74
  | overloadingS75
  | accidentDutyBreachS76_1
  | victimFailReportS76_3
  | driverFailReportS76_4
  | disobedienceObstructionS77
  | prohibitedApplianceS78
  | generalFirstS80
  | generalRepeatS80
  | excessSpeed40KphSch10
  | noFitnessCertSch10
  | unfitOrDuiSch10Item18
  deriving Repr, DecidableEq

def nhsoPenalty : NhsoOffence → PenaltyCeiling
  | .drivingDisqualifiedS65 => ⟨.term 6, .rupees 1000⟩
  | .recklessDrivingS67 => ⟨.term 1, .band 500 1000⟩
  | .alcoholOrDrugsS68 => ⟨.term 1, .band 5000 10000⟩
  | .mentallyPhysicallyUnfitS69 => ⟨.term 1, .band 500 1000⟩
  | .racingS70 => ⟨.term 1, .band 1000 2000⟩
  | .unsafeConditionS72 => ⟨.term 1, .band 500 1000⟩
  | .shadedGlassS73 => ⟨.term 1, .band 500 2000⟩
  | .unsafeConstructionS74 => ⟨.term 6, .band 500 1000⟩
  | .overloadingS75 => ⟨.term 1, .band 1000 5000⟩
  | .accidentDutyBreachS76_1 => ⟨.term 6, .band 1000 2000⟩
  | .victimFailReportS76_3 => ⟨.none, .rupees 500⟩
  | .driverFailReportS76_4 => ⟨.term 1, .band 1000 2000⟩
  | .disobedienceObstructionS77 => ⟨.term 6, .band 1000 2000⟩
  | .prohibitedApplianceS78 => ⟨.none, .band 500 1000⟩
  | .generalFirstS80 => ⟨.none, .rupees 500⟩
  | .generalRepeatS80 => ⟨.none, .rupees 1000⟩
  | .excessSpeed40KphSch10 => ⟨.term 1, .band 750 1500⟩
  | .noFitnessCertSch10 => ⟨.term 3, .band 500 1000⟩
  | .unfitOrDuiSch10Item18 => ⟨.term 1, .band 5000 10000⟩

def nhsoChargeSheetForwardTimely (issueHour forwardHour : Nat) : Bool :=
  withinWindow 24 issueHour forwardHour

def nhsoCitationPayTimely (citeDay payDay : Nat) : Bool :=
  withinWindow 10 citeDay payDay

def nhsoCompensationPayTimely (accidentDay payDay : Nat) : Bool :=
  withinWindow 30 accidentDay payDay

def nhsoVictimAccidentReportTimely (accidentHour reportHour : Nat) : Bool :=
  withinWindow 48 accidentHour reportHour

/-- Numeric speed-excess threshold for warrantless arrest under s. 81(1)(g): speed at least
30% in excess of the specified limit (`0 < limit` guard; exact integer inequality
`130 * limit ≤ 100 * actual`). Under s. 81(1), warrantless arrest additionally requires that
the offence be committed in the view of a police officer in uniform. -/
def nhsoWarrantlessSpeedArrestTriggered (limitKph actualKph : Nat) : Bool :=
  decide (0 < limitKph) && decide (130 * limitKph ≤ 100 * actualKph)

/-- Goods overload classification: s. 75(1) applies strictly above 15%, Twelfth Schedule
item 4 applies strictly below 15% (exact 15% falls in the gap between the two texts). -/
def nhsoGoodsOverloadMajor (permissibleKg actualKg : Nat) : Bool :=
  decide (0 < permissibleKg) && decide (115 * permissibleKg < 100 * actualKg)

def nhsoGoodsOverloadStandard (permissibleKg actualKg : Nat) : Bool :=
  decide (0 < permissibleKg) && decide (permissibleKg < actualKg) &&
    decide (100 * actualKg < 115 * permissibleKg)

/-- Passenger overload classification: s. 75(1) applies strictly above 30%, Twelfth Schedule
item 2 applies strictly below 30%. -/
def nhsoPassengerOverloadMajor (permissible actual : Nat) : Bool :=
  decide (0 < permissible) && decide (130 * permissible < 100 * actual)

def nhsoPassengerOverloadStandard (permissible actual : Nat) : Bool :=
  decide (0 < permissible) && decide (permissible < actual) &&
    decide (100 * actual < 130 * permissible)

/-- Highest-tier demerit-point sanction under s. 86(2)–(3) for points accumulated within 2 years.
Note: s. 86(2)'s warning (`> 10` points) is mandatory and is NOT disapplied when s. 86(3)'s
licence suspension (`> 20` points) is also triggered. -/
inductive NhsoDemeritAction where
  | none
  | warning
  | suspendSixMonthsExtendableToTwelve
  deriving Repr, DecidableEq

/-- Mandatory warning trigger under s. 86(2) (`> 10` points within 2 years). -/
def nhsoDemeritWarningRequired (pointsInTwoYears : Nat) : Bool :=
  decide (10 < pointsInTwoYears)

/-- Mandatory suspension trigger under s. 86(3) (`> 20` points within 2 years). -/
def nhsoDemeritSuspensionRequired (pointsInTwoYears : Nat) : Bool :=
  decide (20 < pointsInTwoYears)

/-- Returns the highest-tier demerit sanction triggered under s. 86(2)–(3); above 20 points
both s. 86(2)'s warning and s. 86(3)'s suspension apply. -/
def nhsoDemeritAction (pointsInTwoYears : Nat) : NhsoDemeritAction :=
  if 20 < pointsInTwoYears then .suspendSixMonthsExtendableToTwelve
  else if 10 < pointsInTwoYears then .warning
  else .none

def nhsoDemeritSuspensionMaxMonths (extensionMonths : Nat) : Bool :=
  decide (extensionMonths ≤ 6)

theorem nhso_penalties_well_formed (o : NhsoOffence) :
    (nhsoPenalty o).fineBandWellFormed = true ∧
    (nhsoPenalty o).prisonAtMost 6 = true ∧
    (nhsoPenalty o).fineAtMost 10000 = true := by
  cases o <;> decide +kernel

/-- Proves the statutory conflict between s. 69(1) (`Rs. 500–1,000` for unfit driving)
and Tenth Schedule item 18 (`Rs. 5,000–10,000` for unfit driving or DUI): s. 69's ceiling
is strictly below Tenth Schedule item 18's floor. -/
theorem nhso_unfit_driving_s69_vs_tenth_schedule_conflict :
    (nhsoPenalty .mentallyPhysicallyUnfitS69).fineMax = some 1000 ∧
    (nhsoPenalty .unfitOrDuiSch10Item18).fineMin = 5000 ∧
    1000 < (nhsoPenalty .unfitOrDuiSch10Item18).fineMin := by
  decide +kernel

/-- Under s. 86(3), an initial 6-month demerit suspension plus any lawful extension (`≤ 6`
months) totals at most 12 months. -/
theorem nhso_demerit_suspension_total_at_most_twelve (ext : Nat)
    (h : nhsoDemeritSuspensionMaxMonths ext = true) : 6 + ext ≤ 12 :=
  Nat.add_le_add_left (of_decide_eq_true h) 6

/-- Triggering s. 86(3) licence suspension (`> 20` points) always also satisfies s. 86(2)'s
mandatory warning threshold (`> 10` points). -/
theorem nhso_demerit_suspension_implies_warning {pts : Nat}
    (h : nhsoDemeritSuspensionRequired pts = true) :
    nhsoDemeritWarningRequired pts = true :=
  decide_eq_true (Nat.lt_trans (by decide +kernel : 10 < 20) (of_decide_eq_true h))

theorem nhso_weight_alteration_exempt_mono {fittings : Bool} {reg d1 d2 : Nat} (hle : d1 ≤ d2)
    (h : nhsoWeightAlterationExempt fittings reg d2 = true) :
    nhsoWeightAlterationExempt fittings reg d1 = true := by
  dsimp only [nhsoWeightAlterationExempt] at h ⊢
  have hleft : (fittings && decide (0 < reg)) = true := band_left h
  have hcap : 100 * d2 ≤ 2 * reg := of_decide_eq_true (band_right h)
  rw [hleft, decide_eq_true (Nat.le_trans (Nat.mul_le_mul_left 100 hle) hcap)]
  rfl

/-- Proves exact demerit-point thresholds (10/11 and 20/21), the 30% speed arrest threshold,
and the exact 15% goods / 30% passenger overload boundary gaps. -/
theorem nhso_demerit_arrest_and_overload_boundaries :
    nhsoDemeritAction 10 = .none ∧ nhsoDemeritAction 11 = .warning ∧
    nhsoDemeritAction 20 = .warning ∧
    nhsoDemeritAction 21 = .suspendSixMonthsExtendableToTwelve ∧
    nhsoDemeritAction (10 + 10) = .warning ∧
    nhsoDemeritAction (15 + 8) = .suspendSixMonthsExtendableToTwelve ∧
    nhsoDemeritSuspensionMaxMonths 6 = true ∧ nhsoDemeritSuspensionMaxMonths 7 = false ∧
    nhsoWarrantlessSpeedArrestTriggered 100 129 = false ∧
    nhsoWarrantlessSpeedArrestTriggered 100 130 = true ∧
    nhsoWarrantlessSpeedArrestTriggered 0 50 = false ∧
    nhsoGoodsOverloadStandard 100 114 = true ∧
    nhsoGoodsOverloadStandard 100 115 = false ∧
    nhsoGoodsOverloadMajor 100 115 = false ∧
    nhsoGoodsOverloadMajor 100 116 = true ∧
    nhsoPassengerOverloadStandard 10 12 = true ∧
    nhsoPassengerOverloadStandard 10 13 = false ∧
    nhsoPassengerOverloadMajor 10 13 = false ∧
    nhsoPassengerOverloadMajor 10 14 = true ∧
    nhsoChargeSheetForwardTimely 5 29 = true ∧ nhsoChargeSheetForwardTimely 5 30 = false ∧
    nhsoCitationPayTimely 1 11 = true ∧ nhsoCitationPayTimely 1 12 = false ∧
    nhsoCompensationPayTimely 1 31 = true ∧ nhsoCompensationPayTimely 1 32 = false ∧
    nhsoVictimAccidentReportTimely 1 49 = true ∧ nhsoVictimAccidentReportTimely 1 50 = false := by
  decide +kernel

/-! ## 2. Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)

Note on scope & omission: Originally a West Pakistan provincial Ordinance promulgated under
Article 79(1) of the 1962 Constitution and adapted to Pakistan by P.O. No. 4 of 1975; this
edition includes ICT-specific federal amendments (ss. 7A, 47A, 101-A, 116A, Thirteenth
Schedule). Section 65 is omitted (W.P. Ord. IX of 1970, s. 13) and s. 69 is the Chapter IV
rule-making power — no drivers' daily/weekly/rest working-hour caps exist in this PDF. -/

def pmvoExtentText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 1(1)-(2)"
    pdfFile := pmvoPdf
    pdfPage := 8
    verbatim := "1. Short title and extent.__(1) This Ordinance may be called the Provincial Motor Vehicles Ordinance, 1965. | (2) It extends to the whole of Pakistan." }

def pmvoDriverAgeText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 4(1)-(2)"
    pdfFile := pmvoPdf
    pdfPage := 13
    verbatim := "(i) a motor cycle or an invalid carriage, unless he has attained the age of eighteen years; | (ii) a motor car, otherwise than as a paid employee, unless he has attained the age of eighteen years; | (iii) a motor car as a paid employee or a transport vehicle, unless he has attained the age of twenty-one years; | (iv) a heavy transport vehicle, unless he has attained the age of twenty-two years. | (2) (a) No person about the age of fifty years shall drive a transport vehicle in any public place unless the licence entitling him so to do bears an effective endorsement | (c) An endorsement made under the provisions of clause (a) shall be effective for a period of twelve months from the date thereof, but the said period may, from time to time, be extended by the licensing authority by a further period of twelve months at any one time" }

def pmvoFedGovDriverAgeText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 15(1)"
    pdfFile := pmvoPdf
    pdfPage := 18
    verbatim := "The authority specified in Part A of the Fourth Schedule may grant licences, valid throughout the Province, to persons who have completed their eighteenth year to drive motor vehicles which are the property or are for the time being under the exclusive control of the Federal Government." }

inductive PmvoDrivingClass where
  | motorcycleOrInvalidCarriage
  | privateMotorCar
  | paidMotorCarOrLightTransport
  | heavyTransportVehicle
  | federalGovernmentVehicle
  deriving Repr, DecidableEq

def pmvoMinDrivingAge : PmvoDrivingClass → Nat
  | .motorcycleOrInvalidCarriage => 18
  | .privateMotorCar => 18
  | .paidMotorCarOrLightTransport => 21
  | .heavyTransportVehicle => 22
  | .federalGovernmentVehicle => 18

def pmvoDriverAgeLawful (cls : PmvoDrivingClass) (age : Nat) : Bool :=
  decide (pmvoMinDrivingAge cls ≤ age)

/-- Section 4(2)(a) prints `"about the age of fifty years"` (sic); `50 < age` models the
standard statutory interpretation reading `"about"` as `"above"`. Transport-vehicle drivers
above 50 require a medical endorsement effective for 12 months at a time (s. 4(2)(c)). -/
def pmvoOver50MedicalEndorsementRequired (age : Nat) : Bool := decide (50 < age)
def pmvoOver50EndorsementMonths : Nat := 12

theorem pmvo_driver_age_hierarchy :
    pmvoMinDrivingAge .privateMotorCar < pmvoMinDrivingAge .paidMotorCarOrLightTransport ∧
    pmvoMinDrivingAge .paidMotorCarOrLightTransport < pmvoMinDrivingAge .heavyTransportVehicle ∧
    pmvoDriverAgeLawful .privateMotorCar 17 = false ∧
    pmvoDriverAgeLawful .privateMotorCar 18 = true ∧
    pmvoDriverAgeLawful .paidMotorCarOrLightTransport 20 = false ∧
    pmvoDriverAgeLawful .paidMotorCarOrLightTransport 21 = true ∧
    pmvoDriverAgeLawful .heavyTransportVehicle 21 = false ∧
    pmvoDriverAgeLawful .heavyTransportVehicle 22 = true ∧
    pmvoDriverAgeLawful .federalGovernmentVehicle 18 = true ∧
    pmvoOver50MedicalEndorsementRequired 50 = false ∧
    pmvoOver50MedicalEndorsementRequired 51 = true ∧
    pmvoOver50EndorsementMonths = 12 := by
  decide +kernel

theorem pmvo_htv_driver_meets_all_other_age_floors (cls : PmvoDrivingClass) (age : Nat)
    (h : pmvoDriverAgeLawful .heavyTransportVehicle age = true) :
    pmvoDriverAgeLawful cls age = true := by
  have h22 : 22 ≤ age := of_decide_eq_true h
  cases cls
  · exact decide_eq_true (Nat.le_trans (by decide +kernel : 18 ≤ 22) h22)
  · exact decide_eq_true (Nat.le_trans (by decide +kernel : 18 ≤ 22) h22)
  · exact decide_eq_true (Nat.le_trans (by decide +kernel : 21 ≤ 22) h22)
  · exact decide_eq_true h22
  · exact decide_eq_true (Nat.le_trans (by decide +kernel : 18 ≤ 22) h22)

def pmvoHtvExperienceAndExemptionsText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 7(6) provisos, 7(8)"
    pdfFile := pmvoPdf
    pdfPage := 15
    verbatim := "Provided that where the application is for a licence to drive a motor vehicle (not being a transport vehicle) otherwise than as a paid employee, the licensing authority may exempt the applicant from the test specified in the Third Schedule, if- | (b) the licensing authority is satisfied that the applicant has previously held a licence (or similar document) valid outside the Province and has had not less than twelve months recent experience of driving a motor vehicle of the class to which the application refers: | Provided further that where the applicant, being a serving member of the armed forces of Pakistan, is in possession of a valid army driving licence and has been actually driving one or more classes of motor vehicles for not less than three years immediately before the date of application, the licensing authority shall, subject to the prescribed conditions, exempt him from the test specified in the Third Schedule | (8) No licence shall be issued to any applicant to drive a heavy transport vehicle unless he has held for a period of not less than three years immediately preceding the making of the application an effective licence to drive a motor vehicle other than a motor cycle, an invalid carriage or a road-roller." }

/-- Section 7(6), first proviso clause (b): discretionary competence-test waiver (`"may exempt"`)
available ONLY for a non-transport vehicle driven otherwise than as a paid employee, where the
applicant previously held a valid licence outside the Province and has at least 12 months'
recent driving experience in the class of vehicle applied for. -/
def pmvoOutsideLicenceTestWaiverEligible (nonTransportPrivate heldValidOutsideLicence
    sameClassRecentExperience : Bool) (recentMonths : Nat) : Bool :=
  nonTransportPrivate && heldValidOutsideLicence && sameClassRecentExperience &&
    decide (12 ≤ recentMonths)

/-- Section 7(6), second proviso: mandatory competence-test exemption (`"shall, subject to the
prescribed conditions, exempt"`) for a currently serving member of the armed forces of Pakistan
holding a valid army driving licence who has actually been driving the applied class(es) for
at least 3 years immediately before the application and satisfies prescribed conditions. -/
def pmvoArmedForcesTestExempt (currentlyServingArmedForces hasValidArmyLicence
    immediatelyPrecedingAndPrescribedConditionsMet : Bool) (armyDrivingYears : Nat) : Bool :=
  currentlyServingArmedForces && hasValidArmyLicence &&
    immediatelyPrecedingAndPrescribedConditionsMet && decide (3 ≤ armyDrivingYears)

def pmvoHtvPriorLicenceEligible (priorYears : Nat) (excludedClass : Bool) : Bool :=
  (!excludedClass) && decide (3 ≤ priorYears)

def pmvoLicenceCurrencyAndRenewalText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 11, 12(2), 12(4)"
    pdfFile := pmvoPdf
    pdfPage := 17
    verbatim := "11. Currency of licences.- A licence issued under the foregoing sections shall, subject to the provisions contained in this Ordinance as to the cancellation of licences and the disqualification of holders of licences for holding or obtaining licences, be effective without renewal for a period upto three years in the case of a licence to drive a motor car or motor cycle otherwise than as a paid employee, and in any other case for a period of twelve months only from the date of issue of last renewal. | (2) A licence to drive as a paid employee shall not be renewed so as to be effective for any period after the expiry of five years from the date of the medical certificate furnished by the licence holder under section 7 | enhanced fee may be prescribed where the application for renewal is made more than thirty days from the date of expiry of the licence: | Provided that if the application for renewal is made more than three years after the expiry of the licence, the licensing authority may refuse to renew the licence unless the applicant undergoes and passes to its satisfaction the test of competence specified in the Third Schedule." }

def pmvoLicenceMaxMonths (privateCarOrCycle : Bool) : Nat :=
  if privateCarOrCycle then 36 else 12

def pmvoPaidMedicalCertValid (certYear renewalEndYear : Nat) : Bool :=
  withinWindow 5 certYear renewalEndYear

def pmvoRenewalEnhancedFee (expiryDay appDay : Nat) : Bool :=
  clearDaysElapsed 30 expiryDay appDay

def pmvoRenewalRetestTriggered (expiryYear appYear : Nat) : Bool :=
  clearDaysElapsed 3 expiryYear appYear

theorem pmvo_licence_currency_and_renewal :
    pmvoLicenceMaxMonths true = 36 ∧ pmvoLicenceMaxMonths false = 12 ∧
    pmvoOutsideLicenceTestWaiverEligible true true true 11 = false ∧
    pmvoOutsideLicenceTestWaiverEligible true true true 12 = true ∧
    pmvoOutsideLicenceTestWaiverEligible false true true 24 = false ∧
    pmvoOutsideLicenceTestWaiverEligible true false true 24 = false ∧
    pmvoOutsideLicenceTestWaiverEligible true true false 24 = false ∧
    pmvoArmedForcesTestExempt true true true 2 = false ∧
    pmvoArmedForcesTestExempt true true true 3 = true ∧
    pmvoArmedForcesTestExempt false true true 5 = false ∧
    pmvoArmedForcesTestExempt true false true 5 = false ∧
    pmvoArmedForcesTestExempt true true false 5 = false ∧
    pmvoHtvPriorLicenceEligible 3 false = true ∧ pmvoHtvPriorLicenceEligible 3 true = false ∧
    pmvoPaidMedicalCertValid 2020 2025 = true ∧ pmvoPaidMedicalCertValid 2020 2026 = false ∧
    pmvoRenewalEnhancedFee 50 80 = false ∧ pmvoRenewalEnhancedFee 50 81 = true ∧
    pmvoRenewalRetestTriggered 2020 2023 = false ∧
    pmvoRenewalRetestTriggered 2020 2024 = true := by
  decide +kernel

def pmvoDisqualificationText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 18(1)-(4), 19(3)"
    pdfFile := pmvoPdf
    pdfPage := 20
    verbatim := "Provided that the Court shall not order the disqualification of an offender convicted for the first or second time of an offence punishable under section 98. | (2) The Court shall order the disqualification of an offender convicted of an offence punishable under section 99 or section 100 and such disqualification shall be for a period of not less than six months. | (3) The Court shall order the disqualification of an offender convicted of an offence against the provisions of clause (c) of sub-section (1) of section 92 or of section 94 and such disqualification shall be for a period of not less than one month. | Provided that the period of disqualification shall not exceed, in the cases referred to in clauses (a) and (b), two years, and, in the case referred to in clause (c), one year. | (3) Any person in respect of whom any disqualification order has been made may at any time after the expiry of six months from the date of the order apply to the Court or other authority by which the order was made, to remove the disqualification" }

def pmvoEndorsementText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 19(3) proviso, 21(2)(b), 21(3)"
    pdfFile := pmvoPdf
    pdfPage := 21
    verbatim := "thereunder shall not be entertained before the expiry of a further period of three months. | he shall within five days after obtaining the licence produce it before the Court or authority for the purpose of endorsement; | (3) A person whose licence has been endorsed shall if during the period of five years since the last endorsement was made no further order of endorsement has been made against him, be entitled, on surrendering his licence and on payment of the prescribed fee, to receive a copy of the licence free from all endorsements; and if the endorsement was only in respect of exceeding a speed limit, he shall be entitled to have a copy of the licence free from endorsement issued on the expiration of one year from the date of the order directing the endorsement to be made: | Provided that in computing the said period of five years and one year respectively, the time during which the said person was disqualified for holding or obtaining a licence shall be excluded." }

def pmvoSpeedingDisqualPermitted (convictionNumber : Nat) : Bool :=
  decide (3 ≤ convictionNumber)

def pmvoRecklessOrDuiDisqualMinMonths : Nat := 6
def pmvoAccidentDutyDisqualMinMonths : Nat := 1
def pmvoSection101RepeatOr103DisqualMaxMonths : Nat := 24
def pmvoSection106DisqualMaxMonths : Nat := 12

def pmvoSubsequentLicenceProduceTimely (obtainDay produceDay : Nat) : Bool :=
  withinWindow 5 obtainDay produceDay

/-- Waiting-period calculation for a clean licence free from endorsement under s. 21(3)
(measured in months, excluding any disqualification months under the proviso): 12 months if
the endorsement was only for exceeding a speed limit, else 60 months. Entitlement under s. 21(3)
additionally requires no further order of endorsement during that period, surrender of the
licence, and payment of the prescribed fee. -/
def pmvoCleanLicenceEligible (speedingOnly : Bool)
    (elapsedMonths disqualifiedMonths : Nat) : Bool :=
  let required := if speedingOnly then 12 else 60
  decide (disqualifiedMonths ≤ elapsedMonths) &&
    decide (required ≤ elapsedMonths - disqualifiedMonths)

theorem pmvo_disqualification_and_endorsement_rules :
    pmvoSpeedingDisqualPermitted 1 = false ∧
    pmvoSpeedingDisqualPermitted 2 = false ∧
    pmvoSpeedingDisqualPermitted 3 = true ∧
    pmvoRecklessOrDuiDisqualMinMonths = 6 ∧
    pmvoAccidentDutyDisqualMinMonths = 1 ∧
    pmvoSection101RepeatOr103DisqualMaxMonths = 24 ∧
    pmvoSection106DisqualMaxMonths = 12 ∧
    pmvoSubsequentLicenceProduceTimely 10 15 = true ∧
    pmvoSubsequentLicenceProduceTimely 10 16 = false ∧
    pmvoCleanLicenceEligible true 12 0 = true ∧
    pmvoCleanLicenceEligible true 12 1 = false ∧
    pmvoCleanLicenceEligible true 18 6 = true ∧
    pmvoCleanLicenceEligible false 59 0 = false ∧
    pmvoCleanLicenceEligible false 60 0 = true ∧
    pmvoCleanLicenceEligible false 66 6 = true := by
  decide +kernel

def pmvoFitnessCertText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 39(2) and proviso"
    pdfFile := pmvoPdf
    pdfPage := 30
    verbatim := "(2) Subject to the provisions of sub-section (3), a certificate of fitness shall remain effective for three years unless a shorter period, not being in any case less than six months, is specified in the certificate by the authority issuing the certificate : | Provided that in case of a permit issued under section 60 (1) (a), a certificate of fitness shall remain effective for a period of six months and on the expiry of that period the permit shall be deemed to be suspended until a new certificate of fitness has been obtained." }

def pmvoPermitDurationS60aText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 60(1)(a)"
    pdfFile := pmvoPdf
    pdfPage := 41
    verbatim := "60. Duration and renewal of permits.-(1) a permit other than a special permit issued under section 64 shall be effective without renewal___ | (a) in the case of a stage carriage permit or a contract carriage permit, not being a permit to ply a motor-cab, for such period, not being less than one year and" }

def pmvoPermitDurationS60bText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 60(1)(a)-(b)"
    pdfFile := pmvoPdf
    pdfPage := 42
    verbatim := "not more than three years as the Regional Transport Authority may after considering the condition of the bus for the route in question in its discretion specify in the permit; and | (b) in the case of any other permit, for such period not being less than three years and not more than five years, as the Regional Transport Authority may, in its discretion specify in the permit." }

def pmvoPermitDeathTransferText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 63(1)-(2)"
    pdfFile := pmvoPdf
    pdfPage := 43
    verbatim := "the person succeeding to the possession of the vehicle or vehicles covered by the permit may, for a period of three months, use the permit as if it had been granted to himself: | Provided that such person has, within thirty days of the death of the holder, informed the transport authority which granted the permit of the death of the holder and of his intention to use the permit: | Provided further that no permit shall be so used after the date on which it would have ceased to be effective without renewal in the hands of the deceased holder. | (2) The transport authority may, on application made to it within three months of the death of the holder of a permit, transfer the permit" }

def pmvoPermitAppealAndOmittedS65Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 64(1), 65 (omitted), 66(1)"
    pdfFile := pmvoPdf
    pdfPage := 44
    verbatim := "64. Special permits.- (1) A Regional Transport Authority may grant special permits, to be effective for one return trip only | 65. * * * * * * * | may, within thirty days and in the prescribed manner, appeal to the prescribed authority" }

def pmvoS69RuleMakingText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 69(1)"
    pdfFile := pmvoPdf
    pdfPage := 48
    verbatim := "69. Power to make rules for the purposes of this Chapter.- (1) Government may make rules for the purposes of carrying into effect the provisions of this Chapter." }

def pmvoRegClocksText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 31(1), 31(3), 32(1), 33(1)"
    pdfFile := pmvoPdf
    pdfPage := 26
    verbatim := "he shall, within thirty days of any such change of address, intimate his new address | due to a temporary absence not intended to exceed six months in duration | 32. Transfer of ownership.-(1) Within thirty days of the transfer of ownership of any motor vehicle registered under this Chapter | within fourteen days of the making of any such alteration, report the alteration | if such change does not exceed two per cent of the weight entered in the certificate of registration." }

def pmvoRtcBoardText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 70(2)-(4)"
    pdfFile := pmvoPdf
    pdfPage := 50
    verbatim := "(2) The Corporation shall consist of a Chairman and two members to be appointed by Government. | (3) The term of office of the Chairman or a member shall be three years: | Provided that where the Chairman or a member is a person in the service of Pakistan, is term of office shall be such as may be determined by the Government. | (4) On the expiry of the term of his office, the Chairman or a member shall be eligible for reappointment for another term or for such shorter term as Government may determine." }

/-- Certificate of fitness duration under s. 39(2): fixed at 6 months for s. 60(1)(a)
permits (stage carriage / non-cab contract carriage), otherwise between 6 and 36 months. -/
def pmvoFitnessValidityMonthsLawful (underSection60_1a : Bool) (months : Nat) : Bool :=
  if underSection60_1a then decide (months = 6)
  else decide (6 ≤ months) && decide (months ≤ 36)

/-- Permit duration without renewal under s. 60(1) (expressly excluding single-return-trip
special permits granted under s. 64(1)): `1..3` years for a stage carriage permit or
non-motor-cab contract carriage permit (s. 60(1)(a)); `3..5` years for any other non-special
permit (s. 60(1)(b)). -/
def pmvoPermitDurationYearsLawful (stageOrNonCabContract : Bool) (years : Nat) : Bool :=
  if stageOrNonCabContract then decide (1 ≤ years) && decide (years ≤ 3)
  else decide (3 ≤ years) && decide (years ≤ 5)

/-- Section 63(1): successor may use the deceased holder's permit for 3 complete calendar months
(modelled via canonical `useCompleteMonthsSinceDeath` + `useResidualDays ≤ 30`, avoiding any
fixed-day month approximation: valid up to 3 complete months and 0 residual days), provided
notice of death and intention to use is given within 30 days of death and the permit has not
passed its unrenewed expiry date (`permitStillUnexpired`). -/
def pmvoSuccessorPermitUseLawful (deathDay notifyDay useCompleteMonthsSinceDeath
    useResidualDays : Nat) (permitStillUnexpired : Bool) : Bool :=
  withinWindow 30 deathDay notifyDay &&
  decide (useResidualDays ≤ 30) &&
  (decide (useCompleteMonthsSinceDeath < 3) ||
    (decide (useCompleteMonthsSinceDeath = 3) && decide (useResidualDays = 0))) &&
  permitStillUnexpired

def pmvoTempAbsenceExempt (intendedMonths : Nat) : Bool := decide (intendedMonths ≤ 6)
def pmvoRtcMembers : Nat := 1 + 2

/-- Default term of office under s. 70(3) (3 years); subject to Government determination for a
Chairman/member in the service of Pakistan (s. 70(3) proviso) and re-appointment for another
term or such shorter term as Government may determine (s. 70(4)). -/
def pmvoRtcTermYears : Nat := 3

theorem pmvo_fitness_permit_and_rtc_boundaries :
    pmvoFitnessValidityMonthsLawful true 6 = true ∧
    pmvoFitnessValidityMonthsLawful true 12 = false ∧
    pmvoFitnessValidityMonthsLawful false 5 = false ∧
    pmvoFitnessValidityMonthsLawful false 6 = true ∧
    pmvoFitnessValidityMonthsLawful false 36 = true ∧
    pmvoFitnessValidityMonthsLawful false 37 = false ∧
    pmvoPermitDurationYearsLawful true 0 = false ∧
    pmvoPermitDurationYearsLawful true 1 = true ∧
    pmvoPermitDurationYearsLawful true 3 = true ∧
    pmvoPermitDurationYearsLawful true 4 = false ∧
    pmvoPermitDurationYearsLawful false 2 = false ∧
    pmvoPermitDurationYearsLawful false 3 = true ∧
    pmvoPermitDurationYearsLawful false 5 = true ∧
    pmvoPermitDurationYearsLawful false 6 = false ∧
    pmvoSuccessorPermitUseLawful 10 40 3 0 true = true ∧
    pmvoSuccessorPermitUseLawful 10 40 3 1 true = false ∧
    pmvoSuccessorPermitUseLawful 10 41 1 0 true = false ∧
    pmvoSuccessorPermitUseLawful 10 20 2 15 false = false ∧
    pmvoTempAbsenceExempt 6 = true ∧ pmvoTempAbsenceExempt 7 = false ∧
    pmvoRtcMembers = 3 ∧ pmvoRtcTermYears = 3 := by
  decide +kernel

def pmvoClaimsTribunalClocksText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 67-B(3), 67-E(1)-(2)"
    pdfFile := pmvoPdf
    pdfPage := 46
    verbatim := "(3) No application for compensation under this section shall be entertained unless it is made within ninety days of the accident: | Provided that the Claims Tribunal may entertain an application after the expiry of the said ninety days, if it is satisfied that the applicant was prevented by sufficient cause from making the application in time. | 67-E. Appeal.- (1) Subject to the provisions of sub-section (2), any person aggrieved by an order of the Claims Tribunal awarding or refusing to award compensation, may, within ninety days from the date of the order, prefer an appeal to the prescribed authority | (2) No appeal shall lie under sub-section (1) if the amount in dispute in appeal does not exceed rupees one thousand." }

def pmvoClaimsRecoveryText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 67-F(1)"
    pdfFile := pmvoPdf
    pdfPage := 47
    verbatim := "67-F. Recovery of amount of compensation.- (1) Where any compensation has been awarded by the Claims Tribunal or the prescribed authority, and the same has not been paid to the person to whom it has been awarded, within seven days of the order awarding the compensation-" }

def pmvoThirteenthScheduleText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Thirteenth Schedule [ICT, Act XXV of 2017]"
    pdfFile := pmvoPdf
    pdfPage := 97
    verbatim := "1 Death 300,000 | 2 Permanent loss of limb or vision or hearing 200,000 | 3 Loss of thumb or fingers of hand or toe or fracture or dislocation of bone or emasculation or loss of one eye 100,000 | 4 Permanent disfiguration of the face or head 200,000 | 5 Loss of one or more teeth 25,000 | 6 Any injury which endangers life or which causes the sufferer to be, during the space of twenty days, severe bodily pains or to render him unable to follow his ordinary pursuits. 25,000" }

def pmvoClaimAppTimely (accidentDay appDay : Nat) (sufficientCause : Bool) : Bool :=
  withinWindow 90 accidentDay appDay || (decide (accidentDay ≤ appDay) && sufficientCause)

def pmvoClaimAppealLawful (orderDay appealDay amountInDisputeRupees : Nat) : Bool :=
  withinWindow 90 orderDay appealDay && decide (1000 < amountInDisputeRupees)

/-- Section 67-F(1): recovery via bank guarantee or Collector (as an arrear of land-revenue)
is triggered only when awarded compensation remains unpaid after 7 days from the award order. -/
def pmvoClaimRecoveryTriggered (awardRemainsUnpaid : Bool) (awardDay checkDay : Nat) : Bool :=
  awardRemainsUnpaid && clearDaysElapsed 7 awardDay checkDay

/-- Thirteenth Schedule [ICT, Act XXV of 2017] injury/death compensation categories, covering
every statutory branch including fracture/dislocation of bone, emasculation, and any
life-endangering injury (even without 20 days of severe bodily pain or incapacity). -/
inductive PmvoIctInjuryKind where
  | death
  | permanentLossOfLimbVisionHearing
  | thumbFingerToeOrOneEye
  | fractureOrDislocationOfBone
  | emasculation
  | permanentFaceHeadDisfiguration
  | lossOfTeeth
  | lifeEndangeringInjury
  | twentyDaySeverePainOrIncapacity
  deriving Repr, DecidableEq

def pmvoIctCompensationRupees : PmvoIctInjuryKind → Nat
  | .death => 300000
  | .permanentLossOfLimbVisionHearing => 200000
  | .thumbFingerToeOrOneEye => 100000
  | .fractureOrDislocationOfBone => 100000
  | .emasculation => 100000
  | .permanentFaceHeadDisfiguration => 200000
  | .lossOfTeeth => 25000
  | .lifeEndangeringInjury => 25000
  | .twentyDaySeverePainOrIncapacity => 25000

theorem pmvo_claims_tribunal_and_ict_compensation :
    pmvoClaimAppTimely 10 100 false = true ∧
    pmvoClaimAppTimely 10 101 false = false ∧
    pmvoClaimAppTimely 10 101 true = true ∧
    pmvoClaimAppealLawful 10 100 1000 = false ∧
    pmvoClaimAppealLawful 10 100 1001 = true ∧
    pmvoClaimAppealLawful 10 101 5000 = false ∧
    pmvoClaimRecoveryTriggered true 10 17 = false ∧
    pmvoClaimRecoveryTriggered true 10 18 = true ∧
    pmvoClaimRecoveryTriggered false 10 25 = false ∧
    pmvoIctCompensationRupees .death = 300000 ∧
    pmvoIctCompensationRupees .fractureOrDislocationOfBone = 100000 ∧
    pmvoIctCompensationRupees .emasculation = 100000 ∧
    pmvoIctCompensationRupees .lossOfTeeth = 25000 ∧
    pmvoIctCompensationRupees .lifeEndangeringInjury = 25000 ∧
    pmvoIctCompensationRupees .twentyDaySeverePainOrIncapacity = 25000 := by
  decide +kernel

def pmvoWeighmentAndSpeedText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 75(1), 77"
    pdfFile := pmvoPdf
    pdfPage := 54
    verbatim := "within a distance of one mile from any point on the forward route or within a distance of five miles from the destination of the vehicle for weighment;" }

def pmvoEighthSchedulePart1Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Eighth Schedule Item 1"
    pdfFile := pmvoPdf
    pdfPage := 87
    verbatim := "(i) if the vehicle is a motor car 95 | (ii) if the vehicle is a motor cycle.. 70 | (iii) if the vehicle is a motor cab 80 | (iv) if the vehicle is a public service vehicle, other than motor cab, capable of carrying not more than 14 passengers excluding driver 70 | if the vehicle is a public service vehicle capable of carrying more than 14 passengers excluding driver 65 | if the vehicle, being motor-car or motor-cab, is drawing a twowheeled trailer of a laden weight not exceeding 800 kilograms, and if all the wheels of the vehicle are fitted with pneumatic tyres.. 50 | any other vehicle, including rickshaw and an invalid carriage.. 30" }

def pmvoEighthSchedulePart2Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Eighth Schedule Items 2-4"
    pdfFile := pmvoPdf
    pdfPage := 88
    verbatim := "(a) if all the wheels are fitted with pneumatic tyres and the vehicle is a delivery van and is not drawing a trailer.. | (b) if all the wheels are fitted with pneumatic tyres and the registered laden weight of the vehicle does not exceed 10200 kilograms and the vehicle is not drawing a trailer.. | (c) in any other case........ 80 50 25 | 3. Tractors- (a) if drawing not more than one trailer and all the wheels of the tractor and trailer are fitted with pneumatic tyres.. (b) in any other case.... 25 10 | 4. Locomotives, whether drawing a trailer or not.... 10" }

inductive PmvoSpeedClass where
  | motorCarPneumatic
  | motorCyclePneumatic
  | motorCabPneumatic
  | psvUpTo14Passengers
  | psvOver14Passengers
  | carOrCabWithLightTrailer800Kg
  | otherPassengerInclRickshaw
  | deliveryVanPneumatic
  | goodsUpTo10200KgPneumatic
  | otherGoodsVehicle
  | tractorWithAtMostOnePneumaticTrailer
  | otherTractor
  | locomotive
  deriving Repr, DecidableEq

def pmvoMaxSpeedKph : PmvoSpeedClass → Nat
  | .motorCarPneumatic => 95
  | .motorCyclePneumatic => 70
  | .motorCabPneumatic => 80
  | .psvUpTo14Passengers => 70
  | .psvOver14Passengers => 65
  | .carOrCabWithLightTrailer800Kg => 50
  | .otherPassengerInclRickshaw => 30
  | .deliveryVanPneumatic => 80
  | .goodsUpTo10200KgPneumatic => 50
  | .otherGoodsVehicle => 25
  | .tractorWithAtMostOnePneumaticTrailer => 25
  | .otherTractor => 10
  | .locomotive => 10

def pmvoWeighmentDiversionLawful (milesFromRoute milesFromDestination : Nat) : Bool :=
  decide (milesFromRoute ≤ 1) || decide (milesFromDestination ≤ 5)

theorem pmvo_speed_ceiling_at_most_95 (c : PmvoSpeedClass) : pmvoMaxSpeedKph c ≤ 95 := by
  cases c <;> decide +kernel

theorem pmvo_weighment_and_speed_boundaries :
    pmvoWeighmentDiversionLawful 1 10 = true ∧
    pmvoWeighmentDiversionLawful 2 5 = true ∧
    pmvoWeighmentDiversionLawful 2 6 = false ∧
    pmvoMaxSpeedKph .psvOver14Passengers < pmvoMaxSpeedKph .psvUpTo14Passengers ∧
    pmvoMaxSpeedKph .otherGoodsVehicle < pmvoMaxSpeedKph .goodsUpTo10200KgPneumatic ∧
    pmvoMaxSpeedKph .goodsUpTo10200KgPneumatic < pmvoMaxSpeedKph .deliveryVanPneumatic ∧
    pmvoMaxSpeedKph .locomotive = 10 := by
  decide +kernel

def pmvoDocProduceText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 90(3)"
    pdfFile := pmvoPdf
    pdfPage := 57
    verbatim := "if such person produces the licence or certificates within ten days at any police station in the Province which he specifies to the officer or authority making the demand: | Provided that, except to such extent and with such modifications as may be prescribed, the provisions of this sub-section shall not apply to a driver driving as a paid employee, or to the driver of a transport vehicle or to any person required to produce the certificate of registration or the certificate of fitness of a transport vehicle." }

def pmvoAccidentAndInspectClocksText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 94(d), 95 proviso"
    pdfFile := pmvoPdf
    pdfPage := 58
    verbatim := "report the circumstances of occurrence at the nearest police station as soon as possible, and in any case within twenty-four hours of the occurrence. | the vehicle shall be returned without unnecessary delay, and in no case later than forty-eight hours of its removal." }

def pmvoArrestMedicalExamText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 113(1) proviso"
    pdfFile := pmvoPdf
    pdfPage := 63
    verbatim := "Provided that any person so arrested in connection with an offence punishable under section 100 shall be subjected to a medical examination by a registered medical practitioner within two hours of his arrest, and if not to subjected within the said period of two hours shall be released from custody." }

def pmvoSpotFineAndNoticeText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 116A(3) [ICT]"
    pdfFile := pmvoPdf
    pdfPage := 64
    verbatim := "pay, within seven days from the date of delivery of the charge under sub-section (2), the penalty specified for the offence in the Twelfth Schedule" }

def pmvoConvictionRestrictionText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Section 117"
    pdfFile := pmvoPdf
    pdfPage := 65
    verbatim := "117. Restriction on conviction.- No person prosecuted for an offence punishable under section 99 * * * shall be convicted unless__ | (a) he was warned at the time the offence was committed | (b) within fourteen days from the commission of the offence, a notice specifying the nature of the offence and the time and place where it is alleged to have been committed was served on or sent by registered post | (c) within twenty-eight days from the commission of the offence, a summons for the offence was served on him:" }

/-- Section 90(3) & proviso: 10-day delayed-production grace window at a nominated police
station when documents are not in possession on demand. Immediate production on demand under
s. 90(1)–(2) is ALWAYS compliant for every driver (including paid and transport drivers).
Absent prescribed modifications, the 10-day grace window does not apply to a paid employee,
a transport-vehicle driver, or any person required to produce the registration or fitness
certificate of a transport vehicle. -/
def pmvoDocDelayedProductionGraceAvailable
    (isPaidOrTransportDriver isTransportRegOrFitnessDemand : Bool)
    (demandDay produceDay : Nat) : Bool :=
  (!isPaidOrTransportDriver) && (!isTransportRegOrFitnessDemand) &&
    withinWindow 10 demandDay produceDay

def pmvoS100CustodyLawful (arrestHour examHour : Nat) : Bool :=
  withinWindow 2 arrestHour examHour

def pmvoIctSpotFineTimely (deliveryDay payDay : Nat) : Bool :=
  withinWindow 7 deliveryDay payDay

/-- Precondition to conviction under s. 99 (subject to s. 117 proviso exceptions). -/
def pmvoS99ConvictionPreconditionMet (warnedAtScene provisoApplies : Bool)
    (offenceDay noticeDay summonsDay : Nat) (noticeSent summonsServed : Bool) : Bool :=
  warnedAtScene || provisoApplies ||
  (noticeSent && withinWindow 14 offenceDay noticeDay) ||
  (summonsServed && withinWindow 28 offenceDay summonsDay)

theorem pmvo_procedure_clocks :
    pmvoDocDelayedProductionGraceAvailable false false 1 11 = true ∧
    pmvoDocDelayedProductionGraceAvailable false false 1 12 = false ∧
    pmvoDocDelayedProductionGraceAvailable true false 1 1 = false ∧
    pmvoDocDelayedProductionGraceAvailable false true 1 5 = false ∧
    pmvoS100CustodyLawful 10 12 = true ∧ pmvoS100CustodyLawful 10 13 = false ∧
    pmvoIctSpotFineTimely 5 12 = true ∧ pmvoIctSpotFineTimely 5 13 = false ∧
    pmvoS99ConvictionPreconditionMet false false 10 24 50 true false = true ∧
    pmvoS99ConvictionPreconditionMet false false 10 25 50 true false = false ∧
    pmvoS99ConvictionPreconditionMet false false 10 50 38 false true = true ∧
    pmvoS99ConvictionPreconditionMet false false 10 50 39 false true = false := by
  decide +kernel

def pmvoOffencesS97To98Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 97, 98(1)-(2)"
    pdfFile := pmvoPdf
    pdfPage := 59
    verbatim := "97. Offences relating to licences.- | shall be punished with imprisonment of either description for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both | if the vehicle so driven is a transport vehicle or, the licence so applied for, obtained or used is a licence to drive a transport vehicle, shall be punished with imprisonment which may extend to two years and with fine which may extend to rupees one thousand | 98. Driving at excessive speed.- (1) Whoever drives a motor vehicle in contravention of section 75 shall be punished with fine which may extend to one hundred rupees, and when the vehicle is a transport vehicle, with a fine which shall not be less than one hundred rupees and which may extend to five hundred rupees. | (2) Whoever causes any person who is employed by him or is subject to his control to drive a motor vehicle in contravention of section 75 shall be punished with fine which may extend to two hundred rupees, and when the vehicle is a transport vehicle, with a fine which may extend to five hundred rupees." }

def pmvoOffencesS99To101Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 99(1)-(2), 100, 101"
    pdfFile := pmvoPdf
    pdfPage := 60
    verbatim := "99. Driving recklessly or dangerously.- (1) | imprisonment of either description for a term which may extend to six months, or with fine which may extend to five hundred rupees, and if the vehicle be a transport vehicle, with imprisonment which may extend to one year and with a fine which may extend to one thousand rupees. | (2) Whoever, having been previously convicted of an offence specified in sub-section (1) shall, within three years of such conviction, be guilty of an offence punishable under that sub-section, shall be subject for every such subsequent offence to imprisonment of either description for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both, and where the vehicle is a transport vehicle, with imprisonment which may extend to four years and with fine which may extend to one thousand rupees. | 100. Driving while under the influence of drink or drugs.- | imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both | subsequent offence to imprisonment of either description for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both. | 101. Driving when mentally or physically unfit to drive.- | fine which may extend to two hundred rupees | subsequent offence to fine which may extend to five hundred rupees." }

def pmvoOffencesS103To108Text : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 103, 104, 105, 106(1)-(2), 107, 108"
    pdfFile := pmvoPdf
    pdfPage := 61
    verbatim := "103. Racing and trials of speed.- | imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both. | 104. Using vehicle in unsafe condition.- | imprisonment for a term which may extend to one month, or with fine which may extend to five hundred rupees, or with both, or if as a result of such defect an accident causing bodily injury to any person or animal or damage to property takes place, with imprisonment which may extend to six months, or with fine which may extend to one thousand rupees, or with both. | 105. Sale of vehicle in or alteration of vehicle to a condition contravening this Ordinance.- | fine which may extend to two hundred rupees: | 106. Using vehicle without permit.- | imprisonment for a term which may extend to six month, or with fine which may extend to five hundred rupees | subsequent offence to imprisonment for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both. | provided that the person using the vehicle reports such use to the Regional Transport Authority within seven days. | 107. Driving vehicle exceeding permissible weight.- | fine which may extend to one hundred rupees | subsequent offence to fine which may extend to five hundred rupees. | 108. Penalty for failing to stop in case of accident or failure to furnish information etc.- | imprisonment which may extend to six months, or with fine which may extend to one thousand rupees, or with both." }

def pmvoOffencesS109To112AAText : StatutoryText :=
  { act := "Provincial Motor Vehicles Ordinance, 1965 (W.P. Ordinance XIX of 1965)"
    citation := "Sections 109, 110, 111, 111A, 112, 112AA"
    pdfFile := pmvoPdf
    pdfPage := 62
    verbatim := "109. Taking vehicle without authority.- | imprisonment which may extend to three months, or with fine which may extend to five hundred rupees, or with both: | 110. Unauthorised interference with vehicle.- | imprisonment which may extend to one month or with fine which may extend to two hundred rupees, or with both. | 111. Disobedience of orders, obstruction and refusal of information.- | fine which may extend to two hundred rupees. | 111A. Penalty for contravention of rules relating to appliances.- | fine which may extend to five hundred rupees | 112. General provision for punishment of offences not otherwise provided for.- | fine which may extend to one hundred rupees | subsequent offence to fine which may extend to five hundred rupees. | (2) A person who fails to comply with sub-section (1) shall be punishable with fine which may extend to three thousand rupees. | (3) Any person who uses warning devices sounding or warning lights of ambulance or fire brigade vehicle without reasonable cause or without authorization shall be punishable with fine which may extend to five thousand rupees or imprisonment which may extend to six months or with both." }

inductive PmvoOffence where
  | licenceOffence (transport : Bool)
  | speedingDriver (transport : Bool)
  | speedingEmployer (transport : Bool)
  | recklessDriving (transport repeatWithin3Years : Bool)
  | drinkOrDrugs (isRepeat : Bool)
  | unfitDriving (isRepeat : Bool)
  | racingS103
  | unsafeCondition (causedAccident : Bool)
  | unsafeSaleOrAlterationS105
  | noPermit (isRepeat : Bool)
  | overweight (isRepeat : Bool)
  | accidentFailStopOrReportS108
  | takingWithoutAuthorityS109
  | tamperingS110
  | disobedienceObstructionS111
  | prohibitedApplianceS111A
  | generalOffence (isRepeat : Bool)
  | obstructEmergencyVehicleS112AA_2
  | unauthorizedSirenOrLightsS112AA_3
  deriving Repr, DecidableEq

def pmvoPenalty : PmvoOffence → PenaltyCeiling
  | .licenceOffence false => ⟨.term 6, .rupees 500⟩
  | .licenceOffence true => ⟨.term 24, .rupees 1000⟩
  | .speedingDriver false => ⟨.none, .rupees 100⟩
  | .speedingDriver true => ⟨.none, .band 100 500⟩
  | .speedingEmployer false => ⟨.none, .rupees 200⟩
  | .speedingEmployer true => ⟨.none, .rupees 500⟩
  | .recklessDriving false false => ⟨.term 6, .rupees 500⟩
  | .recklessDriving true false => ⟨.term 12, .rupees 1000⟩
  | .recklessDriving false true => ⟨.term 24, .rupees 1000⟩
  | .recklessDriving true true => ⟨.term 48, .rupees 1000⟩
  | .drinkOrDrugs false => ⟨.term 6, .rupees 1000⟩
  | .drinkOrDrugs true => ⟨.term 24, .rupees 1000⟩
  | .unfitDriving false => ⟨.none, .rupees 200⟩
  | .unfitDriving true => ⟨.none, .rupees 500⟩
  | .racingS103 => ⟨.term 6, .rupees 1000⟩
  | .unsafeCondition false => ⟨.term 1, .rupees 500⟩
  | .unsafeCondition true => ⟨.term 6, .rupees 1000⟩
  | .unsafeSaleOrAlterationS105 => ⟨.none, .rupees 200⟩
  | .noPermit false => ⟨.term 6, .rupees 500⟩
  | .noPermit true => ⟨.term 24, .rupees 1000⟩
  | .overweight false => ⟨.none, .rupees 100⟩
  | .overweight true => ⟨.none, .rupees 500⟩
  | .accidentFailStopOrReportS108 => ⟨.term 6, .rupees 1000⟩
  | .takingWithoutAuthorityS109 => ⟨.term 3, .rupees 500⟩
  | .tamperingS110 => ⟨.term 1, .rupees 200⟩
  | .disobedienceObstructionS111 => ⟨.none, .rupees 200⟩
  | .prohibitedApplianceS111A => ⟨.none, .rupees 500⟩
  | .generalOffence false => ⟨.none, .rupees 100⟩
  | .generalOffence true => ⟨.none, .rupees 500⟩
  | .obstructEmergencyVehicleS112AA_2 => ⟨.none, .rupees 3000⟩
  | .unauthorizedSirenOrLightsS112AA_3 => ⟨.term 6, .rupees 5000⟩

def pmvoS99RepeatWindowApplies (prevConvictionYear newOffenceYear : Nat) : Bool :=
  withinWindow 3 prevConvictionYear newOffenceYear

def pmvoEmergencyPermitlessReportTimely (useDay reportDay : Nat) : Bool :=
  withinWindow 7 useDay reportDay

theorem pmvo_transport_and_repeat_escalations (r : Bool) :
    (pmvoPenalty (.recklessDriving false r)).prisonMonths <
      (pmvoPenalty (.recklessDriving true r)).prisonMonths ∧
    (pmvoPenalty (.licenceOffence false)).prisonMonths <
      (pmvoPenalty (.licenceOffence true)).prisonMonths ∧
    (pmvoPenalty (.speedingDriver false)).fineMax = some 100 ∧
    (pmvoPenalty (.speedingDriver true)).fineMax = some 500 ∧
    (pmvoPenalty (.drinkOrDrugs false)).prisonMonths <
      (pmvoPenalty (.drinkOrDrugs true)).prisonMonths ∧
    (pmvoPenalty (.noPermit false)).prisonMonths <
      (pmvoPenalty (.noPermit true)).prisonMonths ∧
    (pmvoPenalty (.unsafeCondition false)).prisonMonths <
      (pmvoPenalty (.unsafeCondition true)).prisonMonths := by
  cases r <;> decide +kernel

/-- Cross-statute comparison of driver age regimes: at age 21 a driver meets NHSO s. 4(1)(b)
for a transport vehicle but is barred from heavy transport vehicles under PMVO s. 4(1)(iv);
at age 61 a driver is barred from driving a transport vehicle on a national highway under
NHSO s. 4(1)(c), whereas PMVO s. 4(2)(a) permits driving with a 12-month medical endorsement. -/
theorem nhso_vs_pmvo_driver_age_divergences :
    nhsoDriverAgeLawful .transportOrPsv 21 = true ∧
    pmvoDriverAgeLawful .heavyTransportVehicle 21 = false ∧
    nhsoDriverAgeLawful .transportOrPsv 61 = false ∧
    pmvoDriverAgeLawful .heavyTransportVehicle 61 = true ∧
    pmvoOver50MedicalEndorsementRequired 61 = true := by
  decide +kernel

theorem pmvo_highest_penalties :
    (pmvoPenalty (.recklessDriving true true)).prisonMonths = 48 ∧
    (pmvoPenalty .unauthorizedSirenOrLightsS112AA_3).fineMax = some 5000 ∧
    pmvoS99RepeatWindowApplies 2020 2023 = true ∧
    pmvoS99RepeatWindowApplies 2020 2024 = false ∧
    pmvoEmergencyPermitlessReportTimely 1 8 = true ∧
    pmvoEmergencyPermitlessReportTimely 1 9 = false := by
  decide +kernel

/-! ## 3. Karachi Port Trust Act, 1886 (Bombay Act VI of 1886) -/

def kptExtentText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 1"
    pdfFile := kptPdf
    pdfPage := 7
    verbatim := "Short Title - This Act may be called the Karachi Port Trust Act, 1886." }

def kptBoardCompositionS5S6Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 5, 6(1)-(3)"
    pdfFile := kptPdf
    pdfPage := 8
    verbatim := "5. Number of trustees - The Board shall consist of eleven members. | Government shall from time to time appoint a person to be Chairman of the Board. | The Chairman shall be a trustee. | (2) The Board shall elect at its first meeting held at the beginning of each year of the term of the trustees composing that Board one of the trustees to be Vice-Chairman of the Board for a period of one year expiring with expiry of that year of the term. | (3) In the event of the death, resignation or disqualification of the Vice-Chairman or his absence from four successive meetings of the Board, the Board shall elect a successor who shall hold office, for the remainder of his predecessor’s period of office." }

def kptBoardNominationS7Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 7(1)"
    pdfFile := kptPdf
    pdfPage := 9
    verbatim := "Of the remaining trustees, one shall be elected by the Chamber and Industry, Karachi, one shall be elected by the Karachi Chamber of Commerce and Industry, Karachi, one shall be elected by the Karachi Cotton Association, Karachi, one shall be elected by the Pakistan Shipowners Association, Karachi, one shall be elected by the Karachi Municipal Corporation, and five, of whom one shall be a non-official associated with the Karachi Port Trust Labour Unions, shall be appointed by the Federal Government." }

def kptTrusteeTermText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 11"
    pdfFile := kptPdf
    pdfPage := 10
    verbatim := "Every trustee other than the Chairman, shall unless he becomes in the meantime disqualified, hold office for a term of two years. | Provided that the Federal Government may by notification in the official Gazette, extend or reduce the term for such period as may be specified in the notification." }

def kptActingAndDisqualS13S15Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 13(2), 15(1)(b), 15(1)(e)(i)"
    pdfFile := kptPdf
    pdfPage := 11
    verbatim := "If a trustee departs from Karachi with an intention of being absent for a period of three months or more, a person shall be elected or appointed as aforesaid to act for such trustee during his absence | (b) has been convicted and sentenced to imprisonment for an offence punishable with imprisonment for a term exceeding six months | paid back the loan advance or credit amounting to one million rupees or more including any mark-up accrued thereon, obtained from any bank, financial institution or corporate body in his personal name or any business concern mainly owned by or having any share in such business concern for more than one year from the due date;" }

def kptDisqualTaxUtilityAndProvisoText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 15(1)(e)(ii)-(iii), 15(2)(f)"
    pdfFile := kptPdf
    pdfPage := 12
    verbatim := "(ii) paid the tax amounting to fifty thousand or more in respect of each category of tax for over six months; and | (iii) paid the utility expenses, including telephone, electricity, gas and water charges, amounting to twenty-five thousand rupees or more for each utility for over six months. | (f) the occasional sale to the Board, to a value not exceeding two thousand rupees in any one official year, of any article in which he trades." }

def kptVacationOfOfficeText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 15A(1)(b)"
    pdfFile := kptPdf
    pdfPage := 13
    verbatim := "(b) is absent from the meetings of the Board for a period exceeding twelve consecutive months, or without the permission of the Board from six consecutive ordinary meetings of the Board;" }

def kptFeesAndMeetingsText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 16(2), 17(2)(a)"
    pdfFile := kptPdf
    pdfPage := 14
    verbatim := "subject to a maximum of one thousand rupees. | (a) Two ordinary meetings in each month. That two ordinary meetings at least shall be held in every month." }

def kptQuorumAndCastingVoteText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 17(2)(b), (c), (e)"
    pdfFile := kptPdf
    pdfPage := 15
    verbatim := "(b) Special meetings. That the Chairman may, whenever he thinks fit and shall, upon the written request of not less than three trustees, call a special meeting; | (c) Quorum. That no business shall be transacted at any meeting unless at least four trustees are present from the beginning to the end of such meeting. | (e) Questions to be decided by a majority of votes. That all questions shall be decided by a majority of votes of the trustees present, the president having second or casting vote in all cases or equality of votes." }

def kptCommitteeQuorumText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 17(5)-(6)"
    pdfFile := kptPdf
    pdfPage := 16
    verbatim := "upon the written request of not less than two members of a committee, call a special meeting of such committee. | Questions at any meeting of a committee shall be decided by a majority of votes of the members present, and in case of an equal division of votes, the Chairman of the meeting shall have a second or casting vote, but no business shall be transacted at any such meeting unless at least two-thirds of the members of the Committee are present from the beginning to the end thereof." }

def kptBoardChairmanSeats : Nat := 1
def kptBoardElectedSeats : Nat := 5
def kptBoardAppointedSeats : Nat := 5
def kptBoardTotalSeats : Nat := kptBoardChairmanSeats + kptBoardElectedSeats + kptBoardAppointedSeats

/-- Default term of office for trustees other than the Chairman under s. 11 (2 years), subject
to Federal Government Gazette notification extending or reducing the term under s. 11 proviso;
the Chairman holds office for such period as the Federal Government from time to time decides. -/
def kptTrusteeTermYears : Nat := 2

/-- Default term of office of a Vice-Chairman elected at the start of each board year under
s. 6(2) (1 year); a casual-vacancy successor elected under s. 6(3) holds office only for the
remainder of his predecessor's period of office. -/
def kptViceChairmanTermYears : Nat := 1
def kptViceChairmanVacateSuccessiveAbsences : Nat := 4
def kptActingTrusteeRequired (intendedAbsenceMonths : Nat) : Bool :=
  decide (3 ≤ intendedAbsenceMonths)
def kptTrusteeFeeCapRupees : Nat := 1000
def kptMinOrdinaryMeetingsPerMonth : Nat := 2
def kptSpecialMeetingRequisitionMin : Nat := 3
def kptCommitteeSpecialMeetingRequisitionMin : Nat := 2

def kptTrusteeDisqualifiedByDefault (loanAmt loanOverdueMonths taxAmt taxOverdueMonths
    utilityAmt utilityOverdueMonths : Nat) : Bool :=
  (decide (1000000 ≤ loanAmt) && decide (12 < loanOverdueMonths)) ||
  (decide (50000 ≤ taxAmt) && decide (6 < taxOverdueMonths)) ||
  (decide (25000 ≤ utilityAmt) && decide (6 < utilityOverdueMonths))

def kptOccasionalSaleExempt (annualSaleRupees : Nat) : Bool :=
  decide (annualSaleRupees ≤ 2000)

def kptTrusteeVacatesByAbsence (consecutiveAbsentMonths unexcusedConsecutiveOrdinary : Nat) :
    Bool :=
  decide (12 < consecutiveAbsentMonths) || decide (6 ≤ unexcusedConsecutiveOrdinary)

/-- Board quorum under s. 17(2)(c): at least 4 trustees continuously present from the beginning
to the end of the meeting (`presentFromBeginningToEnd`, within the 11-member Board). -/
def kptBoardQuorumMet (presentFromBeginningToEnd : Nat) : Bool :=
  decide (4 ≤ presentFromBeginningToEnd) && decide (presentFromBeginningToEnd ≤ kptBoardTotalSeats)

/-- Decision rule with casting vote on tie (s. 17(2)(e) and s. 17(6)): carries if `forVotes >
againstVotes`, or on equality (`forVotes = againstVotes`) if the presiding officer casts the
casting vote in favour. -/
def kptMotionCarried (forVotes againstVotes : Nat) (presidentCastingVoteFor : Bool) : Bool :=
  decide (againstVotes < forVotes) ||
    (decide (forVotes = againstVotes) && presidentCastingVoteFor)

/-- Committee quorum under s. 17(6): at least two-thirds of the committee members continuously
present from the beginning to the end of the meeting (`0 < committeeSize`). -/
def kptCommitteeQuorumMet (committeeSize presentFromBeginningToEnd : Nat) : Bool :=
  twoThirdsQuorum committeeSize presentFromBeginningToEnd

theorem kpt_board_composition_and_governance :
    kptBoardTotalSeats = 11 ∧
    kptTrusteeTermYears = 2 ∧ kptViceChairmanTermYears = 1 ∧
    kptViceChairmanVacateSuccessiveAbsences = 4 ∧
    kptActingTrusteeRequired 2 = false ∧ kptActingTrusteeRequired 3 = true ∧
    kptTrusteeFeeCapRupees = 1000 ∧ kptMinOrdinaryMeetingsPerMonth = 2 ∧
    kptSpecialMeetingRequisitionMin = 3 ∧ kptCommitteeSpecialMeetingRequisitionMin = 2 ∧
    kptBoardQuorumMet 3 = false ∧ kptBoardQuorumMet 4 = true ∧
    kptBoardQuorumMet 11 = true ∧ kptBoardQuorumMet 12 = false ∧
    kptTrusteeDisqualifiedByDefault 1000000 12 0 0 0 0 = false ∧
    kptTrusteeDisqualifiedByDefault 1000000 13 0 0 0 0 = true ∧
    kptTrusteeDisqualifiedByDefault 0 0 50000 6 0 0 = false ∧
    kptTrusteeDisqualifiedByDefault 0 0 50000 7 0 0 = true ∧
    kptTrusteeDisqualifiedByDefault 0 0 0 0 25000 6 = false ∧
    kptTrusteeDisqualifiedByDefault 0 0 0 0 25000 7 = true ∧
    kptOccasionalSaleExempt 2000 = true ∧ kptOccasionalSaleExempt 2001 = false ∧
    kptTrusteeVacatesByAbsence 12 5 = false ∧
    kptTrusteeVacatesByAbsence 13 0 = true ∧
    kptTrusteeVacatesByAbsence 0 6 = true := by
  decide +kernel

theorem kpt_casting_vote_decides_every_tie (n : Nat) (chairFor : Bool) :
    kptMotionCarried n n chairFor = chairFor := by
  dsimp only [kptMotionCarried]
  rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true (Eq.refl n)]
  cases chairFor <;> rfl

theorem kpt_strict_majority_overrides_casting_vote {f a : Nat} (h : a < f) (chairFor : Bool) :
    kptMotionCarried f a chairFor = true := by
  dsimp only [kptMotionCarried]
  rw [decide_eq_true h]
  rfl

/-- A Board quorum of 4 trustees (s. 17(2)(c)) is strictly less than half of the 11-member
Board (`2 * 4 < 11`). -/
theorem kpt_board_quorum_below_half_board : 2 * 4 < kptBoardTotalSeats := by
  decide +kernel

theorem kpt_committee_quorum_exact_table :
    kptCommitteeQuorumMet 0 0 = false ∧
    kptCommitteeQuorumMet 3 1 = false ∧ kptCommitteeQuorumMet 3 2 = true ∧
    kptCommitteeQuorumMet 4 2 = false ∧ kptCommitteeQuorumMet 4 3 = true ∧
    kptCommitteeQuorumMet 5 3 = false ∧ kptCommitteeQuorumMet 5 4 = true ∧
    kptCommitteeQuorumMet 6 3 = false ∧ kptCommitteeQuorumMet 6 4 = true ∧
    kptCommitteeQuorumMet 11 7 = false ∧ kptCommitteeQuorumMet 11 8 = true ∧
    ceilTwoThirds 3 = 2 ∧ ceilTwoThirds 4 = 3 ∧ ceilTwoThirds 5 = 4 ∧
    ceilTwoThirds 6 = 4 ∧ ceilTwoThirds 11 = 8 := by
  decide +kernel

def kptContractThresholdsText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 18(1A)-(6)"
    pdfFile := kptPdf
    pdfPage := 17
    verbatim := "dispose of any moveable property the depreciated value of which does not exceed five hundred thousand rupees and which in his opinion, is no longer required or useful for the purposes of the Port. | lease of immoveable property for a term exceeding twenty-five years with an option to renew for a like period of twenty-five | expenditure exceeding two hundred fifty thousand rupees not reported forthwith under section 67 | estimated cost of which exceeds one million rupees the sanction of the Board on a plan and estimate submitted to, and considered and approved by them, is required. | (a) of a lease for a period exceeding one year | exceeds one million rupees the sanction of the Board is required." }

def kptContractExecutionAndCompoundText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 18(7)-(8), 19 proviso"
    pdfFile := kptPdf
    pdfPage := 18
    verbatim := "Every contract entered into by or on behalf of the Board other than a contract to which sub-section (7) applies shall be in writing, and shall be signed by the Chairman and two other trustees, and shall be sealed with the common seal of the Board. | Provided that the Chairman may compound or compromise any claim or demand not exceeding two hundred thousand rupees." }

def kptMunicipalTaxRatioText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 28A(2)-(3)"
    pdfFile := kptPdf
    pdfPage := 26
    verbatim := "Every such decision of government shall hold good for a term of five years | The sum to be paid annually to the Municipal Corporation of the City of Karachi by the Board shall be nineteenth-twentieths of the amount which will be payable by an ordinary owner of buildings or lands in the City of Karachi on account of property taxes" }

/-- Section 18(1A): Chairman may dispose of moveable property only if its depreciated value
does not exceed Rs. 500,000 AND in the Chairman's opinion it is no longer required or useful
for the purposes of the Port. -/
def kptChairmanMovableDisposalLawful (inChairmanOpinionNoLongerUseful : Bool)
    (depreciatedRupees : Nat) : Bool :=
  inChairmanOpinionNoLongerUseful && decide (depreciatedRupees ≤ 500000)

/-- Section 18(2): previous sanction of Government is required for a lease of immoveable
property exceeding 25 years with an option to renew for a like period of 25 years (i.e.
initial term `> 25` years or renewal option `> 25` years), as well as for any sale or other
transfer of immoveable property. -/
def kptGovSanctionNeededForLease (initialYears renewalOptionYears : Nat) : Bool :=
  decide (25 < initialYears) || decide (25 < renewalOptionYears)

def kptBoardResolutionNeededForLease (leaseYears : Nat) : Bool := decide (1 < leaseYears)
def kptGovEstimateNeededNonEmergency (costRupees : Nat) : Bool := decide (250000 < costRupees)
def kptBoardSanctionNeededNewWorkOrMovable (costRupees : Nat) : Bool :=
  decide (1000000 < costRupees)
def kptChairmanCompoundLawful (claimRupees : Nat) : Bool := decide (claimRupees ≤ 200000)

/-- Section 18(8): signatories (`Chairman + 2 other trustees`, plus Board common seal) required
for contracts OTHER than those governed by s. 18(7); s. 18(7) contracts (not covered by
ss. 18(2)–(6)) are sanctioned and executed by the Chairman or an officer delegated in writing
under s. 18(7) proviso. -/
def kptContractSignatories : Nat := 1 + 2
def kptMunicipalValuationTermYears : Nat := 5

/-- Exact 19/20 municipal property tax ratio under s. 28A(3) (printed `"nineteenth-twentieths"`). -/
def kptMunicipalTaxRelation (ordinaryTax boardPayment : Nat) : Prop :=
  20 * boardPayment = 19 * ordinaryTax

theorem kpt_contract_and_tax_thresholds :
    kptChairmanMovableDisposalLawful true 500000 = true ∧
    kptChairmanMovableDisposalLawful true 500001 = false ∧
    kptChairmanMovableDisposalLawful false 100000 = false ∧
    kptGovSanctionNeededForLease 25 0 = false ∧
    kptGovSanctionNeededForLease 25 25 = false ∧
    kptGovSanctionNeededForLease 25 26 = true ∧
    kptGovSanctionNeededForLease 26 0 = true ∧
    kptBoardResolutionNeededForLease 1 = false ∧ kptBoardResolutionNeededForLease 2 = true ∧
    kptGovEstimateNeededNonEmergency 250000 = false ∧
    kptGovEstimateNeededNonEmergency 250001 = true ∧
    kptBoardSanctionNeededNewWorkOrMovable 1000000 = false ∧
    kptBoardSanctionNeededNewWorkOrMovable 1000001 = true ∧
    kptChairmanCompoundLawful 200000 = true ∧ kptChairmanCompoundLawful 200001 = false ∧
    kptContractSignatories = 3 ∧ kptMunicipalValuationTermYears = 5 := by
  decide +kernel

theorem kpt_municipal_tax_strictly_less_than_ordinary {ordinary board : Nat}
    (hpos : 0 < ordinary) (hrel : kptMunicipalTaxRelation ordinary board) :
    board < ordinary := by
  dsimp only [kptMunicipalTaxRelation] at hrel
  have hlt : 20 * board < 20 * ordinary := by
    rw [hrel]
    have h19 : 19 * ordinary + ordinary = 20 * ordinary := by
      have h1 : 1 * ordinary = ordinary := Nat.one_mul ordinary
      have hsum : (19 + 1) * ordinary = 19 * ordinary + 1 * ordinary := z_add_mul 19 1 ordinary
      rw [h1] at hsum
      exact hsum.symm
    rw [← h19]
    exact Nat.lt_add_of_pos_right hpos
  exact z_lt_of_mul_lt_mul_left hlt

def kptWharfRemovalAndReceiptText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 35, 37"
    pdfFile := kptPdf
    pdfPage := 31
    verbatim := "not exceeding two hundred thousand rupees for each day of twenty-four hours, or portion of such day, during which such vessel remains at such wharf, quay, stage, jetty or pier: | Provided that in the case of a vessel ordered to be removed such charge shall not commence to be made till after the expiry of twelve hours from the service of such notice as aforesaid | give to the Master of such vessel a receipt in the form of a provisional out turn report within seventy-two hours of the completion of the discharge of the vessel:" }

def kptWarehouseRemovalText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 49"
    pdfFile := kptPdf
    pdfPage := 37
    verbatim := "Whenever goods, which have been landed have, without any default on the part of the Board, been left for five clear days on or in any wharf or shed belonging to the Board, the Board may cause such goods to be removed either to any warehouse belonging to them, or, with the consent of the Chief Officer Customs, to a public warehouse;" }

def kptGoodsSaleS50Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 50"
    pdfFile := kptPdf
    pdfPage := 38
    verbatim := "at the expiration of two months from the time when the goods were placed in their custody, or seized and detained for rents due sell by public auction the said goods | Before making such sale at least ten days’ notice of the same shall be given by publication thereof in the official Gazette and in two local newspapers. | Provided that, if such goods are of so perishable a nature as, in the opinion of the officer appointed by the Board in that behalf to render early or immediate sale necessary or advisable, the Board may within such period being not less than twenty-four hours after the landing of the goods, as they think fit, sell by public auction the said goods" }

def kptUnclaimedGoodsSaleS50AText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 50A(2)-(3)"
    pdfFile := kptPdf
    pdfPage := 39
    verbatim := "(2) Such notice shall be published and served in the manner prescribed in paragraph 2, 3 and 4 of section 50 but where the owner is not known or the notice cannot be served upon him or he does not comply with the notice, the Board may sell the goods by public auction after the expiration of thirty days from the date on which such goods were placed in the custody of the Board as may be prescribed by by-laws made under this Act. | (3) The Federal Government may, by notification in the official Gazette, exempt any goods or class of goods from the operation of this section." }

def kptSurplusAndVesselDistraintText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 51, 52"
    pdfFile := kptPdf
    pdfPage := 40
    verbatim := "Provided such application be made within one year from the sale, or reason be shown to the satisfaction of the Board why such application was not so made | remain unpaid for the space of fifteen days next after any such distress or arrest shall have been so made, the Board may cause the vessel, or other thing so distrained or arrested, to be sold" }

def kptBudgetAndAuditClocksText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 62, 64"
    pdfFile := kptPdf
    pdfPage := 51
    verbatim := "at a special meeting to be held not later than sixty days preceding the commencement of the then next ensuing financial year | at least ten clear days prior to the meeting before which the estimate is to be laid. | at any time within forty-five days after receipt of the same, disallow such estimate, or any portion thereof" }

def kptAuditReportClockText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 68"
    pdfFile := kptPdf
    pdfPage := 53
    verbatim := "within fourteen days after the audit and examination of the accounts for any half-year shall have been completed, the auditors shall forward a report upon the accounts for such half-year to the Board" }

def kptRateDefaultAndRevocationText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 81, 82(1) proviso"
    pdfFile := kptPdf
    pdfPage := 58
    verbatim := "If within fifteen days after receipt of such order, the Board do not comply with the same, Government may, by notification in the *** official Gazette, increase the said tolls, dues, rates, charges, or any of them | Provided that in the case of (a), no powers shall be withdrawn unless notice of six months has been given to the Board" }

def kptLimitationOfSuitsText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 87"
    pdfFile := kptPdf
    pdfPage := 60
    verbatim := "87. Limitation of suits, etc. - No suit shall be commenced against any person for anything done or purporting to have been done; in pursuance of this Act, without giving to such person one month’s previous notice in writing of the intended suit and of the cause thereof, nor after six months from the accrual of the cause of such suit." }

def kptWharfRemovalChargeStarted (noticeHour checkHour : Nat) : Bool :=
  clearDaysElapsed 12 noticeHour checkHour

def kptOutTurnReceiptTimely (dischargeHour receiptHour : Nat) : Bool :=
  withinWindow 72 dischargeHour receiptHour

/-- Section 49: landed goods left for 5 clear days on a Board wharf or shed WITHOUT any default
on the part of the Board may be removed to a Board warehouse, or (with the consent of the Chief
Officer of Customs) to a public warehouse. -/
def kptWarehouseRemovalPermitted (withoutBoardDefault toPublicWarehouse chiefCustomsConsent : Bool)
    (landedDay removeDay : Nat) : Bool :=
  withoutBoardDefault && (!toPublicWarehouse || chiefCustomsConsent) &&
    clearDaysElapsed 5 landedDay removeDay

/-- Clock/notice gate for non-perishable public-auction sale under s. 50: requires expiration
of 2 complete calendar months from custody/detention (`2 ≤ completeMonthsSinceCustody`, avoiding
any 60-day approximation) AND at least 10 days' published notice in the official Gazette and
two local newspapers. Substantive preconditions also required by s. 50 (not encoded in this
clock/notice gate): unpaid Board tolls/dues/rates/charges/rents or an undischarged notified
lien for freight/primage/general average, plus letter notice to the consignee or agent where
their address is known (omission of letter notice does not invalidate a bona fide purchaser's
title). -/
def kptLienSaleNonPerishableClockGate (completeMonthsSinceCustody noticeDay saleDay : Nat) :
    Bool :=
  decide (2 ≤ completeMonthsSinceCustody) && afterWait 10 noticeDay saleDay

/-- Clock/opinion gate for early public-auction sale of perishable goods under s. 50 proviso:
requires that the officer appointed by the Board opines early/immediate sale is necessary or
advisable AND at least 24 hours have elapsed after landing. Under s. 50 proviso, such notice
(if any) as the urgency of the case admits must also be given to the consignee or agent, and
unpaid s. 50 charges/liens must exist. -/
def kptPerishableSalePermitted (officerOpinesEarlySaleAdvisable : Bool)
    (landingHour saleHour : Nat) : Bool :=
  officerOpinesEarlySaleAdvisable && afterWait 24 landingHour saleHour

/-- Section 50A(1)–(3): public-auction sale of unclaimed goods is permitted only if the goods
are NOT exempted by Federal Government Gazette notification (s. 50A(3)), AND either the owner
is unknown, notice under s. 50A(1)–(2) cannot be served on him, or he has failed to comply
with the served notice, AND 30 days have expired since the goods were placed in Board custody. -/
def kptUnclaimedGoodsSalePermitted
    (ownerUnknownOrUnserviceableOrNonCompliant federallyExempted : Bool)
    (custodyDay saleDay : Nat) : Bool :=
  (!federallyExempted) && ownerUnknownOrUnserviceableOrNonCompliant &&
    afterWait 30 custodyDay saleDay

/-- Section 51: surplus claimable within 1 year (12 months) from sale, or with cause shown. -/
def kptSaleSurplusClaimLawful (saleMonth claimMonth : Nat) (reasonShown : Bool) : Bool :=
  withinWindow 12 saleMonth claimMonth || (decide (saleMonth ≤ claimMonth) && reasonShown)

/-- Section 52: distrained vessel sale after 15 days unpaid following distress/arrest. -/
def kptVesselDistraintSalePermitted (distraintDay saleDay : Nat) : Bool :=
  afterWait 15 distraintDay saleDay

def kptBudgetEstimateCirculationTimely (circulateDay meetingDay : Nat) : Bool :=
  clearDaysElapsed 10 circulateDay meetingDay

def kptGovEstimateDisallowTimely (receiptDay disallowDay : Nat) : Bool :=
  withinWindow 45 receiptDay disallowDay

def kptAuditReportTimely (completionDay reportDay : Nat) : Bool :=
  withinWindow 14 completionDay reportDay

/-- Section 87 limitation of suits (measured in months): requires cause-of-suit accrual before
or at notice (`accrual ≤ notice`), at least 1 month's prior written notice (`notice + 1 ≤ suit`),
and commencement within 6 months of accrual (`accrual ≤ suit ≤ accrual + 6`). -/
def kptSuitLawful (accrualMonth noticeMonth suitMonth : Nat) : Bool :=
  decide (accrualMonth ≤ noticeMonth) &&
  withinWindow 6 accrualMonth suitMonth &&
  afterWait 1 noticeMonth suitMonth

theorem kpt_cargo_distraint_budget_and_suit_clocks :
    kptWharfRemovalChargeStarted 10 22 = false ∧
    kptWharfRemovalChargeStarted 10 23 = true ∧
    kptOutTurnReceiptTimely 0 72 = true ∧ kptOutTurnReceiptTimely 0 73 = false ∧
    kptWarehouseRemovalPermitted true false false 10 15 = false ∧
    kptWarehouseRemovalPermitted true false false 10 16 = true ∧
    kptWarehouseRemovalPermitted false false false 10 16 = false ∧
    kptWarehouseRemovalPermitted true true false 10 16 = false ∧
    kptWarehouseRemovalPermitted true true true 10 16 = true ∧
    kptLienSaleNonPerishableClockGate 2 50 60 = true ∧
    kptLienSaleNonPerishableClockGate 1 50 60 = false ∧
    kptLienSaleNonPerishableClockGate 2 51 60 = false ∧
    kptPerishableSalePermitted true 10 33 = false ∧
    kptPerishableSalePermitted true 10 34 = true ∧
    kptPerishableSalePermitted false 10 40 = false ∧
    kptUnclaimedGoodsSalePermitted true false 10 39 = false ∧
    kptUnclaimedGoodsSalePermitted true false 10 40 = true ∧
    kptUnclaimedGoodsSalePermitted false false 10 40 = false ∧
    kptUnclaimedGoodsSalePermitted true true 10 40 = false ∧
    kptSaleSurplusClaimLawful 1 13 false = true ∧
    kptSaleSurplusClaimLawful 1 14 false = false ∧
    kptSaleSurplusClaimLawful 1 14 true = true ∧
    kptVesselDistraintSalePermitted 10 24 = false ∧
    kptVesselDistraintSalePermitted 10 25 = true ∧
    kptBudgetEstimateCirculationTimely 1 11 = false ∧
    kptBudgetEstimateCirculationTimely 1 12 = true ∧
    kptGovEstimateDisallowTimely 10 55 = true ∧
    kptGovEstimateDisallowTimely 10 56 = false ∧
    kptAuditReportTimely 10 24 = true ∧ kptAuditReportTimely 10 25 = false ∧
    kptSuitLawful 0 2 6 = true ∧ kptSuitLawful 0 6 6 = false ∧
    kptSuitLawful 0 5 7 = false := by
  decide +kernel

/-- If notice under s. 87 is given only in or after month `accrual + 6`, no suit can satisfy
both the 1-month prior-notice rule and the 6-month limitation ceiling simultaneously. -/
theorem kpt_suit_impossible_if_notice_at_six_months {accrual notice suit : Nat}
    (hlate : accrual + 6 ≤ notice) : kptSuitLawful accrual notice suit = false := by
  dsimp only [kptSuitLawful, withinWindow, afterWait]
  by_cases h0 : accrual ≤ notice
  · by_cases h1 : accrual ≤ suit
    · by_cases h2 : suit ≤ accrual + 6
      · have hlt : suit < notice + 1 :=
          Nat.lt_of_le_of_lt (Nat.le_trans h2 hlate) (Nat.lt_succ_self notice)
        rw [decide_eq_true h0, decide_eq_true h1, decide_eq_true h2,
            decide_eq_false (Nat.not_le_of_gt hlt)]
        rfl
      · rw [decide_eq_true h0, decide_eq_true h1, decide_eq_false h2]
        rfl
    · rw [decide_eq_true h0, decide_eq_false h1]
      rfl
  · rw [decide_eq_false h0]
    rfl

def kptPrivateWharfPenaltyText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 40"
    pdfFile := kptPdf
    pdfPage := 33
    verbatim := "punished with fine, which may extend to one thousand rupees, and with a further fine which may extend to one hundred rupees for every day during which such matter or things has been permitted to remain so made, erected or fixed after notice to remove the same has been given to him" }

def kptPilotPenaltyText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 55"
    pdfFile := kptPdf
    pdfPage := 41
    verbatim := "by the imposition of pecuniary penalties not exceeding twenty thousand rupees for each offence" }

def kptByelawPenaltyText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 58"
    pdfFile := kptPdf
    pdfPage := 43
    verbatim := "Provided that no penalty for any one infringement of a bye-law exceed one hundred thousand rupees, nor in case of a continuing infringement, shall any penalty exceed fifty thousand rupees per diem for every day after notice of such infringement shall have been given by the Board to the person guilty of such infringement." }

def kptChapter8PenaltiesS72To74Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 72, 73, 74"
    pdfFile := kptPdf
    pdfPage := 55
    verbatim := "72. Penalty for infringement of section 33, 34, 36 or 41. - | fine which may extend to two hundred thousand rupees, and, if the infringement be continuing, with a further fine which may extend to twenty thousand rupees for every day such order or condition is infringed. | 73. Penalty for refusing or neglecting to appear before an auditor of accounts, etc. - | fine which may extend to one thousand rupees. | 74. Penalty for understanding quantity or weight of goods etc. - | liable to pay to the Board such sum not exceeding twice the proper tolls, dues, rates or charges" }

def kptChapter8PenaltiesS75S76Text : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 75, 76"
    pdfFile := kptPdf
    pdfPage := 56
    verbatim := "75. Penalty for evading rates etc. - | punished with fine which may extend to two hundred thousand rupees. | that the pecuniary amount of the same does not exceed two thousand rupees, the Magistrate may issue his warrant of distress" }

def kptMasterMisdeclAndPollutionText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Sections 89(b), 90(3)"
    pdfFile := kptPdf
    pdfPage := 60
    verbatim := "(b) any misdeclaration of particulars of a vessel and for disobeying the parameters specified for handling of vessels in Karachi Harbour and shall be liable to a penalty not exceeding five hundred thousand rupees to be imposed by the Chairman or Deputy Conservator; and" }

def kptPollutionPenaltyText : StatutoryText :=
  { act := "Karachi Port Trust Act, 1886 (Bombay Act VI of 1886)"
    citation := "Section 90(3)"
    pdfFile := kptPdf
    pdfPage := 61
    verbatim := "(3) Any person contravening the provisions of sub-section (2) shall be liable to penalty not exceeding ten million rupees for each contravention in addition to the charges for cleaning of the Port and removal of pollution therefrom." }

inductive KptOffence where
  | privateWharfS40
  | pilotByelawS55
  | generalByelawS58
  | wharfOrderInfringementS72
  | auditorRefusalS73
  | evadingRatesS75
  | vesselMisdeclarationS89b
  | marinePollutionS90_3
  deriving Repr, DecidableEq

def kptBaseFineCap : KptOffence → Nat
  | .privateWharfS40 => 1000
  | .pilotByelawS55 => 20000
  | .generalByelawS58 => 100000
  | .wharfOrderInfringementS72 => 200000
  | .auditorRefusalS73 => 1000
  | .evadingRatesS75 => 200000
  | .vesselMisdeclarationS89b => 500000
  | .marinePollutionS90_3 => 10000000

def kptContinuingDailyCap : KptOffence → Nat
  | .privateWharfS40 => 100
  | .generalByelawS58 => 50000
  | .wharfOrderInfringementS72 => 20000
  | _ => 0

def kptUnderstatementMaxSum (properCharges : Nat) : Nat := 2 * properCharges
def kptMagistrateSummaryDamageEligible (damageRupees : Nat) (underPilotFault : Bool) : Bool :=
  (!underPilotFault) && decide (damageRupees ≤ 2000)

theorem kpt_pollution_highest_base_penalty (o : KptOffence) :
    kptBaseFineCap o ≤ kptBaseFineCap .marinePollutionS90_3 := by
  cases o <;> decide +kernel

theorem kpt_continuing_and_summary_penalty_checks :
    continuingCap (kptBaseFineCap .privateWharfS40) (kptContinuingDailyCap .privateWharfS40) 5 = 1500 ∧
    continuingCap (kptBaseFineCap .generalByelawS58) (kptContinuingDailyCap .generalByelawS58) 3 = 250000 ∧
    continuingCap (kptBaseFineCap .wharfOrderInfringementS72)
      (kptContinuingDailyCap .wharfOrderInfringementS72) 5 = 300000 ∧
    kptUnderstatementMaxSum 5000 = 10000 ∧
    kptMagistrateSummaryDamageEligible 2000 false = true ∧
    kptMagistrateSummaryDamageEligible 2001 false = false ∧
    kptMagistrateSummaryDamageEligible 500 true = false := by
  decide +kernel

/-! ## 4. Ports Act, 1908 (Act XV of 1908) -/

def portsExtentText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 1(1)-(2)"
    pdfFile := portsPdf
    pdfPage := 4
    verbatim := "1. Title and extent.__(1) This Act rimy be called the * Ports Act, 1908. | (2) It shall extend, save as otherwise appears from its subject or context,- | (a) to the ports mentioned in the first schedule" }

def portsDuesDelayText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 33(5)"
    pdfFile := portsPdf
    pdfPage := 18
    verbatim := "An order increasing or imposing port-dues under this section shall not take effect till the expiration of sixty days from the day on which the order was published in the official Gazette." }

def portsDuesReductionsAndExemptionsText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 46, 47, 48, 49(3)"
    pdfFile := portsPdf
    pdfPage := 23
    verbatim := "46. Port-due on vessels in ballast. A vessel entering any port subject to this Act * * * in ballast and not carrying passengers shall be charged with a port-due at a rate to be determined by the Government and not exceeding three-fourths of the rate with which she would otherwise be chargeable. | 47. Port-due on vessels not discharging or taking in cargo. When a vessel enters a port subject to this Act, but does not discharge or take in any cargo or passengers therein (with the exception of such unshipment and reshipment as may be necessary for purposes of repair), she shall be charged with a port-due at all rate to be determined by the Government and not exceeding half the rate with which she would otherwise be chargeable. | 48. Port-due not to be chargeable in certain cases.- No port-due shall be chargeable in respect of- | (a) any pleasure-yacht, or | (b) any vessel which, having left any port, is compelled to re-enter it by stress of weather or in consequence of having sustained any damage, | (3) An order imposing or increasing hospital port-dues shall not take effect till the expiration of sixty days from the day on which the order was published in the official Gazette." }

def portsFirstSchedulePartIIIText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "First Schedule Part III (Karachi and Mohammad bin-Qasim)"
    pdfFile := portsPdf
    pdfPage := 30
    verbatim := "Sea-going vessels ten tons and upwards (except fishing boats). | Tug-boats, ferryboats and riverboats, whether propelled by steam or other mechanical means. | Not exceeding three rupees per ton. | Ditto | Once in three months. | Once between the 1st January and the 30th June, and once between the 1st July and the 31st December, in each year. | Ocean-going vessels other than coastal vessels, country craft and fishing boats. | Coastal vessels, country craft and fishing boats in excess of 200 tons. | Coastal vessels, country craft and fishing boats exceeding 10 tons but not exceeding 200 tons. | Tug steamers or river steamers not owned by the Port. | Not exceeding eighteen rupees and fifty paisa per ton. | Not exceeding nine rupees and twenty five paisa per ton. | Not exceeding three rupees per ton. | One each entry. | Once in the same month. | Once between the 1st January and the 30th June and once between the 1st July and the 31st December, in each year." }

inductive PortsDueCategory where
  | fullOrdinary
  | ballastNoPassengersS46
  | noCargoOrPassengersS47
  | pleasureYachtOrStressS48
  deriving Repr, DecidableEq

/-- Exact rational port-due ceiling check under ss. 46–48:
full (`charged ≤ base`), ballast (`4 * charged ≤ 3 * base`), no cargo/passengers
(`2 * charged ≤ base`), pleasure yacht or stress of weather (`charged = 0`). -/
def portsDueRateLawful (cat : PortsDueCategory) (ordinaryRate chargedRate : Nat) : Bool :=
  match cat with
  | .fullOrdinary => decide (chargedRate ≤ ordinaryRate)
  | .ballastNoPassengersS46 => decide (4 * chargedRate ≤ 3 * ordinaryRate)
  | .noCargoOrPassengersS47 => decide (2 * chargedRate ≤ ordinaryRate)
  | .pleasureYachtOrStressS48 => decide (chargedRate = 0)

def portsDueIncreaseEffective (publishDay checkDay : Nat) : Bool :=
  afterWait 60 publishDay checkDay

/-- First Schedule Part III vessel classes for Karachi and Mohammad bin-Qasim:
note that `karachiSeaGoing10Up` covers `10 ≤ tons` (except fishing boats), `karachiTugFerryOrRiverboat`
covers mechanically propelled tug-boats, ferryboats, and riverboats at Karachi (`Ditto` = Rs. 3/ton),
and `mbqCoastal10To200` covers coastal vessels, country craft, and fishing boats strictly exceeding
10 tons and not exceeding 200 tons (`10 < tons ≤ 200`). -/
inductive PortsScheduleClass where
  | karachiSeaGoing10Up
  | karachiTugFerryOrRiverboat
  | mbqOceanGoing
  | mbqCoastalOver200
  | mbqCoastal10To200
  | mbqNonPortTugOrRiver
  deriving Repr, DecidableEq

/-- Column-3 maximum port-due rate ceilings in paisa per ton (`1 rupee = 100 paisa`).
Note: this table captures only column 3 (rate ceilings); see `portsScheduleLevyFrequency`
for column 4 (how often the due is chargeable in respect of the same vessel). -/
def portsScheduleMaxPaisaPerTon : PortsScheduleClass → Nat
  | .karachiSeaGoing10Up => 300
  | .karachiTugFerryOrRiverboat => 300
  | .mbqOceanGoing => 1850
  | .mbqCoastalOver200 => 925
  | .mbqCoastal10To200 => 300
  | .mbqNonPortTugOrRiver => 300

/-- Column-4 maximum levy frequency under First Schedule Part III (`oncePerHalfYear` = once
between 1 Jan–30 Jun and once between 1 Jul–31 Dec in each year). -/
inductive PortsLevyFrequency where
  | onceInThreeMonths
  | oncePerHalfYear
  | onEachEntry
  | onceInSameMonth
  deriving Repr, DecidableEq

def portsScheduleLevyFrequency : PortsScheduleClass → PortsLevyFrequency
  | .karachiSeaGoing10Up => .onceInThreeMonths
  | .karachiTugFerryOrRiverboat => .oncePerHalfYear
  | .mbqOceanGoing => .onEachEntry
  | .mbqCoastalOver200 => .onEachEntry
  | .mbqCoastal10To200 => .onceInSameMonth
  | .mbqNonPortTugOrRiver => .oncePerHalfYear

theorem ports_due_exempt_implies_no_cargo_and_ballast {base charged : Nat}
    (h : portsDueRateLawful .pleasureYachtOrStressS48 base charged = true) :
    portsDueRateLawful .noCargoOrPassengersS47 base charged = true ∧
    portsDueRateLawful .ballastNoPassengersS46 base charged = true := by
  have hz : charged = 0 := of_decide_eq_true h
  subst hz
  exact ⟨decide_eq_true (Nat.zero_le base), decide_eq_true (Nat.zero_le (3 * base))⟩

theorem ports_due_no_cargo_implies_ballast_and_full {base charged : Nat}
    (h : portsDueRateLawful .noCargoOrPassengersS47 base charged = true) :
    portsDueRateLawful .ballastNoPassengersS46 base charged = true ∧
    portsDueRateLawful .fullOrdinary base charged = true := by
  have h2 : 2 * charged ≤ base := of_decide_eq_true h
  have h4 : 4 * charged ≤ 2 * base := by
    have hmul : 2 * (2 * charged) ≤ 2 * base := Nat.mul_le_mul_left 2 h2
    rw [← z_mul_assoc 2 2 charged] at hmul
    exact hmul
  have h23 : 2 * base ≤ 3 * base := Nat.mul_le_mul_right base (Nat.le_succ 2)
  have h12 : charged ≤ 2 * charged := by
    have hmul : 1 * charged ≤ 2 * charged := Nat.mul_le_mul_right charged (Nat.le_succ 1)
    rw [Nat.one_mul] at hmul
    exact hmul
  exact ⟨decide_eq_true (Nat.le_trans h4 h23), decide_eq_true (Nat.le_trans h12 h2)⟩

def portsObstructionRemovalSaleText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 10(2), 11"
    pdfFile := portsPdf
    pdfPage := 11
    verbatim := "he shall also be punishable with fine which may extend to one hundred rupees. | neglects to pay the reasonable expenses incurred in the removal thereof, within one week after demand, or within fourteen days after such removal has been notified in the lofficial Gazette or in such other manner as the Government by general or special order directs, the conservator may cause such timber, raft or other thing, or the materials of any public nuisance so removed, or so much thereof as may be necessary, to be sold by public auction;" }

def portsWreckAndBoardingText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 13(2), 14(2)-(3), 15(2)"
    pdfFile := portsPdf
    pdfPage := 12
    verbatim := "13. Fouling of Government moorings.- | punishable with fine which may extend to one hundred rupees | fails to pay the reasonable expenses incurred by the conservator under that sub-section and a further sum of twenty per cent. of the amount of such expenses, the conservator may sell the property by public auction, if the property is of a perishable nature, forthwith, and, if it is not of a perishable nature, at any time not less than six months after the recovery thereof. | Provided that the person makes his claim within three years from the date of the sale. | refuses to allow any such person as is mentioned in sub-section (1) to board or enter such vessel, building or place in the performance of any duty imposed upon him by this Act, he shall for every such offence be punishable with fine which may extend to two hundred rupees." }

def portsPilotageAndFirePumpRulesText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 31(1) and proviso"
    pdfFile := portsPdf
    pdfPage := 16
    verbatim := "31. Moving of vessels without pilot or permission of harbor master.- (1) No vessel of the measurement of two hundred tons or upwards shall enter, leave or be moved in any port to which this section has been specially extended without having a pilot, harbourmaster or assistant of the port-officer or harbor master on board; | and no vessel of any measurement less than two hundred tons and exceeding one hundred tons shall enter leave or be moved in any such port without having a pilot, harbourmaster or assistant of the port-officer or harbor master on board, unless authority in writing so to do has been obtained from the conservator or some officer empowered by him to give such authority: | Provided that the Government may, by notification in the official Gazette, direct that in any port specified in such notification the provisions of this sub-section shall not apply to sailing vessels of any measurement not exceeding a measurement so specified." }

def portsPilotAndFirePumpText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 31(3), 32(1)-(2)"
    pdfFile := portsPdf
    pdfPage := 17
    verbatim := "the master of the vessel shall for every such offence be punishable with fine which may extend to two hundred rupees | 32. Provision of certain vessels with fire extinguishing apparatus.- (1) Every vessel exceeding the measurement of two hundred tons and lying in any port to which this section has been specially extended shall be provided with a proper force-pump and hose and appurtenances, for the purpose of extinguishing any fire which may occur on board. | (2) The master of such a vessel who, having been required by the conservator to comply with the provisions of sub-section (1), neglects or refuses, without lawful excuse, so to do for the space of seven days after such requisition, shall be punishable with fine which may extend to five hundred rupees." }

def portsArrivalReportText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 39(1)-(3), 41(1)(b)"
    pdfFile := portsPdf
    pdfPage := 21
    verbatim := "39. Master to report arrival.- (1) Within twenty-four hours after the arrival within the limits of any port subject to this Act, of any vessel liable to the payment of port-dues under this Act, the master of the vessel shall report her arrival to the conservator of the port. | (2) A master failing without lawful excuse to make such report within the time aforesaid shall for every such offence be punishable with fine which may extend to one hundred rupees. | (3) Nothing in this section applies to tug-steamers, ferry steamers or river steamers plying to and from any of the ports subject to this Act | he shall be punishable with fine which may extend to one hundred rupees" }

def portsDistraintAndEvasionText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 42, 45(1)"
    pdfFile := portsPdf
    pdfPage := 22
    verbatim := "remains unpaid for the space of five days next after any such distress or arrest, may cause the vessel or other thing distrained or arrested to be sold | 45. Penalty for evading payment of port-charges.- (1) If the master of a vessel evades the payment of any such sum as is mentioned in section 43, he shall be punishable with fine which may extend to five times the amount of the sum." }

def portsDeserterDetentionText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 63"
    pdfFile := portsPdf
    pdfPage := 27
    verbatim := "if the vessel has sailed, for a reasonable time not exceeding one month: | Provided that a deposit be first made of such sure as the Magistrate deems necessary for the subsistence of the deserter during the detention and that the detention of the deserter shall not be continued beyond twelve weeks." }

def portsObstructionSaleAfterDemand (demandDay saleDay : Nat) : Bool :=
  afterWait 7 demandDay saleDay

def portsObstructionSaleAfterNotice (notifyDay saleDay : Nat) : Bool :=
  afterWait 14 notifyDay saleDay

def portsWreckSalePermitted (perishable : Bool) (recoveryMonth saleMonth : Nat) : Bool :=
  if perishable then decide (recoveryMonth ≤ saleMonth)
  else afterWait 6 recoveryMonth saleMonth

def portsWreckSurplusClaimTimely (saleYear claimYear : Nat) : Bool :=
  withinWindow 3 saleYear claimYear

/-- Exact 20% surcharge on wreck recovery expenses under s. 14(2): `5 * surcharge = expenses`. -/
def portsWreckRecoveryTotal (expenses surcharge : Nat) : Prop :=
  5 * surcharge = expenses

/-- Under s. 14(2), adding the 20% statutory surcharge yields exactly `6/5` of expenses. -/
theorem ports_wreck_total_is_six_fifths {expenses surcharge : Nat}
    (h : portsWreckRecoveryTotal expenses surcharge) :
    5 * (expenses + surcharge) = 6 * expenses := by
  dsimp only [portsWreckRecoveryTotal] at h
  rw [Nat.mul_add, h]
  have h1 : 1 * expenses = expenses := Nat.one_mul expenses
  have hsum : (5 + 1) * expenses = 5 * expenses + 1 * expenses := z_add_mul 5 1 expenses
  rw [h1] at hsum
  exact hsum.symm

/-- Pilotage/harbourmaster requirement under s. 31(1): applies ONLY in ports to which s. 31 has
been specially extended, and subject to any official Gazette exemption for sailing vessels up
to a notified measurement. Under s. 31(1), a pilot, harbourmaster, or assistant of the port-
officer or harbourmaster on board all satisfy the statutory requirement. -/
inductive PortsPilotageRequirement where
  | mandatoryPilotOrHarbourMaster
  | pilotOrHarbourMasterOrWrittenAuthority
  | noneUnderS31
  deriving Repr, DecidableEq

def portsPilotageRequired (sectionExtendedToPort gazetteExemptSailingVessel : Bool)
    (tons : Nat) : PortsPilotageRequirement :=
  if !sectionExtendedToPort || gazetteExemptSailingVessel then .noneUnderS31
  else if 200 ≤ tons then .mandatoryPilotOrHarbourMaster
  else if 100 < tons then .pilotOrHarbourMasterOrWrittenAuthority
  else .noneUnderS31

/-- Section 32(1): every vessel exceeding 200 tons lying in a port to which s. 32 has been
specially extended must carry a proper fire force-pump, hose, and appurtenances. -/
def portsFirePumpRequired (sectionExtendedToPort : Bool) (tons : Nat) : Bool :=
  sectionExtendedToPort && decide (200 < tons)

/-- Section 39(1)–(3): arrival report within 24 hours is required ONLY for vessels liable to
pay port-dues under the Act (`owesPortDues = true`, thus excluding e.g. s. 48 pleasure-yachts
and stress-of-weather/damage re-entries), and s. 39(3) exempts tug-steamers, ferry steamers,
and river steamers plying to and from any port subject to the Act. -/
def portsArrivalReportTimely (owesPortDues isExemptSteamerPlyingSubjectPorts : Bool)
    (arrivalHour reportHour : Nat) : Bool :=
  (!owesPortDues) || isExemptSteamerPlyingSubjectPorts || withinWindow 24 arrivalHour reportHour

def portsDistraintSalePermitted (distraintDay saleDay : Nat) : Bool :=
  afterWait 5 distraintDay saleDay

def portsEvasionMaxFine (evadedSum : Nat) : Nat := 5 * evadedSum
def portsFirePumpRequisitionGraceDays : Nat := 7
def portsDeserterMaxDetentionWeeks : Nat := 12

/-- Highlights the exact `tons = 200` boundary distinction between s. 31(1) (`≥ 200` requires
mandatory pilot/harbourmaster/assistant where extended and not Gazette-exempt) and s. 32(1)
(`> 200` requires fire force-pump where extended), plus Ports Act vs KPT vessel distraint
periods (`5` days vs `15` days), s. 39 port-due liability and steamer exemptions, and First
Schedule Part III rates and frequencies. -/
theorem ports_tonnage_clocks_and_schedule_boundaries :
    portsPilotageRequired true false 100 = .noneUnderS31 ∧
    portsPilotageRequired true false 101 = .pilotOrHarbourMasterOrWrittenAuthority ∧
    portsPilotageRequired true false 199 = .pilotOrHarbourMasterOrWrittenAuthority ∧
    portsPilotageRequired true false 200 = .mandatoryPilotOrHarbourMaster ∧
    portsPilotageRequired false false 500 = .noneUnderS31 ∧
    portsPilotageRequired true true 500 = .noneUnderS31 ∧
    portsFirePumpRequired true 200 = false ∧ portsFirePumpRequired true 201 = true ∧
    portsFirePumpRequired false 500 = false ∧
    portsDueIncreaseEffective 1 60 = false ∧ portsDueIncreaseEffective 1 61 = true ∧
    portsObstructionSaleAfterDemand 10 16 = false ∧
    portsObstructionSaleAfterDemand 10 17 = true ∧
    portsObstructionSaleAfterNotice 10 23 = false ∧
    portsObstructionSaleAfterNotice 10 24 = true ∧
    portsWreckSalePermitted false 1 6 = false ∧ portsWreckSalePermitted false 1 7 = true ∧
    portsWreckSalePermitted true 1 1 = true ∧
    portsWreckSurplusClaimTimely 2020 2023 = true ∧
    portsWreckSurplusClaimTimely 2020 2024 = false ∧
    portsArrivalReportTimely true false 10 34 = true ∧
    portsArrivalReportTimely true false 10 35 = false ∧
    portsArrivalReportTimely false false 10 100 = true ∧
    portsArrivalReportTimely true true 10 100 = true ∧
    portsDistraintSalePermitted 10 14 = false ∧ portsDistraintSalePermitted 10 15 = true ∧
    kptVesselDistraintSalePermitted 10 15 = false ∧
    portsEvasionMaxFine 1000 = 5000 ∧
    portsScheduleMaxPaisaPerTon .karachiTugFerryOrRiverboat = 300 ∧
    portsScheduleLevyFrequency .karachiTugFerryOrRiverboat = .oncePerHalfYear ∧
    portsScheduleMaxPaisaPerTon .mbqOceanGoing = 2 * portsScheduleMaxPaisaPerTon .mbqCoastalOver200 ∧
    portsFirePumpRequisitionGraceDays = 7 ∧ portsDeserterMaxDetentionWeeks = 12 := by
  decide +kernel

def portsHealthAndConservatorText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 6(3)"
    pdfFile := portsPdf
    pdfPage := 9
    verbatim := "(3) If any person disobeys any rule made under clause (p) of sub-section (1), he shall be punishable for every such offence with fine which may extend to fifty thousand rupees." }

def portsConservatorDisobedienceText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 8(2)"
    pdfFile := portsPdf
    pdfPage := 10
    verbatim := "be punishable with fine which may extend to one hundred rupees, and in the case of a continuing offence with a further fine which may extend to one hundred rupees for every day during which, after such notice as aforesaid, he is proved to have wilfully and without lawful excuse continued to disobey the direction." }

def portsSafetyOffencesS19To21Text : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 19(2), 20, 21(2)-(3)"
    pdfFile := portsPdf
    pdfPage := 14
    verbatim := "19. Injuring buoys, beacons and moorings.- | liable, in addition to the payment of the amount of damage done, to fine which may extend to two thousand rupees, or to imprisonment for a term which may extend to two years. | 20. Wilfully loosening vessel from moorings. | punishable with fine which may extend to two hundred rupees, or with imprisonment for a term which may extend to six months. | 21. Improperly discharging ballast.- | punishable with fine which may extend to fifty thousand rupees, and shall pay any reasonable expenses which may be incurred in removing the same. | be punishable with a further fine which may extend to two thousand rupees for each day after the receipt of such notice and also be liable to simple imprisonment for a term which may extend to six months." }

def portsSafetyOffencesS22To27Text : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 22, 23, 24, 25(2), 26(2), 27"
    pdfFile := portsPdf
    pdfPage := 15
    verbatim := "22. Graving vessels within prohibited limits. | punishable with fine which may extend to five hundred rupees each. | 23. Boiling pitch on board vessel within prohibited limits. | punishable with fine which may extend to two hundred rupees each. | 24. Drawing spirits by unprotected artificial light. | punishable with fine which may extend to two hundred rupees each. | 25. Warping.- | punish able for every such offence with fine which may extend to two hundred rupees. | 26. Leaving out warp or hawser after sunset.- | punishable for every such offence with fine which may extend to two hundred rupees. | 27. Discharge of fire-arms in port. | punishable with fine which may extend to fifty rupees." }

def portsSafetyOffencesS28To30Text : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 28, 29(2), 30(2)"
    pdfFile := portsPdf
    pdfPage := 16
    verbatim := "28. Penalty on master omitting to take order to extinguish fire. | punishable with imprisonment which may extend to six months, or with fine which may extend to one thousand rupees, or with both. | 29. Unauthorized person not to search for lost stories.- | punishable with fine which may extend to one hundred rupees. | 30. Removing stones or injuring shores of port prohibited.- | punishable with fine which may extend to one hundred rupees" }

def portsSignalsPenaltiesText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 51(2), 53"
    pdfFile := portsPdf
    pdfPage := 24
    verbatim := "(2) If the master of a vessel arriving as aforesaid offends against sub-section (1), he shall be punishable for every such offence with fine which may extend to one thousand rupees. | 53. Penalty on pilot disobeying provisions of this Chapter. Any pilot in charge of a vessel who disobeys, or abets disobedience to, any of the provisions of this Chapter, shall be punishable with fine which may extend to five hundred rupees for each instance of such disobedience or abetment" }

def portsGeneralPenaltyAndSummaryRecoveryText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Sections 54, 55, 56(1), 57(2)"
    pdfFile := portsPdf
    pdfPage := 25
    verbatim := "54. Penalty for disobedience to rules and orders of the Government. If any person disobeys any rule or order which a Government has made in pursuance of this Act and for the punishment of disobedience to which express provision has not been made elsewhere in this Act, he shall be punishable for every such offence with fine which may extend to fifty thousand rupees. | 55. Offences how triable, and penalties how recovered. All offences against this Act shall be triable by a Magistrate | 56. Cost of conviction__ (1) In case of any conviction under this Act, the convicting Magistrate may order the offender to pay the costs of the conviction in addition to any fine or expenses to which he may be liable. | (2) Whenever any person is liable to pay any sum, not exceeding one thousand rupees, as expenses or damages under this Act, any Magistrate, upon application made to him by the authority to whom the sum is payable, may, in addition to or instead of any other means for enforcing payment, recover the sum as if it were a fine." }

def portsColoursPenaltyText : StatutoryText :=
  { act := "Ports Act, 1908 (Act XV of 1908)"
    citation := "Section 62(1)"
    pdfFile := portsPdf
    pdfPage := 26
    verbatim := "the master of the vessel shall, for every such offence, be punishable with fine which may extend to fifty rupees." }

inductive PortsOffence where
  | healthRuleDisobedienceS6_3
  | conservatorDirectionS8_2
  | portObstructionS10_2
  | foulingMooringsS13_2
  | refuseBoardingS15_2
  | injuringBuoysS19_2
  | looseningVesselS20
  | dischargingBallastOrOilS21_2
  | continuingBallastOrOilS21_3
  | gravingProhibitedS22
  | boilingPitchS23
  | unprotectedLightSpiritsS24
  | warpingRefusalS25_2
  | warpAfterSunsetS26_2
  | firearmsInPortS27
  | fireExtinguishOmissionS28
  | unauthorizedSweepingS29_2
  | removingStonesS30_2
  | movingWithoutPilotS31_3
  | noFirePumpAfter7DaysS32_2
  | failReportArrivalS39_2
  | failProduceRegisterS41_1b
  | failHoistNumberS51_2
  | pilotSignalDisobedienceS53
  | generalRuleDisobedienceS54
  | unlawfulColoursS62_1
  deriving Repr, DecidableEq

/-- Single-instance fixed-ceiling penalty table for `PortsOffence`.
Note: for `.conservatorDirectionS8_2`, s. 8(2) additionally imposes a continuing fine of up to
Rs. 100 per day after notice for continued wilful disobedience without lawful excuse; for
`.continuingBallastOrOilS21_3`, the rupee entry (`2000`) is the per-day continuing ceiling
after notice. Variable penalties such as s. 8(2) multi-day continuing totals, s. 21(3)
multi-day totals, and s. 45(1)'s `5×` evaded port-charges fine (`portsEvasionMaxFine`) are
outside this fixed-ceiling table. -/
def portsPenalty : PortsOffence → PenaltyCeiling
  | .healthRuleDisobedienceS6_3 => ⟨.none, .rupees 50000⟩
  | .conservatorDirectionS8_2 => ⟨.none, .rupees 100⟩ -- plus up to Rs. 100/day continuing after notice
  | .portObstructionS10_2 => ⟨.none, .rupees 100⟩
  | .foulingMooringsS13_2 => ⟨.none, .rupees 100⟩
  | .refuseBoardingS15_2 => ⟨.none, .rupees 200⟩
  | .injuringBuoysS19_2 => ⟨.term 24, .rupees 2000⟩
  | .looseningVesselS20 => ⟨.term 6, .rupees 200⟩
  | .dischargingBallastOrOilS21_2 => ⟨.none, .rupees 50000⟩
  | .continuingBallastOrOilS21_3 => ⟨.simple 6, .rupees 2000⟩ -- per day after notice
  | .gravingProhibitedS22 => ⟨.none, .rupees 500⟩
  | .boilingPitchS23 => ⟨.none, .rupees 200⟩
  | .unprotectedLightSpiritsS24 => ⟨.none, .rupees 200⟩
  | .warpingRefusalS25_2 => ⟨.none, .rupees 200⟩
  | .warpAfterSunsetS26_2 => ⟨.none, .rupees 200⟩
  | .firearmsInPortS27 => ⟨.none, .rupees 50⟩
  | .fireExtinguishOmissionS28 => ⟨.term 6, .rupees 1000⟩
  | .unauthorizedSweepingS29_2 => ⟨.none, .rupees 100⟩
  | .removingStonesS30_2 => ⟨.none, .rupees 100⟩
  | .movingWithoutPilotS31_3 => ⟨.none, .rupees 200⟩
  | .noFirePumpAfter7DaysS32_2 => ⟨.none, .rupees 500⟩
  | .failReportArrivalS39_2 => ⟨.none, .rupees 100⟩
  | .failProduceRegisterS41_1b => ⟨.none, .rupees 100⟩
  | .failHoistNumberS51_2 => ⟨.none, .rupees 1000⟩
  | .pilotSignalDisobedienceS53 => ⟨.none, .rupees 500⟩
  | .generalRuleDisobedienceS54 => ⟨.none, .rupees 50000⟩
  | .unlawfulColoursS62_1 => ⟨.none, .rupees 50⟩

/-- Bounds all entries in the single-instance fixed-ceiling `portsPenalty` table (`≤ 24` months
prison, `≤ Rs. 50,000` single-instance fine). Expressly excludes variable/continuing totals
such as s. 8(2)'s Rs. 100/day continuing refusal fine, s. 21(3)'s multi-day continuing fines,
and s. 45(1)'s `5×` evaded port-charges fine. -/
theorem ports_fixed_table_penalties_bounded (o : PortsOffence) :
    (portsPenalty o).prisonAtMost 24 = true ∧ (portsPenalty o).fineAtMost 50000 = true := by
  cases o <;> decide +kernel

theorem ports_ballast_continuing_ceiling_check :
    continuingCap 100 100 5 = 600 ∧
    continuingCap 50000 2000 5 = 60000 ∧
    (portsPenalty .continuingBallastOrOilS21_3).prison = .simple 6 ∧
    (portsPenalty .generalRuleDisobedienceS54).fineMax = some 50000 := by
  decide +kernel

/-! ## 5. Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)

Primary-source findings: s. 32 sets NO 24-hour reporting clock (casualties must be reported
`"forthwith"` to the nearest police station). Master and engineer certificate tiers (ss. 25–27,
22A) depend purely on nominal horse-power, while tonnage tiers appear in Schedules I and IA
(survey and registration fees, where Schedule IA is exactly double Schedule I). -/

def impvExtentText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 1(1)-(2)"
    pdfFile := impvPdf
    pdfPage := 6
    verbatim := "1. Short title and extent.___ (1) This Act may be called the Inland Mechanically Propelled Vessels Act. | (2) It extends to the whole of Pakistan." }

def impvSurveyDeclarationClockText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 7(i), 8(1)-(2)"
    pdfFile := impvPdf
    pdfPage := 8
    verbatim := "(i) the time (if less than one year) for which the hull, boilers, engines and other machinery and equipments of the mechanically propelled vessel will be sufficient ; | 8. Sending of declaration by owner or master to provincial Government.___(1) The owner or master of a mechanically propelled vessel to whom a declaration is given under section 7 shall, within fourteen days after the date of the receipt thereof, send the declaration to such officer as the Provincial Government may, by notification in the official Gazette, appoint in this behalf. | (2) If any owner or master fails to send a declaration as required by sub-section (1), he shall forfeit a sum not exceeding five rupees for every day during which the sending of the declaration is delayed." }

def impvSurveyCertificateTermText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 11(a)-(c)"
    pdfFile := impvPdf
    pdfPage := 10
    verbatim := "11. Term of certificates of survey. A certificate of survey shall not be in force in any Province- | (a) after the expiration of one year from the date thereof; or | (b) after the expiration of the period (if less than one year) for which the hull, boilers, engines or other machinery, or any of the equipments of the mechanically propelled vessel to which the certificate relates have been stated in the certificate to be sufficient; or | (c) after notice has been given by the Provincial Government of the Province in which it was granted to the owner or master of such mechanically propelled vessel, that such Provincial Government has cancelled or suspended it." }

def impvSecondSurveyText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 17(1)"
    pdfFile := impvPdf
    pdfPage := 11
    verbatim := "payment by him of such fee, not exceeding twice the amount of the fee payable for the previous survey, as the Provincial Government may require, direct two other surveyors to survey the mechanically propelled vessel." }

def impvRegistryDeliveryClockText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 19F(2)"
    pdfFile := impvPdf
    pdfPage := 12
    verbatim := "then within 10 days of her arrival at the place of registry, deliver the certificate to the registrar, or if the vessel is not likely to return to the place of registry, within 10 days of the happening of the event, to the nearest magistrate" }

def impvRegistryFineAndReturnDatesText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 19F(3), 19G(3)"
    pdfFile := impvPdf
    pdfPage := 13
    verbatim := "(3) If the owner or master fails, without reasonable cause to comply with the provisions of this section, he shall for each offence be liable to a fine not exceeding one hundred rupees. | (3) If the owner or master fails to deliver the certificate of registry to the registrar as required by this section he shall, for each offence, be liable to a fine not exceeding one hundred rupees." }

def impvHalfYearlyReturnsText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 19O"
    pdfFile := impvPdf
    pdfPage := 14
    verbatim := "19O. The registrar shall, not later than the 15th of January and the 15th of July in every year, transmit to the Provincial Government particulars" }

def impvSurveyDeclarationTimely (receiptDay sendDay : Nat) : Bool :=
  withinWindow 14 receiptDay sendDay

def impvSurveyDelayMaxForfeiture (delayDays : Nat) : Nat := 5 * delayDays

/-- Certificate of survey validity in months under s. 11 (subject to s. 3(2) voyage-renewal
interval): effective for at most `min statedMonths 12` months, provided not suspended/cancelled. -/
def impvSurveyCertMaxMonths (statedMonths : Nat) : Nat := min statedMonths 12

def impvSurveyCertInForce (statedMonths issueMonth checkMonth : Nat)
    (cancelledOrSuspended : Bool) : Bool :=
  (!cancelledOrSuspended) && withinWindow (impvSurveyCertMaxMonths statedMonths) issueMonth checkMonth

def impvSecondSurveyFeeLawful (previousFee secondFee : Nat) : Bool :=
  decide (secondFee ≤ 2 * previousFee)

def impvRegistrySurrenderTimely (triggerDay deliverDay : Nat) : Bool :=
  withinWindow 10 triggerDay deliverDay

theorem impv_survey_cert_never_exceeds_one_year (statedMonths : Nat) :
    impvSurveyCertMaxMonths statedMonths ≤ 12 :=
  z_min_le_right statedMonths 12

theorem impv_survey_cert_never_exceeds_stated_period (statedMonths : Nat) :
    impvSurveyCertMaxMonths statedMonths ≤ statedMonths :=
  z_min_le_left statedMonths 12

theorem impv_survey_and_registry_clocks :
    impvSurveyDeclarationTimely 10 24 = true ∧ impvSurveyDeclarationTimely 10 25 = false ∧
    impvSurveyDelayMaxForfeiture 6 = 30 ∧
    impvSurveyCertInForce 12 0 12 false = true ∧
    impvSurveyCertInForce 12 0 13 false = false ∧
    impvSurveyCertInForce 6 0 6 false = true ∧
    impvSurveyCertInForce 6 0 7 false = false ∧
    impvSurveyCertInForce 12 0 3 true = false ∧
    impvSecondSurveyFeeLawful 40 80 = true ∧ impvSecondSurveyFeeLawful 40 81 = false ∧
    impvRegistrySurrenderTimely 5 15 = true ∧ impvRegistrySurrenderTimely 5 16 = false := by
  decide +kernel

def impvSection22ALicenceText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 22A(1)-(2)"
    pdfFile := impvPdf
    pdfPage := 16
    verbatim := "(a) to a person who is in possession of a second-class master's certificate granted under section 21 or section 22, and has, by virtue of such certificate, acted as master of an mechanically propelled vessel having engines of forty or more nominal horsepower for a period of not less than five years, or | (b) to a person who is in possession of a first-class engine-driver's certificate granted under section 21 or section 22, * * * and has, by virtue of such certificate, served as an engine-driver of an mechanically propelled vessel having engines of not less than seventy nominal horse power for five years, for not less than two and a half years of which period he has been the engine-driver of such vessel within the meaning of section 26, | a license authorising such person to act as master or engineer, as the case may be, of any mechanically propelled vessel having engines of one hundred and seventy nominal horse-power or of such less nominal horse-power as such Government may deem fit. | (2) Any such licence shall remain in force only for such time as the person holding the same is in possession of an entitled to a master's or an engine-driver's certificate, as the case may be, of the nature referred to in sub-section (1):" }

def impvHpTiersS25S26Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 25, 26, 27"
    pdfFile := impvPdf
    pdfPage := 17
    verbatim := "A mechanically propelled vessel having engines of one hundred or more nominal horse-power shall not proceed on any voyage unless she has- | (a) as her master a person possessing a first-class master's certificate granted under this Act, * * * or granted under, or continued in force by, the Merchant Shipping Act, 1894, or a master's licence granted under section 22A and applicable to such vessel and voyage | (b) as her engineer a person possessing an engineer's certificate granted under this Act, * * * or granted under or continued in force by the Merchant Shipping Act, 1923, or an engine-driver's licence granted under section 22A and applicable to such vessel and voyage. | A mechanically propelled vessel having engines of forty or more nominal horse-power, but of less than one hundred nominal horse -power, shall not proceed on any voyage unless she has | (a) as her master a person possessing a second-class master's certificate granted under this Act, or any certificate referred to in clause (a) of section 25 | (b) as her engineer a person possessing a first-class engine driver's certificate granted under this Act, * * * or any certificate referred to in clause (b) of section 25: | Provided that a mechanically propelled vessel shall be deemed to have complied with this section if she has as her master and engineer a person possessing both a certificate referred to in clause (a), and a certificate referred to in clause (b) of this section. | A mechanically propelled vessel having engines of less than forty nominal horse-power shall not proceed on any voyage unless she has-" }

def impvHpTierS27Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 27(a)-(b) and proviso"
    pdfFile := impvPdf
    pdfPage := 18
    verbatim := "(a) as her master a person possessing a serang's certificate granted under this Act, or any certificate referred to in clause (a) of section 26, and | (b) as her engineer a person possessing a second-class engine-driver's certificate granted under this Act, or any certificate referred to in clause (b) of section 26: | Provided that a mechanically propelled vessel shall be deemed to have complied with this section if she has as her master and engineer a person possessing both a certificate referred to in clause (a), and a certificate referred to in clause (b) of this section." }

def impvSection28OrderText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 28"
    pdfFile := impvPdf
    pdfPage := 18
    verbatim := "28. Power for Provincial Government to require master or engineer to hold certificate granted under Act in addition to other certificate. Notwithstanding anything in this Chapter, the Provincial Government may, by general or special order, direct that a person possessing- | (a) a master's certificate * * * granted under, or continued in force by, the Merchant Shipping Act, 1923 (XXI of 1923), or | an engineer's certificate granted under, or continued in force by, the Merchant Shipping Act, 1923, (XXI of 1923), shall not act as master or engineer, as the case may be, of a mechanically propelled vessel unless he also possesses- | (i) in case (a), such a master's or serang's certificate granted under this Act as qualifies him under this Chapter to act as master of the mechanically propelled vessel, or | (ii) in case (b), such an engineer's or engine-driver's certificate granted under this Act as qualifies him under this Chapter to act as engineer of the mechanically propelled vessel:" }

/-- Master credentials under ss. 22A(1)–(2) and 25–28. For `.s22AMasterLicence`, `licenceNhpCap`
is the NHP ceiling authorised by the Provincial Government (at most `170` NHP under s. 22A(1)),
`applicableToVesselAndVoyage` reflects s. 25(a)'s vessel-and-voyage scope, and
`underlyingCertCurrent` reflects s. 22A(2)'s condition that the holder remains in possession of
and entitled to the underlying second-class master's certificate. `.msaMasterOnly` represents a
Merchant Shipping Act master's certificate held without a separate qualifying certificate under
this Act (subject to s. 28 Provincial Government orders). -/
inductive ImpvMasterCert where
  | serang
  | secondClassMaster
  | s22AMasterLicence (licenceNhpCap : Nat) (applicableToVesselAndVoyage underlyingCertCurrent : Bool)
  | firstClassMasterAct
  | msaMasterOnly
  deriving Repr, DecidableEq

/-- Engineer / engine-driver credentials under ss. 22A(1)–(2) and 25–28 (symmetric to
`ImpvMasterCert`, with s. 22A(2)'s underlying first-class engine-driver's certificate and
s. 28's Provincial Government override for MSA-only engineer certificates). -/
inductive ImpvEngineerCert where
  | secondClassEngineDriver
  | firstClassEngineDriver
  | s22AEngineerLicence (licenceNhpCap : Nat) (applicableToVesselAndVoyage underlyingCertCurrent : Bool)
  | engineerAct
  | msaEngineerOnly
  deriving Repr, DecidableEq

/-- Whether a master's certificate or s. 22A licence qualifies for a vessel of `nhp` nominal
horse-power under ss. 22A(1)–(2) and 25–28, taking account of:
- s. 22A(1)'s statutory ceiling (`licenceNhpCap ≤ 170`) and the licence's own cap (`nhp ≤ licenceNhpCap`),
- s. 25(a)'s requirement that the s. 22A licence be applicable to the vessel and voyage,
- s. 22A(2)'s requirement that the underlying 2nd-class master's certificate remain in force, and
- s. 28's Provincial Government order (`s28ProvincialOrderRequiresActCert`), under which an
  MSA-only certificate does not suffice unless the holder also holds the qualifying Act certificate. -/
def impvMasterQualified (s28ProvincialOrderRequiresActCert : Bool) (nhp : Nat)
    (cert : ImpvMasterCert) : Bool :=
  match cert with
  | .firstClassMasterAct => true
  | .msaMasterOnly => !s28ProvincialOrderRequiresActCert
  | .s22AMasterLicence licenceNhpCap applicableToVesselAndVoyage underlyingCertCurrent =>
    if 100 ≤ nhp then
      underlyingCertCurrent && applicableToVesselAndVoyage &&
        decide (licenceNhpCap ≤ 170) && decide (nhp ≤ licenceNhpCap)
    else
      underlyingCertCurrent
  | .secondClassMaster => decide (nhp < 100)
  | .serang => decide (nhp < 40)

/-- Whether an engineer's / engine-driver's certificate or s. 22A licence qualifies for a vessel
of `nhp` nominal horse-power under ss. 22A(1)–(2) and 25–28 (symmetric to `impvMasterQualified`). -/
def impvEngineerQualified (s28ProvincialOrderRequiresActCert : Bool) (nhp : Nat)
    (cert : ImpvEngineerCert) : Bool :=
  match cert with
  | .engineerAct => true
  | .msaEngineerOnly => !s28ProvincialOrderRequiresActCert
  | .s22AEngineerLicence licenceNhpCap applicableToVesselAndVoyage underlyingCertCurrent =>
    if 100 ≤ nhp then
      underlyingCertCurrent && applicableToVesselAndVoyage &&
        decide (licenceNhpCap ≤ 170) && decide (nhp ≤ licenceNhpCap)
    else
      underlyingCertCurrent
  | .firstClassEngineDriver => decide (nhp < 100)
  | .secondClassEngineDriver => decide (nhp < 40)

/-- Single dual-certificated person proviso applies under ss. 26–27 (`nhp < 100`), NOT s. 25. -/
def impvSingleDualCertPersonAllowed (nhp : Nat) : Bool := decide (nhp < 100)

/-- Eligibility for a s. 22A(1)(a) master's licence (≤ 170 NHP): holds 2nd-class master cert
and served ≥ 5 years (60 months) as master on ≥ 40 NHP vessel. -/
def impvS22AMasterLicenceEligible (hasSecondClassMaster : Bool)
    (serviceNhp serviceMonths : Nat) : Bool :=
  hasSecondClassMaster && decide (40 ≤ serviceNhp) && decide (60 ≤ serviceMonths)

/-- Eligibility for a s. 22A(1)(b) engineer's licence (≤ 170 NHP): holds 1st-class engine-
driver cert, served ≥ 5 years (60 months) on ≥ 70 NHP vessel, including ≥ 2.5 years (30 months)
as engine-driver under s. 26. -/
def impvS22AEngineerLicenceEligible (hasFirstClassDriver : Bool)
    (serviceNhp totalMonths s26Months : Nat) : Bool :=
  hasFirstClassDriver && decide (70 ≤ serviceNhp) && decide (60 ≤ totalMonths) &&
    decide (30 ≤ s26Months) && decide (s26Months ≤ totalMonths)

/-- A first-class master's certificate and a full engineer's certificate granted under this Act
qualify at every horse-power regardless of any s. 28 order; an MSA-only certificate qualifies
at every horse-power when no s. 28 order applies, and is barred at every horse-power when a
s. 28 Provincial Government order requires an Act certificate. -/
theorem impv_top_certificates_qualify_every_nhp (s28 : Bool) (nhp : Nat) :
    impvMasterQualified s28 nhp .firstClassMasterAct = true ∧
    impvEngineerQualified s28 nhp .engineerAct = true ∧
    impvMasterQualified false nhp .msaMasterOnly = true ∧
    impvMasterQualified true nhp .msaMasterOnly = false ∧
    impvEngineerQualified false nhp .msaEngineerOnly = true ∧
    impvEngineerQualified true nhp .msaEngineerOnly = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Monotonicity across horse-power tiers: any master certificate or s. 22A licence that
qualifies for `nhp2` also qualifies for every lower nominal horse-power `nhp1 ≤ nhp2`. -/
theorem impv_master_qualification_mono {s28 : Bool} {nhp1 nhp2 : Nat} (hle : nhp1 ≤ nhp2)
    (cert : ImpvMasterCert) (h : impvMasterQualified s28 nhp2 cert = true) :
    impvMasterQualified s28 nhp1 cert = true := by
  cases cert with
  | serang => exact decide_eq_true (Nat.lt_of_le_of_lt hle (of_decide_eq_true h))
  | secondClassMaster => exact decide_eq_true (Nat.lt_of_le_of_lt hle (of_decide_eq_true h))
  | firstClassMasterAct => rfl
  | msaMasterOnly => exact h
  | s22AMasterLicence cap app cur =>
    dsimp only [impvMasterQualified] at h ⊢
    by_cases h1 : 100 ≤ nhp1
    · have h2 : 100 ≤ nhp2 := Nat.le_trans h1 hle
      rw [if_pos h1]
      rw [if_pos h2] at h
      have hleft := band_left h
      have hcap : nhp2 ≤ cap := of_decide_eq_true (band_right h)
      rw [hleft, decide_eq_true (Nat.le_trans hle hcap)]
      rfl
    · rw [if_neg h1]
      by_cases h2 : 100 ≤ nhp2
      · rw [if_pos h2] at h
        exact band_left (band_left (band_left h))
      · rw [if_neg h2] at h
        exact h

/-- Monotonicity across horse-power tiers for engineers and engine-drivers. -/
theorem impv_engineer_qualification_mono {s28 : Bool} {nhp1 nhp2 : Nat} (hle : nhp1 ≤ nhp2)
    (cert : ImpvEngineerCert) (h : impvEngineerQualified s28 nhp2 cert = true) :
    impvEngineerQualified s28 nhp1 cert = true := by
  cases cert with
  | secondClassEngineDriver => exact decide_eq_true (Nat.lt_of_le_of_lt hle (of_decide_eq_true h))
  | firstClassEngineDriver => exact decide_eq_true (Nat.lt_of_le_of_lt hle (of_decide_eq_true h))
  | engineerAct => rfl
  | msaEngineerOnly => exact h
  | s22AEngineerLicence cap app cur =>
    dsimp only [impvEngineerQualified] at h ⊢
    by_cases h1 : 100 ≤ nhp1
    · have h2 : 100 ≤ nhp2 := Nat.le_trans h1 hle
      rw [if_pos h1]
      rw [if_pos h2] at h
      have hleft := band_left h
      have hcap : nhp2 ≤ cap := of_decide_eq_true (band_right h)
      rw [hleft, decide_eq_true (Nat.le_trans hle hcap)]
      rfl
    · rw [if_neg h1]
      by_cases h2 : 100 ≤ nhp2
      · rw [if_pos h2] at h
        exact band_left (band_left (band_left h))
      · rw [if_neg h2] at h
        exact h

theorem impv_hp_certificate_boundaries :
    impvMasterQualified false 39 .serang = true ∧ impvMasterQualified false 40 .serang = false ∧
    impvMasterQualified false 40 .secondClassMaster = true ∧
    impvMasterQualified false 99 .secondClassMaster = true ∧
    impvMasterQualified false 100 .secondClassMaster = false ∧
    impvMasterQualified false 170 (.s22AMasterLicence 170 true true) = true ∧
    impvMasterQualified false 171 (.s22AMasterLicence 170 true true) = false ∧
    impvMasterQualified false 120 (.s22AMasterLicence 120 true true) = true ∧
    impvMasterQualified false 150 (.s22AMasterLicence 120 true true) = false ∧
    impvMasterQualified false 120 (.s22AMasterLicence 120 false true) = false ∧
    impvMasterQualified false 120 (.s22AMasterLicence 120 true false) = false ∧
    impvMasterQualified false 30 (.s22AMasterLicence 120 true false) = false ∧
    impvMasterQualified false 150 (.s22AMasterLicence 180 true true) = false ∧
    impvMasterQualified false 200 .msaMasterOnly = true ∧
    impvMasterQualified true 200 .msaMasterOnly = false ∧
    impvMasterQualified true 30 .msaMasterOnly = false ∧
    impvEngineerQualified false 39 .secondClassEngineDriver = true ∧
    impvEngineerQualified false 40 .secondClassEngineDriver = false ∧
    impvEngineerQualified false 99 .firstClassEngineDriver = true ∧
    impvEngineerQualified false 100 .firstClassEngineDriver = false ∧
    impvEngineerQualified false 170 (.s22AEngineerLicence 170 true true) = true ∧
    impvEngineerQualified false 171 (.s22AEngineerLicence 170 true true) = false ∧
    impvEngineerQualified false 150 (.s22AEngineerLicence 120 true true) = false ∧
    impvEngineerQualified true 200 .msaEngineerOnly = false ∧
    impvSingleDualCertPersonAllowed 99 = true ∧
    impvSingleDualCertPersonAllowed 100 = false ∧
    impvS22AMasterLicenceEligible true 40 60 = true ∧
    impvS22AMasterLicenceEligible true 39 60 = false ∧
    impvS22AMasterLicenceEligible true 40 59 = false ∧
    impvS22AEngineerLicenceEligible true 70 60 30 = true ∧
    impvS22AEngineerLicenceEligible true 70 60 29 = false ∧
    impvS22AEngineerLicenceEligible true 69 60 30 = false := by
  decide +kernel

def impvCasualtyReportAndCourtText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 32, 33(2)"
    pdfFile := impvPdf
    pdfPage := 20
    verbatim := "the master of the mechanically propelled vessel shall forthwith give notice of the wreck, abandonment, damage, casualty, or loss to the officer in charge of the nearest police-station. | (2) A special Court appointed under clause (a) of sub-section (1) shall consist of not less than two nor more than four persons, of whom one shall be a Magistrate, one shall be a person conversant with maritime affairs or with the navigation of mechanically propelled vessels" }

def impvAssessorsAndDetentionCapText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 37(1), 39(3)"
    pdfFile := impvPdf
    pdfPage := 21
    verbatim := "the Court shall appoint as its assessors, for the purposes of the investigation, two persons having experience in the merchant service or in the navigation of mechanically propelled vessels. | (3) No person shall be detained under this section for more than forty-eight hours." }

def impvEmergencyControlBoardText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 74A"
    pdfFile := impvPdf
    pdfPage := 30
    verbatim := "appoint an Inland Waterways Control Board consisting of:- | (1) A nominee of the Federal Government, | (2) A nominee of the Provincial Government, and | (3) A representative of the Steamer Companies operating in the Province." }

def impvSpecialCourtSizeLawful (members : Nat) : Bool :=
  decide (2 ≤ members) && decide (members ≤ 4)

def impvMandatoryAssessorsOnSuspension : Nat := 2
def impvWitnessDetentionLawful (detentionHours : Nat) : Bool := decide (detentionHours ≤ 48)
def impvControlBoardMembers : Nat := 1 + 1 + 1

def impvScheduleIText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Schedule I and Schedule IA (entry 1)"
    pdfFile := impvPdf
    pdfPage := 31
    verbatim := "SCHEDULE I RATES OF SURVEY FEES See sections 6 and 19 (d) Tons Rs. For mechanically propelled vessels of less than - 100 25 “ “ “ “ “ “ 100 Tons and upto 200 40 “ “ “ “ “ “ 200 “ “ “ 350 50 “ “ “ “ “ “ 350 “ “ “ 700 60 “ “ “ “ “ “ 700 “ “ “ 1000 80 “ “ “ “ “ “ 1000 “ “ “ 1500 100 “ “ “ “ “ “ 1500 “ and upwards.. 120 SCHEDULE IA RATES OF REGISTRATION FEES See sections 6 and 19(d) Tons Rs. For mechanically propelled vessels of less than --- 100 50" }

def impvScheduleIAContText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Schedule IA (entries 2-7)"
    pdfFile := impvPdf
    pdfPage := 32
    verbatim := "SCHEDULE IA “ “ “ “ “ “ 100 Tons and upto 200 80 “ “ “ “ “ “ 200 “ “ “ 350 100 “ “ “ “ “ “ 350 “ “ “ 700 120 “ “ “ “ “ “ 700 “ “ “ 1000 160 “ “ “ “ “ “ 1000 “ “ “ 1500 200 “ “ “ “ “ “ 1500 “ and upwards.. 240" }

/-- The seven tonnage fee bands of Schedules I and IA. Note that the printed text repeats
each interior boundary (`200, 350, 700, 1000, 1500`) across two adjacent rows. -/
inductive ImpvTonnageBand where
  | under100
  | t100to200
  | t200to350
  | t350to700
  | t700to1000
  | t1000to1500
  | t1500AndUpwards
  deriving Repr, DecidableEq

def impvSurveyFeeRupees : ImpvTonnageBand → Nat
  | .under100 => 25
  | .t100to200 => 40
  | .t200to350 => 50
  | .t350to700 => 60
  | .t700to1000 => 80
  | .t1000to1500 => 100
  | .t1500AndUpwards => 120

def impvRegistrationFeeRupees : ImpvTonnageBand → Nat
  | .under100 => 50
  | .t100to200 => 80
  | .t200to350 => 100
  | .t350to700 => 120
  | .t700to1000 => 160
  | .t1000to1500 => 200
  | .t1500AndUpwards => 240

/-- Every tonnage band in Schedule IA (registration fees) is exactly double the corresponding
survey fee in Schedule I. -/
theorem impv_registration_fee_always_double_survey_fee (b : ImpvTonnageBand) :
    impvRegistrationFeeRupees b = 2 * impvSurveyFeeRupees b := by
  cases b <;> rfl

theorem impv_court_board_and_fee_bounds :
    impvSpecialCourtSizeLawful 1 = false ∧ impvSpecialCourtSizeLawful 2 = true ∧
    impvSpecialCourtSizeLawful 4 = true ∧ impvSpecialCourtSizeLawful 5 = false ∧
    impvMandatoryAssessorsOnSuspension = 2 ∧
    impvWitnessDetentionLawful 48 = true ∧ impvWitnessDetentionLawful 49 = false ∧
    impvControlBoardMembers = 3 ∧
    impvSurveyFeeRupees .under100 < impvSurveyFeeRupees .t1500AndUpwards := by
  decide +kernel

def impvRulePenaltiesS52To54Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 52(3), 53(3), 54(2)"
    pdfFile := impvPdf
    pdfPage := 25
    verbatim := "(3) Any rule made under this section may contain a provision that any person committing a breach of it shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both." }

def impvRulePenaltiesS53S54Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 53(3), 54(2)"
    pdfFile := impvPdf
    pdfPage := 26
    verbatim := "(3) Any rule made under this section may contain a provision that any person committing a breach of it shall be punishable with fine which may extend to twenty rupees. | (2) Any rule made under this section may contain a provision that any person committing a breach of it shall be punishable with fine which may extend to fifty rupees." }

def impvChapter7OffencesS55To58Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 55(1), 56, 57, 58"
    pdfFile := impvPdf
    pdfPage := 27
    verbatim := "55. Penalty for making voyage without certificate of survey.___(1) | the owner and the master of the mechanically propelled vessel shall each be punishable with fine, which may extend to one thousand rupees. | 56. Penalty for neglect to affix certificate of survey in mechanically propelled vessel. | publishable with fine which may extend to one hundred rupees. | 57. Penalty for neglect or refusal to deliver up certificate of survey. | punishable with fine which may extend to one hundred rupees. | 58. Penalty for carrying excessive number of passengers on board. | the owner and the master shall each be punishable with fine which may extend to ten rupees for every passenger over and above that number." }

def impvChapter7OffencesS59To63Text : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 59, 60, 61, 62, 63"
    pdfFile := impvPdf
    pdfPage := 28
    verbatim := "he shall be punishable with fine which may extend to five hundred rupees. | 60. Penalty for master failing to give notice of wreck or casualty. | punishable with fine which may extend to five hundred rupees, and, in default of payment of such fine, with simple imprisonment for a term which may extend to three months. | 61. Penalty for failing to deliver up suspended or cancelled certificate. | punishable with fine, which may extend to five hundred rupees. | 62. Penalty for talking or delivering or tendering for carriage dangerous goods on board mechanically propelled vessel without notice. | punishable with fine which may extend to two hundred rupees, and the goods shall be forfeited to Government. | 63. Penalty for misconduct or neglect endangering mechanically propelled vessel or life or limb. | punishable with fine which may extend to one thousand rupees, or with imprisonment for a term which may extend to two years, or with both." }

def impvGeneralRuleAndEmergencyPenaltiesText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Sections 67(2), 74E"
    pdfFile := impvPdf
    pdfPage := 29
    verbatim := "(2) Any rule made under this section may contain a provision that any person committing a breach of it shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both." }

def impvSection74EPenaltyText : StatutoryText :=
  { act := "Inland Mechanically Propelled Vessels Act, 1917 (Act I of 1917)"
    citation := "Section 74E"
    pdfFile := impvPdf
    pdfPage := 31
    verbatim := "74E. Penalties. Any person contravening an order under section 54A or section 74B or any provision of section 74D shall be liable for each offence to a fine not exceeding one thousand rupees." }

inductive ImpvOffence where
  | failDeliverLostRegistryS19F
  | failEndorseOwnershipS19G
  | accidentProtectionRuleS52_3
  | passengerCarriageRuleS53_3
  | passengerProtectionRuleS54_2
  | voyageWithoutSurveyS55_1
  | neglectAffixCertS56
  | failDeliverSurveyCertS57
  | unqualifiedMasterOrEngineerS59
  | failNotifyCasualtyS60
  | failDeliverSuspendedCertS61
  | dangerousGoodsNoNoticeS62
  | endangeringVesselOrLifeS63
  | generalRuleBreachS67_2
  | rateOrRouteOrderBreachS74E
  deriving Repr, DecidableEq

/-- Note on s. 60: the 3-month simple imprisonment applies specifically in default of payment
of the Rs. 500 fine. -/
def impvPenalty : ImpvOffence → PenaltyCeiling
  | .failDeliverLostRegistryS19F => ⟨.none, .rupees 100⟩
  | .failEndorseOwnershipS19G => ⟨.none, .rupees 100⟩
  | .accidentProtectionRuleS52_3 => ⟨.term 6, .rupees 500⟩
  | .passengerCarriageRuleS53_3 => ⟨.none, .rupees 20⟩
  | .passengerProtectionRuleS54_2 => ⟨.none, .rupees 50⟩
  | .voyageWithoutSurveyS55_1 => ⟨.none, .rupees 1000⟩
  | .neglectAffixCertS56 => ⟨.none, .rupees 100⟩
  | .failDeliverSurveyCertS57 => ⟨.none, .rupees 100⟩
  | .unqualifiedMasterOrEngineerS59 => ⟨.none, .rupees 500⟩
  | .failNotifyCasualtyS60 => ⟨.simple 3, .rupees 500⟩
  | .failDeliverSuspendedCertS61 => ⟨.none, .rupees 500⟩
  | .dangerousGoodsNoNoticeS62 => ⟨.none, .rupees 200⟩
  | .endangeringVesselOrLifeS63 => ⟨.term 24, .rupees 1000⟩
  | .generalRuleBreachS67_2 => ⟨.term 6, .rupees 500⟩
  | .rateOrRouteOrderBreachS74E => ⟨.none, .rupees 1000⟩

/-- Section 58: fine up to Rs. 10 per excess passenger (payable by owner and master each). -/
def impvExcessPassengerMaxFineEach (certifiedMax actualOnBoard : Nat) : Nat :=
  10 * (actualOnBoard - certifiedMax)

theorem impv_all_fixed_penalties_bounded (o : ImpvOffence) :
    (impvPenalty o).prisonAtMost 24 = true ∧ (impvPenalty o).fineAtMost 1000 = true := by
  cases o <;> decide +kernel

theorem impv_excess_passenger_fine_checks :
    impvExcessPassengerMaxFineEach 50 50 = 0 ∧
    impvExcessPassengerMaxFineEach 50 40 = 0 ∧
    impvExcessPassengerMaxFineEach 50 57 = 70 ∧
    (impvPenalty .endangeringVesselOrLifeS63).prisonMonths = 24 ∧
    (impvPenalty .failNotifyCasualtyS60).prison = .simple 3 := by
  decide +kernel

/-! ## 6. Post Office Act, 1898 (Act VI of 1898) -/

def postExtentText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 1(1)-(2)"
    pdfFile := postPdf
    pdfPage := 6
    verbatim := "1. Short title, extent, application and commencement.___(1) This Act may be called the *Post Office Act, 1898. | (2) It extends to the whole of Pakistan and applies to all citizens of Pakistan and persons in the service of Government wherever they may be." }

def postExclusivePrivilegeS4Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 4(1)"
    pdfFile := postPdf
    pdfPage := 8
    verbatim := "4. Exclusive privilege of conveying letters reserved to the Government.___(1) Wherever within Pakistan posts or postal communications are established by the Federal Government, the Federal Government shall have the exclusive privilege of conveying by post, from one place to another, all letters, except in the following cases, and shall also have the exclusive privilege of performing all the incidental services of receiving, collecting, sending, dispatching and delivering all letters, except in the following cases, that is to say :___" }

def postExclusivePrivilegeExceptionsAndS5Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 4(1)(a)-(c) proviso, 4(2), 5(a)-(c)"
    pdfFile := postPdf
    pdfPage := 9
    verbatim := "(a) letters sent by a private friend in his way, journey or travel, to be delivered by him to the person to whom they are directed, without hire, reward or other profit or advantage for receiving, carrying or delivering them; | (b) letters solely concerning the affairs of the sender or receiver thereof, sent by a messenger on purpose; and | (c) letters solely concerning goods or property, sent by sea or by land or by air to be delivered with the goods or property which the letters concern, without hire, reward or other profit or advantage for receiving, carrying or delivering them: | Provided that nothing in the section shall authorise any person to make a collection of letters excepted as aforesaid for the purpose of sending them otherwise than by post. | (2) For the purposes of this section and section 5, the expression “letters” includes postcards. | (a) common carriers of passengers or goods, and their servants or agents, except as regards letters solely concerning goods in their carts or carriages; | (b) owners and masters of vessels sailing or passing on any river or canal in Pakistan, or between any ports or places in Pakistan, and their servants or agents, except as regards letters solely concerning goods on board, and except as regards postal articles received for conveyance under, Chapter VIII ; and | (c) owners, pilots and other members of the crew of aircraft flying from or to any airports in Pakistan." }

inductive PostItemKind where
  | letter
  | postcard
  | nonLetterParcelOrOther
  deriving Repr, DecidableEq

/-- Conveyance channels relevant to the three s. 4(1)(a)–(c) exceptions:
- `.privateFriendNoReward`: s. 4(1)(a) private friend on journey without hire/reward/profit;
- `.senderOrReceiverAffairsMessenger`: s. 4(1)(b) letter **solely concerning the affairs of the
  sender or receiver thereof**, sent by a messenger on purpose;
- `.accompanyingGoodsNoReward`: s. 4(1)(c) letter solely concerning accompanying goods/property
  delivered therewith without hire/reward/profit;
- `.commercialOrOther`: all other channels (including messenger letters not solely concerning
  the sender's or receiver's affairs). -/
inductive PostConveyanceChannel where
  | privateFriendNoReward
  | senderOrReceiverAffairsMessenger
  | accompanyingGoodsNoReward
  | commercialOrOther
  deriving Repr, DecidableEq

inductive PostSection5Carrier where
  | commonCarrier
  | domesticVesselOwnerOrMaster
  | aircraftOwnerPilotOrCrew
  deriving Repr, DecidableEq

/-- Under s. 4(1)–(2), letters AND postcards fall inside the Federal Government's exclusive
privilege unless conveyed via one of the three exceptions (a)–(c), AND the proviso bars any
collection even of excepted letters for non-postal dispatch. -/
def postCoveredByExclusivePrivilege (postsEstablished : Bool) (item : PostItemKind)
    (channel : PostConveyanceChannel) (isCollection : Bool) : Bool :=
  if !postsEstablished then false
  else match item with
  | .nonLetterParcelOrOther => false
  | .letter | .postcard =>
    if isCollection then true
    else match channel with
    | .privateFriendNoReward => false
    | .senderOrReceiverAffairsMessenger => false
    | .accompanyingGoodsNoReward => false
    | .commercialOrOther => true

/-- Under s. 5, common carriers, domestic vessels and aircraft crew are expressly forbidden
from conveying letters/postcards (even without hire or reward), subject to the goods-on-board
carve-out for (a) and (b) and Chapter VIII mail bags for (b); clause (c) has no carve-out. -/
def postForbiddenBySection5 (postsEstablished : Bool) (item : PostItemKind)
    (carrier : PostSection5Carrier) (solelyConcerningGoodsOnBoard underChapterVIII : Bool) : Bool :=
  if !postsEstablished then false
  else match item with
  | .nonLetterParcelOrOther => false
  | .letter | .postcard =>
    match carrier with
    | .commonCarrier => !solelyConcerningGoodsOnBoard
    | .domesticVesselOwnerOrMaster => !(solelyConcerningGoodsOnBoard || underChapterVIII)
    | .aircraftOwnerPilotOrCrew => true

/-- Proviso to s. 4(1): making a collection of letters or postcards for non-postal dispatch
is ALWAYS inside the exclusive privilege, regardless of which s. 4(1)(a)–(c) exception applied
to individual letters. -/
theorem post_collection_always_covered_by_privilege (ch : PostConveyanceChannel) :
    postCoveredByExclusivePrivilege true .letter ch true = true ∧
    postCoveredByExclusivePrivilege true .postcard ch true = true := by
  cases ch <;> exact ⟨rfl, rfl⟩

/-- Non-letter postal articles (parcels etc.) never fall under s. 4's letter monopoly. -/
theorem post_non_letters_outside_s4_privilege (est coll : Bool) (ch : PostConveyanceChannel) :
    postCoveredByExclusivePrivilege est .nonLetterParcelOrOther ch coll = false := by
  cases est <;> rfl

/-- Section 4(2): postcards have identical exclusive-privilege status to letters. -/
theorem post_postcard_identical_to_letter (est coll : Bool) (ch : PostConveyanceChannel) :
    postCoveredByExclusivePrivilege est .postcard ch coll =
    postCoveredByExclusivePrivilege est .letter ch coll := by
  cases est <;> cases coll <;> cases ch <;> rfl

/-- Section 5(c): unlike common carriers and domestic vessels, aircraft crew enjoy no
goods-on-board carve-out from the s. 5 prohibition. -/
theorem post_section5_aircraft_has_no_goods_carveout (goods ch8 : Bool) :
    postForbiddenBySection5 true .letter .aircraftOwnerPilotOrCrew goods ch8 = true ∧
    postForbiddenBySection5 true .letter .commonCarrier true false = false ∧
    postForbiddenBySection5 true .letter .domesticVesselOwnerOrMaster false true = false := by
  cases goods <;> cases ch8 <;> exact ⟨rfl, rfl, rfl⟩

def postRegisteredNewspaperText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 9(2)"
    pdfFile := postPdf
    pdfPage := 11
    verbatim := "every publication, consisting wholly or in great part of political or other news, or of articles relating thereto, or to other current topics, with or without advertisements, shall be deemed a newspaper, subject to the following conditions, namely:___ | (a) that it is published in numbers at intervals of not more than thirty-one days; and | (b) that it has a bona fide list of subscribers." }

def postContrabandWitnessesText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 24 first proviso"
    pdfFile := postPdf
    pdfPage := 15
    verbatim := "Provided, first, that, if the Director General so directs in the case of any post office or class of post office, the officer in charge of the post office shall call in two respectable persons as witnesses before he opens a postal article in the absence of the addressee or his agent:" }

def postDetainedReleaseClocksText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 27B(3) provisos"
    pdfFile := postPdf
    pdfPage := 18
    verbatim := "Provided that any person interested in any article detained under the provisions of clause (a) of sub-section (l) may, within two months from the date of such detention, apply to the Provincial Government for release of the same | Provided also that, if such application is rejected, the applicant may, within two months from the date of the order rejecting the application, apply to the High Court for release of the article and its contents" }

def postInsuredLiabilityCapText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 33"
    pdfFile := postPdf
    pdfPage := 20
    verbatim := "shall be liable to pay compensation, not exceeding the amount for which a postal article has been insured, to the sender thereof for the loss of the postal article or its contents, or for any damage caused to it in course of transmission by post: | Provided that the compensation so payable shall in no case exceed the value of the article lost or the amount of the damage caused." }

def postUndeliveredDetentionText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 39 proviso (a)-(b)"
    pdfFile := postPdf
    pdfPage := 23
    verbatim := "(a) letters and postcards shall be destroyed; | (b) money or saleable property, not being of a perishable nature, found in any undelivered postal article, shall be detained for a period of one year in the office of the Post Master General, and, if on the expiration of that period no person has established his right thereto, shall, if money, be credited to the Post Office, and, if saleable property, be sold, the sale-proceeds being credited to the Post Office." }

def postMoneyOrderUnclaimedText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 44(2)"
    pdfFile := postPdf
    pdfPage := 24
    verbatim := "(2) If neither the payee nor the remitter of a money order can be found, and if within the period of one year from the date of the issue of the order no claim is made by such payee or remitter, the amount of such order shall not be claimable from the Government." }

def postMoneyOrderSuitBarText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 48(d)"
    pdfFile := postPdf
    pdfPage := 25
    verbatim := "No suit or other legal proceeding shall be instituted against the Government or any officer of the Post Office in respect of___ | (d) any wrong payment of a money order after the expiration of one year from the date of the issue of the order;" }

/-- Section 9(2): to be deemed a registered newspaper, a publication must consist wholly or in
great part of political/other news or articles on current topics (`whollyOrLargelyNews`), be
published in numbers at intervals of at most 31 days (`0 < intervalDays ≤ 31`), and have a
bona fide list of subscribers. -/
def postRegisteredNewspaperEligible (whollyOrLargelyNews hasBonaFideSubscribers : Bool)
    (intervalDays : Nat) : Bool :=
  whollyOrLargelyNews && hasBonaFideSubscribers &&
    decide (0 < intervalDays) && decide (intervalDays ≤ 31)

/-- Section 24 first proviso: two respectable witnesses are required ONLY IF the Director General
has so directed for that post office (or class of post office) AND the officer opens the postal
article in the absence of the addressee or his agent. -/
def postContrabandOpeningMinWitnesses : Nat := 2

def postContrabandOpeningWitnessesRequired (dgDirected addresseeOrAgentAbsent : Bool) : Bool :=
  dgDirected && addresseeOrAgentAbsent

/-- Under s. 27B(3) provisos (clause (a) treasonable/seditious detentions only): 2 months
from detention to apply to Provincial Government, and 2 months from rejection to High Court. -/
def postDetainedGovReleaseAppTimely (detainedUnderClauseA : Bool)
    (detentionMonth appMonth : Nat) : Bool :=
  detainedUnderClauseA && withinWindow 2 detentionMonth appMonth

def postDetainedHighCourtAppTimely (rejectionMonth appMonth : Nat) : Bool :=
  withinWindow 2 rejectionMonth appMonth

/-- Exact double cap on insured postal article compensation under s. 33. -/
def postInsuredCompensationCap (insuredAmount actualLoss : Nat) : Nat :=
  min insuredAmount actualLoss

def postInsuredCompensationLawful (insuredAmount actualLoss paid : Nat) : Bool :=
  decide (paid ≤ insuredAmount) && decide (paid ≤ actualLoss)

/-- Non-perishable money/saleable property found in an undelivered postal article (s. 39
proviso (b)): detained for 12 months in the office of the Post Master General, and credited/sold
ONLY if on the expiration of that 1-year period NO person has established his right thereto. -/
def postUndeliveredPropertyForfeitable (titleEstablished : Bool)
    (detainMonth checkMonth : Nat) : Bool :=
  (!titleEstablished) && afterWait 12 detainMonth checkMonth

/-- Section 44(2): an unclaimed money order ceases to be claimable from the Government ONLY IF
BOTH (i) neither the payee nor the remitter can be found AND (ii) after expiration of 1 year
(12 months) from the date of issue (`issueMonth + 12 < checkMonth`) no claim was made by either
payee or remitter within that 1-year period. -/
def postMoneyOrderUnclaimedBarred (neitherPayeeNorRemitterFound noClaimWithinOneYear : Bool)
    (issueMonth checkMonth : Nat) : Bool :=
  neitherPayeeNorRemitterFound && noClaimWithinOneYear &&
    decide (issueMonth + 12 < checkMonth)

/-- Section 48(d) substantive immunity: no suit or other legal proceeding lies against the
Government or any officer of the Post Office in respect of any wrong payment of a money order
that *occurs* after the expiration of 1 year (12 months) from the date of issue of the order.
The 1-year clock measures **issue → wrong payment** (`issueMonth` → `wrongPaymentMonth`),
NOT issue → lawsuit filing. -/
def postMoneyOrderWrongPaymentImmunized (issueMonth wrongPaymentMonth : Nat) : Bool :=
  decide (issueMonth + 12 < wrongPaymentMonth)

/-- Whether a wrong payment of a money order occurred chronologically within 1 year (12 months)
of issue and is therefore NOT immunized by s. 48(d) (subject to other clauses of s. 48 and
general limitation law). -/
def postMoneyOrderClaimNotImmunized (issueMonth wrongPaymentMonth : Nat) : Bool :=
  withinWindow 12 issueMonth wrongPaymentMonth

/-- For any chronologically valid wrong payment (`issueMonth ≤ wrongPaymentMonth`), s. 48(d)
substantive immunity is the exact negation of `postMoneyOrderClaimNotImmunized`. -/
theorem post_s48d_wrong_payment_partition {issueMonth wrongPaymentMonth : Nat}
    (hchrono : issueMonth ≤ wrongPaymentMonth) :
    postMoneyOrderWrongPaymentImmunized issueMonth wrongPaymentMonth =
      !(postMoneyOrderClaimNotImmunized issueMonth wrongPaymentMonth) := by
  dsimp only [postMoneyOrderWrongPaymentImmunized, postMoneyOrderClaimNotImmunized, withinWindow]
  rw [decide_eq_true hchrono]
  by_cases hle : wrongPaymentMonth ≤ issueMonth + 12
  · rw [decide_eq_true hle, decide_eq_false (Nat.not_lt_of_ge hle)]
    rfl
  · have hlt : issueMonth + 12 < wrongPaymentMonth := Nat.lt_of_not_ge hle
    rw [decide_eq_false hle, decide_eq_true hlt]
    rfl

theorem post_insured_compensation_cap_never_exceeds_either (insured loss : Nat) :
    postInsuredCompensationCap insured loss ≤ insured ∧
    postInsuredCompensationCap insured loss ≤ loss :=
  ⟨z_min_le_left insured loss, z_min_le_right insured loss⟩

theorem post_insured_compensation_lawful_iff_le_cap (insured loss paid : Nat) :
    postInsuredCompensationLawful insured loss paid = true ↔
    paid ≤ postInsuredCompensationCap insured loss := by
  dsimp only [postInsuredCompensationLawful, postInsuredCompensationCap]
  rw [Nat.min_def]
  constructor
  · intro h
    have hi : paid ≤ insured := of_decide_eq_true (band_left h)
    have hl : paid ≤ loss := of_decide_eq_true (band_right h)
    by_cases hle : insured ≤ loss
    · rw [if_pos hle]; exact hi
    · rw [if_neg hle]; exact hl
  · intro h
    by_cases hle : insured ≤ loss
    · rw [if_pos hle] at h
      rw [decide_eq_true h, decide_eq_true (Nat.le_trans h hle)]
      rfl
    · rw [if_neg hle] at h
      have hli : loss ≤ insured := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      rw [decide_eq_true (Nat.le_trans h hli), decide_eq_true h]
      rfl

theorem post_clocks_and_thresholds :
    postRegisteredNewspaperEligible true true 31 = true ∧
    postRegisteredNewspaperEligible true true 32 = false ∧
    postRegisteredNewspaperEligible true true 0 = false ∧
    postRegisteredNewspaperEligible true false 7 = false ∧
    postRegisteredNewspaperEligible false true 7 = false ∧
    postContrabandOpeningMinWitnesses = 2 ∧
    postContrabandOpeningWitnessesRequired true true = true ∧
    postContrabandOpeningWitnessesRequired false true = false ∧
    postContrabandOpeningWitnessesRequired true false = false ∧
    postDetainedGovReleaseAppTimely true 5 7 = true ∧
    postDetainedGovReleaseAppTimely true 5 8 = false ∧
    postDetainedGovReleaseAppTimely false 5 6 = false ∧
    postDetainedHighCourtAppTimely 8 10 = true ∧
    postDetainedHighCourtAppTimely 8 11 = false ∧
    postInsuredCompensationLawful 5000 3000 3000 = true ∧
    postInsuredCompensationLawful 5000 3000 3001 = false ∧
    postInsuredCompensationLawful 2000 3000 2001 = false ∧
    postUndeliveredPropertyForfeitable false 1 12 = false ∧
    postUndeliveredPropertyForfeitable false 1 13 = true ∧
    postUndeliveredPropertyForfeitable true 1 15 = false ∧
    postMoneyOrderUnclaimedBarred true true 1 13 = false ∧
    postMoneyOrderUnclaimedBarred true true 1 14 = true ∧
    postMoneyOrderUnclaimedBarred false true 1 14 = false ∧
    postMoneyOrderUnclaimedBarred true false 1 14 = false ∧
    postMoneyOrderClaimNotImmunized 1 13 = true ∧
    postMoneyOrderWrongPaymentImmunized 1 13 = false ∧
    postMoneyOrderClaimNotImmunized 1 14 = false ∧
    postMoneyOrderWrongPaymentImmunized 1 14 = true := by
  decide +kernel

def postOfficerOffencesS49To53Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 49, 50, 51, 52, 53"
    pdfFile := postPdf
    pdfPage := 26
    verbatim := "49. Penalty for misconduct of person employed to carry or deliver mail bags or postal articles.- | punishable with fine which may extend to fifty rupees. | 50. Penalty for voluntary withdrawal from duty, without permission or notice, of person employed to carry or deliver mail bags or postal articles. | without, permission or without having given one month’s previous notice in writing, shall be punishable with imprisonment which may extend to one month, or with fine which may extend to fifty rupees, or with both. | 51. Penalty for making false entry in register kept by person employed to carry or deliver postal articles. | imprisonment for a term which may extend to six months, or with fine, which may extend to one hundred rupees, or with both. | 52. Penalty for theft, dishonest misappropriation, secretion, destruction or throwing away of postal articles. | imprisonment for a term which may extend to seven years, and shall also be punishable with fine. | 53. Penalty for opening, detaining or delaying postal articles. | imprisonment for a term which may extend to two years, or with fine, or with both:" }

def postOfficerOffencesS54To56Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 54, 55, 56"
    pdfFile := postPdf
    pdfPage := 27
    verbatim := "54. Penalty for fraud in connection with official marks and for receipt of excess postage. | imprisonment for a term which may extend to two years, and shall also be punishable with fine. | 55. Penalty for fraudulently preparing, altering, secreting or destroying post office documents. | imprisonment for a term which may extend to two years, and shall also be punishable with fine. | 56. Penalty for fraudulently sending unpaid postal articles. | imprisonment for a term which may extend to two years, and shall also be punishable with fine." }

def postOtherOffencesS58To61Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 58(1)-(2), 59(1)-(2), 60(a)-(b), 61(1)"
    pdfFile := postPdf
    pdfPage := 28
    verbatim := "58. Penalty for contravention of section 4.___(1) | punishable with fine which may extend to fifty rupees or every such letter. | (2) Whoever, having already been convicted of an offence under this section, is again convicted thereunder, shall, on every such subsequent conviction, be punishable with fine which may extend to five hundred rupees. | 59. Penalty for contravention of section 5.___(1) | punishable with fine which may extend to fifty rupees for every such letter. | (2) Whoever, having already been convicted of an offence under this section, is again convicted thereunder, shall, on every such subsequent conviction, be punishable with fine which may extend to five hundred rupees. | 60. Penalty for breach of rules under section 16. | imprisonment for a term which may extend to six months, or with fine which may extend to two hundred rupees, or with both; or | (b) commits a breach of any other rule made under section 16, shall be punishable with fine which may extend to two hundred rupees. | 61. Penalty for contravention of section 19 or 20.___(1) | imprisonment for a term which may extend to one year, or with fine, or with both." }

def postOtherOffencesS62To67Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 62, 63, 64, 65, 66(1)-(2), 67"
    pdfFile := postPdf
    pdfPage := 29
    verbatim := "62. Penalty for defiling or injuring post office letter-boxes. | imprisonment for a term which may extend to one year, or with fine, or with both. | 63. Penalty for affixing without authority thing to, or painting, tarring or disfiguring, post office or post office letter-box. | punishable with fine which may extend to fifty rupees. | 64. Penalty for making false declaration. | punishable with fine which may extend to two hundred rupees, and, if the false declaration is made for the purpose of defrauding the Government, with fine which may extend to five hundred rupees. | 65. Penalty for master of ship failing to comply with the provisions of section 40 or 41. | punishable with fine which may extend to one thousand rupees. | 66. Penalty for detention of letters on board vessel arriving in port.___(1) | punishable with fine which may extend to fifty rupees for every such postal article as aforesaid. | (2) | punishable with fine which may extend to one hundred rupees for every such postal article. | 67. Penalty for detaining mails or opening mail bag. | punishable with fine which may extend to two hundred rupees:" }

def postOtherOffencesS68To72Text : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Sections 68, 69, 70, 72"
    pdfFile := postPdf
    pdfPage := 30
    verbatim := "68. Penalty for retaining postal articles wrongly delivered or mail bags. | imprisonment for a term which may extend to two years, and shall also be punishable with fine. | 69. Penalty for unlawfully diverting letters. | imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both: | Provided that nothing in this section shall apply to a person who does any act to which the section applies, if he is a parent, or in the position of a parent or guardian, of the addressee, and the addressee is a minor or a ward. | 70. Penalty for abetting, or attempting to commit, offences under Act. Whoever abets the commission of any offence punishable under this Act or attempts to commit any offence so punishable, shall be punishable with the punishment provided for that offence. | 72. Authority for prosecutions under certain sections of Act. No Court shall take cognizance of an offence punishable under any of the provisions of sections 51, 53, 54, clauses (a) and (b), 55, 56, 58, 59, 61,64,65, 66 and 67 of this Act, unless upon complaint made by order of, or under authority from, the Director General or a Post Master General." }

def postGeneralRulePenaltyText : StatutoryText :=
  { act := "Post Office Act, 1898 (Act VI of 1898)"
    citation := "Section 74(2)"
    pdfFile := postPdf
    pdfPage := 31
    verbatim := "(2) In making any rule under this Act, the Federal Government may direct that a breach of it shall be punishable with fine which may extend to fifty rupees." }

inductive PostOffence where
  | carrierMisconductS49
  | voluntaryWithdrawalS50
  | falseRegisterEntryS51
  | officerTheftOrDestructionS52
  | officerOpeningOrDelayS53
  | officerFraudOfficialMarksS54ab
  | officerExcessPostageS54c
  | officerFraudDocumentsS55
  | officerFraudUnpaidS56
  | privilegeBreachFirstS58_1 (letters : Nat)
  | privilegeBreachRepeatS58_2
  | forbiddenCarrierFirstS59_1 (letters : Nat)
  | forbiddenCarrierRepeatS59_2
  | stampOverchargeS60a
  | stampOtherRuleBreachS60b
  | injuriousOrIndecentPostS61
  | defilingLetterBoxS62
  | disfiguringPostOfficeS63
  | falseDeclarationOrdinaryS64
  | falseDeclarationToDefraudS64
  | shipMasterMailDefaultS65
  | shipDetentionBeforeDemandS66_1 (articles : Nat)
  | shipDetentionAfterDemandS66_2 (articles : Nat)
  | detainingMailsOrOpeningBagS67
  | retainingWronglyDeliveredS68
  | unlawfullyDivertingLettersS69
  | generalRuleBreachS74_2
  deriving Repr, DecidableEq

def postPenalty : PostOffence → PenaltyCeiling
  | .carrierMisconductS49 => ⟨.none, .rupees 50⟩
  | .voluntaryWithdrawalS50 => ⟨.term 1, .rupees 50⟩
  | .falseRegisterEntryS51 => ⟨.term 6, .rupees 100⟩
  | .officerTheftOrDestructionS52 => ⟨.term 84, .unlimited⟩
  | .officerOpeningOrDelayS53 => ⟨.term 24, .unlimited⟩
  | .officerFraudOfficialMarksS54ab => ⟨.term 24, .unlimited⟩
  | .officerExcessPostageS54c => ⟨.term 24, .unlimited⟩
  | .officerFraudDocumentsS55 => ⟨.term 24, .unlimited⟩
  | .officerFraudUnpaidS56 => ⟨.term 24, .unlimited⟩
  | .privilegeBreachFirstS58_1 n => ⟨.none, .rupees (50 * n)⟩
  | .privilegeBreachRepeatS58_2 => ⟨.none, .rupees 500⟩
  | .forbiddenCarrierFirstS59_1 n => ⟨.none, .rupees (50 * n)⟩
  | .forbiddenCarrierRepeatS59_2 => ⟨.none, .rupees 500⟩
  | .stampOverchargeS60a => ⟨.term 6, .rupees 200⟩
  | .stampOtherRuleBreachS60b => ⟨.none, .rupees 200⟩
  | .injuriousOrIndecentPostS61 => ⟨.term 12, .unlimited⟩
  | .defilingLetterBoxS62 => ⟨.term 12, .unlimited⟩
  | .disfiguringPostOfficeS63 => ⟨.none, .rupees 50⟩
  | .falseDeclarationOrdinaryS64 => ⟨.none, .rupees 200⟩
  | .falseDeclarationToDefraudS64 => ⟨.none, .rupees 500⟩
  | .shipMasterMailDefaultS65 => ⟨.none, .rupees 1000⟩
  | .shipDetentionBeforeDemandS66_1 n => ⟨.none, .rupees (50 * n)⟩
  | .shipDetentionAfterDemandS66_2 n => ⟨.none, .rupees (100 * n)⟩
  | .detainingMailsOrOpeningBagS67 => ⟨.none, .rupees 200⟩
  | .retainingWronglyDeliveredS68 => ⟨.term 24, .unlimited⟩
  | .unlawfullyDivertingLettersS69 => ⟨.term 6, .rupees 500⟩
  | .generalRuleBreachS74_2 => ⟨.none, .rupees 50⟩

/-- Section 70: abetment or attempt carries the exact same punishment ceiling as the
principal offence. -/
def postAbetOrAttemptPenalty (o : PostOffence) : PenaltyCeiling := postPenalty o

/-- Per-letter / per-article fine ceilings under ss. 58(1), 59(1), 66(1), 66(2). -/
def postPerLetterFirstOffenceCap (letters : Nat) : Nat := 50 * letters
def postShipDetentionBeforeDemandCap (articles : Nat) : Nat := 50 * articles
def postShipDetentionAfterDemandCap (articles : Nat) : Nat := 100 * articles

/-- Notice requirement for voluntary withdrawal from mail-carrying duty under s. 50:
exempt if permitted OR after 1 month's prior written notice. -/
def postWithdrawalLawful (hasPermission : Bool) (noticeMonth withdrawMonth : Nat) : Bool :=
  hasPermission || afterWait 1 noticeMonth withdrawMonth

/-- Whether cognizance requires a complaint authorized by the Director General or a
Post Master General under s. 72 (complete coverage of ss. 49–69 & 74(2): includes ss. 51, 53,
54(a)–(b), 55, 56, 58(1)–(2), 59(1)–(2), 61, 64, 65, 66(1)–(2), and 67; omits s. 54(c)). -/
def postRequiresSection72Sanction : PostOffence → Bool
  | .falseRegisterEntryS51
  | .officerOpeningOrDelayS53
  | .officerFraudOfficialMarksS54ab
  | .officerFraudDocumentsS55
  | .officerFraudUnpaidS56
  | .privilegeBreachFirstS58_1 _
  | .privilegeBreachRepeatS58_2
  | .forbiddenCarrierFirstS59_1 _
  | .forbiddenCarrierRepeatS59_2
  | .injuriousOrIndecentPostS61
  | .falseDeclarationOrdinaryS64
  | .falseDeclarationToDefraudS64
  | .shipMasterMailDefaultS65
  | .shipDetentionBeforeDemandS66_1 _
  | .shipDetentionAfterDemandS66_2 _
  | .detainingMailsOrOpeningBagS67 => true
  | _ => false

/-- Section 52 (theft/misappropriation/destruction by postal officer: 7 years / 84 months)
strictly outranks every other offence under the Post Office Act (all others ≤ 24 months). -/
theorem post_s52_strictly_highest_prison_term (o : PostOffence)
    (hne : o ≠ .officerTheftOrDestructionS52) :
    (postPenalty o).prisonMonths < (postPenalty .officerTheftOrDestructionS52).prisonMonths := by
  cases o with
  | officerTheftOrDestructionS52 => exact absurd rfl hne
  | privilegeBreachFirstS58_1 _ => exact (by decide +kernel : 0 < 84)
  | forbiddenCarrierFirstS59_1 _ => exact (by decide +kernel : 0 < 84)
  | shipDetentionBeforeDemandS66_1 _ => exact (by decide +kernel : 0 < 84)
  | shipDetentionAfterDemandS66_2 _ => exact (by decide +kernel : 0 < 84)
  | _ => decide +kernel

/-- Detaining letters on board after demand (s. 66(2)) carries exactly double the per-article
fine ceiling of detention before demand (s. 66(1)). -/
theorem post_s66_after_demand_double_before (articles : Nat) :
    postShipDetentionAfterDemandCap articles = 2 * postShipDetentionBeforeDemandCap articles := by
  dsimp only [postShipDetentionAfterDemandCap, postShipDetentionBeforeDemandCap]
  rw [← z_mul_assoc 2 50 articles]

/-- Statutory crossover anomaly in ss. 58 & 59: first-offence fine is Rs. 50 per letter,
while subsequent-conviction fine is capped at a flat Rs. 500. Thus for `11` or more letters
the first-conviction ceiling strictly exceeds the subsequent-conviction ceiling. -/
theorem post_s58_s59_first_exceeds_repeat_above_ten_letters {letters : Nat}
    (h : 11 ≤ letters) :
    (postPenalty .privilegeBreachRepeatS58_2).fineMax = some 500 ∧
    500 < postPerLetterFirstOffenceCap letters := by
  refine ⟨rfl, ?_⟩
  have hmul : 50 * 11 ≤ 50 * letters := Nat.mul_le_mul_left 50 h
  exact Nat.lt_of_lt_of_le (by decide +kernel : 500 < 50 * 11) hmul

/-- Highlights the s. 72 sanction split (s. 54(a)–(b), ss. 58(1)/59(1), and s. 66(1)–(2)
require sanction; s. 54(c) and s. 52 do not), unlimited-fine `fineMax = none`, s. 50 withdrawal
notice, and s. 70 abetment parity. -/
theorem post_sanction_withdrawal_and_abetment_checks (o : PostOffence) :
    postAbetOrAttemptPenalty o = postPenalty o ∧
    postRequiresSection72Sanction .officerFraudOfficialMarksS54ab = true ∧
    postRequiresSection72Sanction .officerExcessPostageS54c = false ∧
    postRequiresSection72Sanction .officerTheftOrDestructionS52 = false ∧
    postRequiresSection72Sanction (.privilegeBreachFirstS58_1 1) = true ∧
    postRequiresSection72Sanction (.forbiddenCarrierFirstS59_1 1) = true ∧
    postRequiresSection72Sanction (.shipDetentionBeforeDemandS66_1 1) = true ∧
    postRequiresSection72Sanction (.shipDetentionAfterDemandS66_2 1) = true ∧
    (postPenalty .officerTheftOrDestructionS52).fineMax = none ∧
    postWithdrawalLawful false 3 3 = false ∧
    postWithdrawalLawful false 3 4 = true ∧
    postWithdrawalLawful true 3 3 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Statutes.HighwaysPortsAndPostal
