import Statutes.Source

/-! # Federal university, institute and academy charters, Part C (N–P): governance registry

Twenty federal charters, from the National Institute of Health to the Pakistan Institute
for Parliamentary Services, each read against the official PDF in `src-data/pdfs/`.
Every charter entry sits directly below the `StatutoryText` quotations that carry its
numbers, and every quotation is checked verbatim against the cited page.

1. National Institute of Health (Re-organization) Act, 2021
2. National Institute of Oceanography Act, 2007
3. National Institute of Technology Act, 2025
4. National Metrology Institute of Pakistan Act, 2022
5. National School of Public Policy Ordinance, 2002
6. National Skills University Islamabad Act, 2018
7. National Textile University Ordinance, 2002
8. National University of Computer and Emerging Sciences Ordinance, 2000
9. National University of Medical Sciences Act, 2015
10. National University of Modern Languages Ordinance, 2000
11. National University of Pakistan Act, 2023
12. National University of Sciences and Technology Act, 1997
13. National University of Technology Act, 2018
14. NFC Institute of Engineering and Technology Multan Act, 2012
15. Nippon Institute of Advanced Sciences Act, 2026
16. PAF Air War College Institute Act, 2021
17. Pakistan Academy of Letters' Act, 2013
18. Pakistan College of Physicians and Surgeons Ordinance, 1962
19. Pakistan Global Institute Act, 2023
20. Pakistan Institute for Parliamentary Services Act, 2008

## Encoding conventions

* **Which bodies are listed.** The registry models the primary statutory governing
  tiers only: apex, executive, academic (including faculty, studies and research
  boards), selection, finance and planning, and discipline bodies. Within those tiers a
  body is listed when the charter, including any First Statutes in its Schedule, fixes
  that body's quorum, or expressly hands its procedure to rules, regulations or another
  body. Bodies the charter merely constitutes, with no procedural rule of their own, are
  left out (for example the Executive Committees of NTU, NUML and NUST, the NUMS
  Syndicate, the CPSP Executive Committee and the NMIP Technical Advisory Committee).
  The NMIP Executive Committee of the Board (s. 11) is listed as `delegated`, because
  s. 24(2)(d) leaves "the conduct of business at the meetings of the Board and, the
  Executive Committee" to regulations.
  Auxiliary nominating bodies lie outside the modelled tiers and are not listed, even
  where a charter expressly leaves their procedure to statutes (for example NFC-IET
  s. 24(6) and PAF-AWCI s. 24(6) on Representation Committees). That covers
  Representation Committees and Vice-Chancellor or Rector Search Committees. The one
  exception is the NIH Search and Nomination Committee, which nominates the NIH Board
  and has a quorum fixed by s. 5(4). The registry therefore claims completeness only
  for the tiers named here.
* `vcOrRectorTitle` is the chief executive's title as the charter uses it.
* `vcTermYears = none` when the charter states no term or leaves it to the appointing
  authority ("on such terms and conditions as may be prescribed", "during the pleasure
  of the Board").
* `vcMaxTerms = some k` only when the charter itself caps the number of terms. A plain
  "renewable" or "eligible for re-appointment" gives `none`. `vcTermYears × vcMaxTerms`
  (`vcMaxServiceYears`) is an outer bound on service, not a guaranteed tenure. Two
  entries need care:
  - NMIP s. 12(1) gives a fixed four-year initial term, "extendable further, upon the
    recommendations of the Board, for a period not exceeding four years". The
    extension is discretionary and may be shorter than four years, so `vcMaxTerms = 2`
    encodes an eight-year outer bound. It is not a mandatory second four-year term.
  - NIH s. 10(1) designates the Chief Executive Officer from among the Executive
    Directors. The four-year term with one further term (s. 10A(5), (7)) belongs to the
    underlying Executive Director appointment. Being designated CEO part-way through
    an Executive Director's term does not start a fresh four-year CEO term.
* `vcAgeLimit` is an age at which the chief executive must leave office. A general staff
  retirement age is not recorded here.
* `fraction num den roundUp`: every fractional quorum in this registry has
  `roundUp = true`, so `minQuorum` is the least head-count that reaches the fraction
  (`all_fraction_quorums_round_up`, `registry_fraction_quorums_least`). This matches
  `FederalUniversitiesA`, `B` and `D`. The charters get there in three ways:
  - an express "a fraction being counted as one" (every fractional body not listed
    below; NUP's Finance and Planning Committee says "a fraction shall be rounded and
    counted as one");
  - an express "not less than fifty per cent" ("percent" in some charters; the
    NUST-pattern Boards of Governors of NUST, NUML, NTU and NUTECH);
  - the plain reading of a bare fraction with no rounding words. The PIPS Board's quorum
    is "One-third of the total membership" (s. 9(3), p. 8). The NUTECH Academic
    Council's is "one half of the total number of members" (s. 21(5), pp. 19–20). Both
    omit "a fraction being counted as one", but a quorum of a fraction requires at least
    that fraction. So the 22-seat PIPS Board (s. 6(1)) needs 8, because 7 < 22/3, and a
    25-member NUTECH Academic Council needs 13, because 12 < 25/2
    (`bare_fraction_quorums`).
  `roundUp = false` (integer part) remains in the type for comparison
  (`roundDown_le_roundUp`, `roundUp_le_roundDown_succ`) but no listed body uses it.
* `delegated`: the charter fixes no quorum for the body. Either it expressly leaves the
  body's procedure to rules, regulations or another body, or it is silent.
* **`minQuorum` is a numeric head-count floor.** Reaching it is necessary for a quorum.
  It is not always sufficient, because three charters add composition qualifiers:
  - NIH s. 5(4) (p. 6): the Search and Nomination Committee needs "five members of
    which at least three are members appointed under clause (d) to (g)";
  - NMIP s. 10(3) (p. 12): the Board needs "Eight members of the Board including
    Chairman or Vice-Chairman";
  - NUP First Statutes para. 5(3) (p. 38): the Selection Board needs "Six members
    including at least one expert".
  `nihSearchQuorate`, `nmipBoardQuorate` and `nupSelectionQuorate` state these rules
  exactly. Each implies the head-count floor, and a witness for each reaches the floor
  yet fails the rule. The Selection Boards of NIT (para. 6(5)), FAST-NUCES (para. 8(5)),
  NSU (para. 8(4)) and NUP (para. 5(4)) also bar a member who is a candidate (NUP adds a
  candidate's family member) from the proceedings. A recused member does not count
  towards the head-count for that selection.
* `minMeetingsPerYear` counts only an express minimum: "at least twice in a calendar
  year" ↦ 2, "at least once in each quarter" or "once every three months" ↦ 4, "at
  least one meeting every four months in a year" ↦ 3.
* `noticeDays = some 10` means "not less than ten clear days' notice" of a *special*
  meeting of a Board of Governors. It is the only notice rule in the registry and says
  nothing about notice of ordinary meetings. Some special procedures are not modelled,
  for example CPSP s. 10(1)–(3). Under it, the Council may expel a Fellow only by a
  resolution of "not less than two-thirds of the total number of members" (14 of 20,
  `cpsp_expulsion_votes`), or unanimously (20 of 20) for any other reason. The meeting
  must be called for the purpose, and the Fellow is given notice with a statement of
  charges. The College's annual meeting (s. 16(1)) is likewise not modelled.
* `memberTermYears` is the ordinary term of the body's continuing non-ex-officio
  (appointed, nominated or elected) members. It ignores these seat-specific and
  transitional variations:
  - NIH s. 6(3) gives three years only to Board members under clauses (c)–(h), not to
    the clause (i) nominee of the Prime Minister;
  - NIH s. 5(3) gives three years only to Search Committee members under (f)/(g), and
    then "unless otherwise directed by the Prime Minister";
  - NSU First Statute para. 8(2) gives two years only to Selection Board members under
    clauses (b) and (e);
  - the first (or first restructured) Board or Senate of NIT, NSU, NUMS, NFC-IET, NIAS,
    PAF-AWCI and PGI retires by lot in one-, two- and three-year cohorts;
  - PAL s. 4(3) ends a non-ex-officio Board member's term on "attaining the age of
    sixty-five years or the expiry of the term, whichever is earlier".
* `hasCastingVote` is a body-level flag. It is `true` when the charter gives a casting
  vote in that body to someone, and it does not record who holds it. PIPS s. 9(5) gives
  it to "the President" by title. Section 9(4) lets the Vice-President preside in the
  President's absence, but the casting vote is not given to the Vice-President. NMIP
  s. 10(4) gives it to "the Chairman or the Vice-Chairman presiding the meeting", and
  not to any other member who presides with the Chairman's authority under s. 10(5).

The division behind `minQuorum` is defined here by repeated subtraction, because the
`Nat` division lemmas in `Init` depend on `propext`. Every theorem in this module is
checked by the kernel with no axioms. -/

namespace Statutes.FederalUniversitiesC

/-! ## Types -/

/-- How a charter fixes the quorum of a body. -/
inductive UniQuorum where
  /-- A fixed head-count ("the quorum shall be five members"). -/
  | fixedCount (n : Nat)
  /-- `num/den` of the total membership; `roundUp` when the quorum must reach the
  fraction ("a fraction being counted as one", "not less than", or a bare fraction read
  plainly). Every listed body uses `roundUp = true`. -/
  | fraction (num den : Nat) (roundUp : Bool)
  /-- More than half of the total membership. -/
  | strictMajority
  /-- The charter fixes no quorum and leaves procedure to rules or to another body. -/
  | delegated
  deriving Repr, DecidableEq

/-- Procedural rules a charter fixes for one of its bodies. `quorum` records only the
numeric head-count rule. Composition qualifiers (NIH s. 5(4), NMIP s. 10(3), NUP First
Statutes para. 5(3)) and candidate-recusal bars are stated separately (see the module
header). `memberTermYears` is the ordinary term of continuing non-ex-officio members.
`hasCastingVote` says whether a casting vote exists in the body, not who holds it. -/
structure UniBodyGov where
  bodyName           : String
  quorum             : UniQuorum
  minMeetingsPerYear : Option Nat
  noticeDays         : Option Nat
  memberTermYears    : Option Nat
  hasCastingVote     : Bool
  deriving Repr

/-- Governance profile of one charter: its chief executive and its bodies. -/
structure UniversityCharter where
  shortName       : String
  act             : String
  vcOrRectorTitle : String
  vcTermYears     : Option Nat
  vcMaxTerms      : Option Nat
  vcAgeLimit      : Option Nat
  governingBodies : List UniBodyGov
  deriving Repr

/-! ## Exact, axiom-free quorum arithmetic -/

/-- Floor division by repeated subtraction; `fuel` bounds the number of steps. -/
def divSteps (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if d ≤ a then divSteps d fuel (a - d) + 1 else 0

/-- `⌊a / d⌋` for `0 < d` (fuel `a` always suffices). -/
def floorDiv (a d : Nat) : Nat := divSteps d a a

/-- `⌈a / d⌉` for `0 < d`. -/
def ceilDiv (a d : Nat) : Nat := floorDiv (a + (d - 1)) d

theorem divSteps_mul_le (d : Nat) : ∀ fuel a, d * divSteps d fuel a ≤ a := by
  intro fuel
  induction fuel with
  | zero => intro a; exact Nat.zero_le a
  | succ fuel ih =>
    intro a
    change d * (if d ≤ a then divSteps d fuel (a - d) + 1 else 0) ≤ a
    by_cases h : d ≤ a
    · rw [if_pos h, Nat.mul_succ]
      have h1 : d * divSteps d fuel (a - d) + d ≤ a - d + d :=
        Nat.add_le_add_right (ih (a - d)) d
      rw [z_sub_add_cancel h] at h1
      exact h1
    · rw [if_neg h]; exact Nat.zero_le a

theorem lt_mul_divSteps_succ {d : Nat} (hd : 0 < d) :
    ∀ fuel a, a ≤ fuel → a < d * (divSteps d fuel a + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a ha
    have h0 : a = 0 := Nat.le_antisymm ha (Nat.zero_le a)
    rw [h0]
    change 0 < d * (0 + 1)
    rw [Nat.zero_add, Nat.mul_one]
    exact hd
  | succ fuel ih =>
    intro a ha
    change a < d * ((if d ≤ a then divSteps d fuel (a - d) + 1 else 0) + 1)
    by_cases h : d ≤ a
    · rw [if_pos h]
      have h1 : a - d + d ≤ fuel + d := by
        rw [z_sub_add_cancel h]
        exact Nat.le_trans ha (Nat.add_le_add_left hd fuel)
      have h2 : a - d + d < d * (divSteps d fuel (a - d) + 1) + d :=
        Nat.add_lt_add_right (ih (a - d) (z_le_of_add_le_add_right h1)) d
      rw [z_sub_add_cancel h, ← Nat.mul_succ] at h2
      exact h2
    · rw [if_neg h, Nat.zero_add, Nat.mul_one]
      exact Nat.lt_of_not_le h

theorem divSteps_le_of_lt (d : Nat) :
    ∀ fuel a t, a < d * (t + 1) → divSteps d fuel a ≤ t := by
  intro fuel
  induction fuel with
  | zero => intro a t _; exact Nat.zero_le t
  | succ fuel ih =>
    intro a t ha
    change (if d ≤ a then divSteps d fuel (a - d) + 1 else 0) ≤ t
    by_cases h : d ≤ a
    · rw [if_pos h]
      cases t with
      | zero =>
        rw [Nat.zero_add, Nat.mul_one] at ha
        exact absurd (Nat.lt_of_le_of_lt h ha) (Nat.lt_irrefl d)
      | succ t =>
        have h1 : a - d + d < d * (t + 1) + d := by
          rw [z_sub_add_cancel h, ← Nat.mul_succ]
          exact ha
        exact Nat.succ_le_succ (ih (a - d) t (Nat.lt_of_add_lt_add_right h1))
    · rw [if_neg h]; exact Nat.zero_le t

/-- `floorDiv a d` is the exact floor: `d * q ≤ a < d * (q + 1)`. -/
theorem floorDiv_spec {a d : Nat} (hd : 0 < d) :
    d * floorDiv a d ≤ a ∧ a < d * (floorDiv a d + 1) :=
  ⟨divSteps_mul_le d a a, lt_mul_divSteps_succ hd a a (Nat.le_refl a)⟩

theorem floorDiv_le_of_lt {a d t : Nat} (h : a < d * (t + 1)) : floorDiv a d ≤ t :=
  divSteps_le_of_lt d a a t h

/-- `ceilDiv a d` reaches `a`: `a ≤ d * ⌈a/d⌉`. -/
theorem le_mul_ceilDiv {a d : Nat} (hd : 0 < d) : a ≤ d * ceilDiv a d := by
  have h1 : a + (d - 1) < d * (floorDiv (a + (d - 1)) d + 1) := (floorDiv_spec hd).2
  have h2 : a + (d - 1) + 1 ≤ d * floorDiv (a + (d - 1)) d + d := h1
  rw [Nat.add_assoc, z_sub_add_cancel hd] at h2
  exact z_le_of_add_le_add_right h2

/-- `ceilDiv a d` is the least such count. -/
theorem ceilDiv_le_of_le_mul {a d t : Nat} (hd : 0 < d) (h : a ≤ d * t) : ceilDiv a d ≤ t := by
  apply floorDiv_le_of_lt
  have h1 : a + (d - 1) < a + d := Nat.add_lt_add_left (Nat.sub_lt hd (Nat.succ_pos 0)) a
  rw [Nat.mul_succ]
  exact Nat.lt_of_lt_of_le h1 (Nat.add_le_add_right h d)

theorem floorDiv_le_ceilDiv {a d : Nat} (hd : 0 < d) : floorDiv a d ≤ ceilDiv a d := by
  apply floorDiv_le_of_lt
  rw [Nat.mul_succ]
  exact Nat.lt_of_le_of_lt (le_mul_ceilDiv hd) (Nat.lt_add_of_pos_right hd)

theorem ceilDiv_le_floorDiv_succ {a d : Nat} (hd : 0 < d) : ceilDiv a d ≤ floorDiv a d + 1 :=
  ceilDiv_le_of_le_mul hd (Nat.le_of_lt (floorDiv_spec hd).2)

/-- Cancelling a positive factor from both sides of `≤`. -/
theorem le_of_mul_le_mul {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hge => exact hge
  | inl hlt =>
    have h1 : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hlt
    have h2 : k * b + k ≤ k * b := Nat.le_trans h1 h
    have h3 : k + k * b ≤ 0 + k * b := by
      rw [Nat.zero_add, Nat.add_comm]
      exact h2
    exact absurd (Nat.lt_of_lt_of_le hk (z_le_of_add_le_add_right h3)) (Nat.lt_irrefl 0)

/-- Subtracting more leaves less: `a ≤ b → c - b ≤ c - a`. -/
theorem sub_le_sub_left_of_le {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ?_ ih
    rw [Nat.sub_succ]
    exact Nat.pred_le _

/-! ## Quorum and tenure functions -/

/-- The numeric head-count floor of a body with `total` members: the least number of
members present that satisfies the charter's head-count or fractional rule, or `none`
when the charter fixes no rule (or `den = 0`). Reaching it is necessary but not always
sufficient. Where a charter adds a composition qualifier (NIH s. 5(4), NMIP s. 10(3), NUP
First Statutes para. 5(3)), the exact rule is `nihSearchQuorate`, `nmipBoardQuorate` or
`nupSelectionQuorate`. -/
def minQuorum : UniQuorum → Nat → Option Nat
  | .fixedCount n, _ => some n
  | .fraction _ 0 _, _ => none
  | .fraction num (den + 1) up, total =>
      some (if up then ceilDiv (num * total) (den + 1) else floorDiv (num * total) (den + 1))
  | .strictMajority, total => some (floorDiv total 2 + 1)
  | .delegated, _ => none

/-- Outer bound on total service that the charter itself permits: term × maximum number
of terms. For NMIP this is the four-year term plus the discretionary extension "not
exceeding four years" (s. 12(1)). For NIH it bounds the underlying Executive Director
appointment (s. 10A(5), (7)), not a separate CEO term. -/
def vcMaxServiceYears (u : UniversityCharter) : Option Nat :=
  match u.vcTermYears, u.vcMaxTerms with
  | some t, some k => some (t * k)
  | _, _ => none

/-- Parameter sanity: counts and numerators positive, fractions at most one. -/
def UniQuorum.wellFormed : UniQuorum → Bool
  | .fixedCount n => decide (0 < n)
  | .fraction num den _ => decide (0 < num) && decide (num ≤ den)
  | .strictMajority => true
  | .delegated => true

/-- Propositional form of `wellFormed`. -/
def UniQuorum.Positive : UniQuorum → Prop
  | .fixedCount n => 0 < n
  | .fraction num den _ => 0 < num ∧ num ≤ den
  | .strictMajority => True
  | .delegated => True

/-- A check on an optional number that passes when the charter states none. -/
def optAll (p : Nat → Bool) : Option Nat → Bool
  | some n => p n
  | none => true

private def mkBody (name : String) (q : UniQuorum) (meetings notice term : Option Nat)
    (casting : Bool) : UniBodyGov :=
  { bodyName := name, quorum := q, minMeetingsPerYear := meetings, noticeDays := notice,
    memberTermYears := term, hasCastingVote := casting }

/-! ## Primary-source PDFs -/


private def nihPdf : String := "pdfs/administrator3b7f2bba109d46d7052325c494e06342-eb208e5376c7.pdf"
private def nioPdf : String := "pdfs/administrator081de61b296b9f0490756691d9503ea3-171ec8328c60.pdf"
private def nitPdf : String := "pdfs/administrator7770a9bdf8752f81930ffae4f34410dd-1e7e97433ff8.pdf"
private def nmipPdf : String := "pdfs/administrator07767182eaff05aa8d5b818cf6098a9b-0059b6cdae2b.pdf"
private def nsppPdf : String := "pdfs/administrator5b55c7397b38e1f86838d61b74812291-0a9214711dae.pdf"
private def nsuPdf : String := "pdfs/administrator8e10ffad0169e140a5e41772d8e64f6d-6fb2778305d0.pdf"
private def ntuPdf : String := "pdfs/administratorafa4fdd36c8c056983862bafa7068bb2-1fba59025914.pdf"
private def nucesPdf : String := "pdfs/administratordbbced85c2a2e033ef5ef0acced5dc89-6bbe7b162f3f.pdf"
private def numsPdf : String := "pdfs/administratorc9d97addff65a022f97e6d6e877effce-0ecbddf94d24.pdf"
private def numlPdf : String := "pdfs/administratore0767bf00fe62670dafafbc1e7ee3988-744dbe851428.pdf"
private def nupPdf : String := "pdfs/administrator6ad4f6211603261b8467f4bf8031ed3a-cadf588249a7.pdf"
private def nustPdf : String := "pdfs/administrator0bccf28cf90c91727c2b375f467cb148-a3a77a3628ad.pdf"
private def nutechPdf : String := "pdfs/administratorade6c01c546b28f8fb110346b3d59905-c8f3b75092ce.pdf"
private def nfcPdf : String := "pdfs/administrator275d810bafa9a4c7a4447490e951612d-596b5cb9423f.pdf"
private def niasPdf : String := "pdfs/administratorbd29a0c74895412eb54fbc9bff81b02a-5ca5020517d1.pdf"
private def pafPdf : String := "pdfs/administrator619dc59abe31af578ae0d2f183e9db68-81fdeff806bb.pdf"
private def palPdf : String := "pdfs/administratorb5d621089cd3b9f89bd243da38df4ee3-128a9bab0169.pdf"
private def cpspPdf : String := "pdfs/administratorc4cb3a510a896318665eec27e013c4b5-0dc4a1e80a3e.pdf"
private def pgiPdf : String := "pdfs/administrator720c75ded23e5d54c4a537a39b5c9ddc-0c3314ad86f7.pdf"
private def pipsPdf : String := "pdfs/administrator7eda4e3803d79be7ba8328daf1fbe9fc-a99d02885486.pdf"

/-! ## 1. National Institute of Health (Re-organization) Act, 2021 -/

def nihBoardSizeText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 6(2)"
    pdfFile := nihPdf
    pdfPage := 6
    verbatim := "The Board shall comprise of the following nine members" }

def nihBoardTermText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 6(3)"
    pdfFile := nihPdf
    pdfPage := 7
    verbatim := "the members shall hold office for a period of three years and be eligible for re-appointment for one further term." }

def nihBoardMeetingsText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 9(2), (3), (5)"
    pdfFile := nihPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least once every three months. | To constitute a quorum at a meeting of the Board not less than five members shall be present. | All matters shall be decided at a meeting of the Board by a majority of the members present and voting, and, in the case of equality of votes, the Chair shall have a casting vote." }

def nihSearchCommitteeText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 5(3), (4)"
    pdfFile := nihPdf
    pdfPage := 6
    verbatim := "A member nominated under sub-section (f) or (g) shall, unless otherwise directed by the Prime Minister, hold office for a period of three years | A quorum for a meeting of the Committee shall be five members of which at least three are members appointed under clause (d) to (g) of sub-section (1)." }

def nihCeoText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 10(1)"
    pdfFile := nihPdf
    pdfPage := 10
    verbatim := "The Board shall select and recommend to the Federal Government for appointment an Executive Director of any of the institutes or centers as the Chief Executive Officer." }

def nihExecutiveDirectorText : StatutoryText :=
  { act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    citation := "Section 10A(5), (7)"
    pdfFile := nihPdf
    pdfPage := 11
    verbatim := "the term of an Executive Director shall be four years. | The Board may recommend to the Federal Government reappointment an Executive Director for one further term on the expiry of their first term based on their performance." }

/-- The Chief Executive Officer is an Executive Director designated under s. 10(1). The
term recorded, four years with re-appointment "for one further term" (s. 10A(5), (7)),
governs that underlying Executive Director appointment. The resulting eight-year cap
therefore runs from the Executive Director's appointment, and designating a serving
Executive Director as CEO does not start a fresh four-year term.

The Board has nine members and a quorum of five (s. 9(3)). Its three-year member term
(s. 6(3)) covers the clause (c)–(h) members, not the clause (i) Prime Minister's
nominee. The Search and Nomination Committee's quorum of five must include at least
three of its clause (d)–(g) members (s. 5(4)). The registry encodes only that
head-count, and `nihSearchQuorate` states the full rule. Its three-year term (s. 5(3))
covers only the (f)/(g) nominees, "unless otherwise directed by the Prime Minister". -/
def nih : UniversityCharter :=
  { shortName := "NIH"
    act := "National Institute of Health (Re-organization) Act, 2021 (XIII of 2021)"
    vcOrRectorTitle := "Chief Executive Officer (an Executive Director)"
    vcTermYears := some 4, vcMaxTerms := some 2, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fixedCount 5) (some 4) none (some 3) true,
        mkBody "Search and Nomination Committee" (.fixedCount 5) none none (some 3) false ] }

/-! ## 2. National Institute of Oceanography Act, 2007 -/

def nioBoardTermText : StatutoryText :=
  { act := "National Institute of Oceanography Act, 2007 (III of 2007)"
    citation := "Section 9(1)"
    pdfFile := nioPdf
    pdfPage := 6
    verbatim := "a member, other than an ex-officio members, shall hold office for a period of three years from the date of his" }

def nioBoardMeetingsText : StatutoryText :=
  { act := "National Institute of Oceanography Act, 2007 (III of 2007)"
    citation := "Section 10(2), (3)"
    pdfFile := nioPdf
    pdfPage := 7
    verbatim := "Provided that at least two meetings shall be held every year. | Nine members shall constitute the quorum of a meeting of the Board." }

def nioDirectorGeneralText : StatutoryText :=
  { act := "National Institute of Oceanography Act, 2007 (III of 2007)"
    citation := "Section 11(1), (2)"
    pdfFile := nioPdf
    pdfPage := 7
    verbatim := "shall appoint an eminent scientist or engineer having at least ten years relevant experience preferably holding a degree of Ph.D. as the Director General on such terms and conditions as may be prescribed. | may extend the tenure of the Director General for such period as may be specified by it or convert it into permanent appointment." }

/-- The Director General is appointed "on such terms and conditions as may be prescribed",
and the Government may extend the tenure or make it permanent (s. 11), so the Act fixes
no term. Nominated Board members serve three years and may be re-nominated. -/
def nio : UniversityCharter :=
  { shortName := "NIO"
    act := "National Institute of Oceanography Act, 2007 (III of 2007)"
    vcOrRectorTitle := "Director General"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fixedCount 9) (some 2) none (some 3) false ] }

/-! ## 3. National Institute of Technology Act, 2025 -/

def nitVcText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Section 13(4)"
    pdfFile := nitPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable term of four years on terms and conditions prescribed by statutes. The term of an incumbent Vice-Chancellor shall be renewed once by the Chancellor on receipt of a resolution of the Board, excluding the Vice-Chancellor, in support of such renewal" }

def nitBoardTermText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Section 23(4)"
    pdfFile := nitPdf
    pdfPage := 20
    verbatim := "The members of the Board, other than ex-officio members, shall hold office for a term three years." }

def nitBoardText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Section 23(5), (9), (10)"
    pdfFile := nitPdf
    pdfPage := 21
    verbatim := "The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board, shall be two-third of its membership, a fraction being counted as one." }

def nitSyndicateText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Section 26(2), (4), (5)"
    pdfFile := nitPdf
    pdfPage := 23
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for a term of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of its members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def nitAcademicCouncilText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Section 28(3)–(5)"
    pdfFile := nitPdf
    pdfPage := 25
    verbatim := "Members of the Academic Council shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def nitBoardOfFacultyText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 2(2), (3)"
    pdfFile := nitPdf
    pdfPage := 33
    verbatim := "The members mentioned in clauses (c) and (d) of sub-section (1) shall hold office for three years. (3) The quorum for meeting of the Board of a Faculty shall be one-half of the total number of members, fraction being counted as one." }

def nitBoardOfStudiesText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 4(3), (4)"
    pdfFile := nitPdf
    pdfPage := 34
    verbatim := "The term of office of members of the Board of Studies, other than ex-officio members, shall be three years. (4) The quorum for a meeting of the Board of Studies shall be half of the total number of members, a fraction being counted as one." }

def nitAdvancedStudiesText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 5(2), (3)"
    pdfFile := nitPdf
    pdfPage := 35
    verbatim := "The term of office of the members of the board of advanced studies and research, other than ex-officio members, shall be three years. (3) The quorum for a meeting of the board of advanced studies and research shall be half of the total number of members, a fraction being counted as one." }

def nitSelectionBoardText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 6(3), (4)"
    pdfFile := nitPdf
    pdfPage := 36
    verbatim := "The members of the Selection Board other than ex-officio members, shall hold office for three years. (4) The quorum for a meeting of the Selection Board shall be five members." }

def nitFinancePlanningText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 8(3), (4)"
    pdfFile := nitPdf
    pdfPage := 37
    verbatim := "The quorum for a meeting of the Finance and Planning Committee shall be five members. (4) The term of office of the members other than ex-officio members shall be three years." }

def nitAcademicPlanningText : StatutoryText :=
  { act := "National Institute of Technology Act, 2025 (VI of 2025)"
    citation := "Schedule (First Statutes), para. 10(2), (3)"
    pdfFile := nitPdf
    pdfPage := 38
    verbatim := "The term of office of the members excluding ex-officio members, shall be three years. (3) The quorum for the meetings of the Committee shall be five." }

/-- The Vice-Chancellor's four-year term "shall be renewed once" (s. 13(4)), so the Act
caps service at two terms. Section 23(4) reads "for a term three years" (sic). -/
def nit : UniversityCharter :=
  { shortName := "NIT"
    act := "National Institute of Technology Act, 2025 (VI of 2025)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := some 2, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Board of Faculty" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Board of Studies" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Board of Advanced Studies and Research" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Selection Board" (.fixedCount 5) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 5) none none (some 3) false,
        mkBody "Academic Planning and Development Committee" (.fixedCount 5) none none (some 3) false ] }

/-! ## 4. National Metrology Institute of Pakistan Act, 2022 -/

def nmipBoardTermText : StatutoryText :=
  { act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    citation := "Sections 9(1) and 10(2)"
    pdfFile := nmipPdf
    pdfPage := 11
    verbatim := "a member, other than ex-officio member, shall hold office for a period of three years from the date of his appointment | Provided that not less than two meetings shall be held in a year." }

def nmipBoardQuorumText : StatutoryText :=
  { act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    citation := "Section 10(3)–(5)"
    pdfFile := nmipPdf
    pdfPage := 12
    verbatim := "Eight members of the Board including Chairman or Vice-Chairman shall constitute the quorum of the Board. | The decisions of the Board shall be expressed in terms of opinion of the majority of the members present in a meeting and in the event of equality, the Chairman or the Vice-Chairman presiding the meeting shall have a casting vote. | Each meeting of the Board shall be presided over by the Chairman or, in his absence, by Vice-Chairman or any other member so authorized by the Chairman." }

def nmipExecutiveCommitteeText : StatutoryText :=
  { act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    citation := "Section 11(1)"
    pdfFile := nmipPdf
    pdfPage := 12
    verbatim := "the Executive Committee shall take decisions on behalf of the Board subject to ratification by the Board at its meeting immediately following the meeting of the Executive Committee, unless otherwise authorized by the Board." }

def nmipRegulationsText : StatutoryText :=
  { act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    citation := "Section 24(2)(d)"
    pdfFile := nmipPdf
    pdfPage := 16
    verbatim := "the conduct of business at the meetings of the Board and, the Executive Committee;" }

def nmipDirectorGeneralText : StatutoryText :=
  { act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    citation := "Section 12(1)"
    pdfFile := nmipPdf
    pdfPage := 12
    verbatim := "shall appoint a Director-General from amongst the persons fulfilling the requirements of sub-section (2), for a term of four years extendable further, upon the recommendations of the Board, for a period not exceeding four years, on conditions as may be prescribed." }

/-- The Director-General has a fixed four-year initial term, "extendable further, upon
the recommendations of the Board, for a period not exceeding four years" (s. 12(1)). The
extension is discretionary and may be shorter than four years. `vcMaxTerms = 2` encodes
an eight-year outer bound, not a mandatory second four-year term.

The Board's quorum of eight must include the Chairman or Vice-Chairman (s. 10(3)). The
registry encodes only that head-count, and `nmipBoardQuorate` states the full rule. The
casting vote belongs to "the Chairman or the Vice-Chairman presiding the meeting"
(s. 10(4)), not to another member authorised to preside under s. 10(5).

The Executive Committee of the Board (s. 11) decides on the Board's behalf, subject to
ratification. The Act fixes no quorum for it and leaves "the conduct of business at the
meetings of the Board and, the Executive Committee" to regulations (s. 24(2)(d)), so it
is listed as `delegated`. Its members are the Director-General, a Division officer and
two senior scientists (s. 11(2)). No term is stated for them. -/
def nmip : UniversityCharter :=
  { shortName := "NMIP"
    act := "National Metrology Institute of Pakistan Act, 2022 (XIX of 2022)"
    vcOrRectorTitle := "Director-General"
    vcTermYears := some 4, vcMaxTerms := some 2, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fixedCount 8) (some 2) none (some 3) true,
        mkBody "Executive Committee" .delegated none none none false ] }

/-! ## 5. National School of Public Policy Ordinance, 2002 -/

def nsppBoardTermText : StatutoryText :=
  { act := "National School of Public Policy Ordinance, 2002 (XCIX of 2002)"
    citation := "Section 5(4)"
    pdfFile := nsppPdf
    pdfPage := 4
    verbatim := "A member, other than an ex-officio member, shall hold office for a term of three years and shall be eligible for re-appointment for one more term of three years." }

def nsppBoardBusinessText : StatutoryText :=
  { act := "National School of Public Policy Ordinance, 2002 (XCIX of 2002)"
    citation := "Section 8(1)"
    pdfFile := nsppPdf
    pdfPage := 5
    verbatim := "The meetings and business of the Board shall be conducted in such manner and in accordance with such procedure as may be prescribed and until these matters are prescribed, as may be determined by the Board." }

def nsppRectorText : StatutoryText :=
  { act := "National School of Public Policy Ordinance, 2002 (XCIX of 2002)"
    citation := "Section 9(2)(a)"
    pdfFile := nsppPdf
    pdfPage := 6
    verbatim := "be appointed for one non-extendable term of four years, provided that the Rector shall cease to hold office on attaining the age of sixty five years or expiry of the term, whichever is earlier;" }

/-- The only charter in this registry with both a single non-extendable term and an age
limit for its chief executive (s. 9(2)(a)). The Board's meetings and business follow
prescribed procedure or, until prescribed, the Board's own determination (s. 8(1)), so
no quorum is fixed by the Ordinance. -/
def nspp : UniversityCharter :=
  { shortName := "NSPP"
    act := "National School of Public Policy Ordinance, 2002 (XCIX of 2002)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := some 1, vcAgeLimit := some 65
    governingBodies :=
      [ mkBody "Board of Governors" .delegated none none (some 3) false ] }

/-! ## 6. National Skills University Islamabad Act, 2018 -/

def nsuVcText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Section 12(3)"
    pdfFile := nsuPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a tenure of four years on terms and conditions prescribed by Statues. The incumbent Vice-Chancellor shall not be allowed any extension in his tenure but subject to eligibility he may again compete for the seat of Vice-Chancellor in accordance with the procedure prescribed." }

def nsuSenateText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Section 17(3), (4), (7), (8)"
    pdfFile := nsuPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-third of its membership, a fraction being counted as one." }

def nsuSyndicateText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Section 20(2)–(4)"
    pdfFile := nsuPdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other then ex-officio members, shall hold office for a period of three years. (3) The quorum for a meeting of the Syndicate shall be two-third of the total number of members, a fraction being counted as one. (4) The Syndicate shall meet at least once in each quarter of the year." }

def nsuAcademicCouncilText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Section 22(3)–(5)"
    pdfFile := nsuPdf
    pdfPage := 20
    verbatim := "Members of Academic Council shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meeting of the Academic Council shall be one-half on the total number of members, a fraction being counted as one." }

def nsuBoardOfFacultyText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Schedule (First Statute), para. 3(3), (4)"
    pdfFile := nsuPdf
    pdfPage := 29
    verbatim := "The members mentioned in clauses (c) and (d) of sub-paragraph (2) shall hold offices for two years. (4) The quorum for a meeting of the Board of a Faculty shall be one-half of the total number of members, fraction being counted as one." }

def nsuAdvancedStudiesText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Schedule (First Statute), para. 7(2), (3)"
    pdfFile := nsuPdf
    pdfPage := 31
    verbatim := "The term of office of members of the Advance Studies and Research Board, other than ex-officio members, shall be three years. (3) The quorum for a meeting of the Advanced Studies and Research Board shall be one-half of the total number of members, a fraction being counted as one." }

def nsuSelectionBoardText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Schedule (First Statute), para. 8(2), (3)"
    pdfFile := nsuPdf
    pdfPage := 31
    verbatim := "The members mentioned in clause (b) and (e) of sub-paragraph (1) shall hold office for two years. (3) The quorum of Selection Board shall be five." }

def nsuFinancePlanningText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Schedule (First Statute), para. 10(2)"
    pdfFile := nsuPdf
    pdfPage := 32
    verbatim := "The quorum for a meeting of the Finance and Planning Committee shall be six members." }

def nsuDisciplineText : StatutoryText :=
  { act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    citation := "Schedule (First Statute), para. 12(2), (3)"
    pdfFile := nsuPdf
    pdfPage := 33
    verbatim := "The term of office of the members of the Committee, other than ex-officio members, shall be two years. (3) The quorum for a meeting of the Discipline Committee shall be four members." }

/-- The Vice-Chancellor gets no extension but "may again compete" for the post
(s. 12(3)), so no cap on the number of terms is recorded. The Syndicate's quorum is
two-thirds (s. 20(3)), not the one-half found in every other Syndicate here. -/
def nsu : UniversityCharter :=
  { shortName := "NSU"
    act := "National Skills University Islamabad Act, 2018 (VIII of 2018)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 2 3 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Board of Faculty" (.fraction 1 2 true) none none (some 2) false,
        mkBody "Advanced Studies and Research Board" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Selection Board" (.fixedCount 5) none none (some 2) false,
        mkBody "Finance and Planning Committee" (.fixedCount 6) none none none false,
        mkBody "Discipline Committee" (.fixedCount 4) none none (some 2) false ] }

/-! ## 7. National Textile University Ordinance, 2002 -/

def ntuRectorText : StatutoryText :=
  { act := "National Textile University Ordinance, 2002 (CXXIV of 2002)"
    citation := "Section 9(3)"
    pdfFile := ntuPdf
    pdfPage := 8
    verbatim := "The Rector shall hold the office for a term of four years and shall be eligible for re-appointment for a similar term or such shorter terms as the Board may decide" }

def ntuBoardText : StatutoryText :=
  { act := "National Textile University Ordinance, 2002 (CXXIV of 2002)"
    citation := "Section 12(1)–(3)"
    pdfFile := ntuPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least twice during a year for regular or scheduled meetings and may meet at any other time at which a special meeting thereof may be called by the Chairman of the Board. (2) Not less than ten clear day’s notice of a special meeting shall be given to the members of the Board and the agenda of the meeting shall be restricted to the matters specified in the agenda to be annexed to such notice, (3) The quorum for a meeting of the Board shall not be less than” fifty percent of its members." }

def ntuCouncilOfRegentsText : StatutoryText :=
  { act := "National Textile University Ordinance, 2002 (CXXIV of 2002)"
    citation := "Section 15(3)"
    pdfFile := ntuPdf
    pdfPage := 12
    verbatim := "The business of the Council of Regents shall be regulated by the Board as may be prescribed." }

/-- The Board's quorum "shall not be less than fifty percent of its members"
(s. 12(3)). No general term is fixed for Board members; only the two rotating provincial
nominees have one (two years, s. 11(1)(ix)). The Council of Regents is optional and its
business is "regulated by the Board as may be prescribed" (s. 15(3)). -/
def ntu : UniversityCharter :=
  { shortName := "NTU"
    act := "National Textile University Ordinance, 2002 (CXXIV of 2002)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) none false,
        mkBody "Council of Regents" .delegated none none none false ] }

/-! ## 8. National University of Computer and Emerging Sciences Ordinance, 2000 -/

def nucesRectorText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 11(1)"
    pdfFile := nucesPdf
    pdfPage := 7
    verbatim := "appoint an eminent scholar and an educationist of distinction as Rector for a period of four years and on such terms and conditions as he may determine." }

def nucesTrusteesText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 12(3), (4)"
    pdfFile := nucesPdf
    pdfPage := 8
    verbatim := "Members of Board of Trustees, other than ex-officio members, shall hold office for three years. (4) The quorum for the meeting of the Board of Trustees shall be one half of total number of the members, a fraction being counted as one." }

def nucesTrusteesMeetingsText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 12(6)"
    pdfFile := nucesPdf
    pdfPage := 9
    verbatim := "The Board of Trustees shall meet at least twice in a year on dates to be fixed by the Chairperson." }

def nucesBoardTermText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 14(2)"
    pdfFile := nucesPdf
    pdfPage := 10
    verbatim := "A nominated member of the Board shall hold office for a term of three years and shall be eligible for re-nomination on the expiry of his term" }

def nucesBoardMeetingsText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 16(1), (3)–(5)"
    pdfFile := nucesPdf
    pdfPage := 11
    verbatim := "The Board shall meet at least twice in a year on dates to be fixed by the Rector. | In the case of a special meeting not less than ten clear days' notice shall be given to the members of the Board and the agenda of the meeting shall be restricted to the matter for which the special meeting is called. (4) The quorum for a meeting of the Board shall be one half of its members, a fraction being counted as one. (5) The decisions of the Board shall be expressed in terms of the views of the majority of the members present and voting and, if the members are equally divided, the Chairperson of the Board shall have, and exercise, a casting vote." }

def nucesAcademicCouncilText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Section 19(2), (3)"
    pdfFile := nucesPdf
    pdfPage := 12
    verbatim := "Members appointed by nomination shall hold office for three years. (3) The quorum for a meeting of the Academic Council shall be one-third of the total number of members, a fraction being counted as one." }

def nucesBoardOfFacultyText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Schedule (Statutes), para. 2(2), (3)"
    pdfFile := nucesPdf
    pdfPage := 14
    verbatim := "The members, other than ex-officio members, shall hold office for three years. (3) The quorum for a meeting of the Board of a Faculty shall be one-half of the total number of members, a fraction being counted as one." }

def nucesAdvancedStudiesText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Schedule (Statutes), para. 6(2), (3)"
    pdfFile := nucesPdf
    pdfPage := 16
    verbatim := "The term of office of the members of the Board of Advanced Studies and Research, other than ex-officio members, shall be three years. (3) The quorum for a meeting of the Board of Advanced Studies and Research, shall be one-half of the total number of members, a fraction being counted as one." }

def nucesSelectionBoardText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Schedule (Statutes), para. 8(3), (4)"
    pdfFile := nucesPdf
    pdfPage := 17
    verbatim := "The members, other than ex-officio members, shall hold office for three years. (4) The quorum for a meeting of the Selection Board shall be four." }

def nucesFinancePlanningText : StatutoryText :=
  { act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    citation := "Schedule (Statutes), para. 10(2), (3)"
    pdfFile := nucesPdf
    pdfPage := 18
    verbatim := "The term of office of the nominated members shall be three years. (3) The quorum for a meeting of the Finance and Planning Committee shall be four." }

/-- Two apex bodies: the Board of Trustees and the Board of Governors, each with a
one-half quorum and at least two meetings a year. Only the Board of Governors has a
casting vote and a notice rule for special meetings. -/
def nuces : UniversityCharter :=
  { shortName := "FAST-NUCES"
    act := "National University of Computer and Emerging Sciences Ordinance, 2000 (XXIII of 2000)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Trustees" (.fraction 1 2 true) (some 2) none (some 3) false,
        mkBody "Board of Governors" (.fraction 1 2 true) (some 2) (some 10) (some 3) true,
        mkBody "Academic Council" (.fraction 1 3 true) none none (some 3) false,
        mkBody "Board of Faculty" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Board of Advanced Studies and Research" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Selection Board" (.fixedCount 4) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fixedCount 4) none none (some 3) false ] }

/-! ## 9. National University of Medical Sciences Act, 2015 -/

def numsVcText : StatutoryText :=
  { act := "National University of Medical Sciences Act, 2015 (XVII of 2015)"
    citation := "Section 11(4)"
    pdfFile := numsPdf
    pdfPage := 13
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on such terms and conditions as prescribed by Statutes. The tenure of an incumbent Vice-Chancellor shall be renewed by the Pro-Chancellor on receipt of a resolution of the Board of Governors in support of such renewal" }

def numsBoardTermText : StatutoryText :=
  { act := "National University of Medical Sciences Act, 2015 (XVII of 2015)"
    citation := "Section 17(10)"
    pdfFile := numsPdf
    pdfPage := 18
    verbatim := "The members of the Board of Governors, other than the Vice-Chano:11or, shall hold 'office for a term of three years and shall be eligible for reappointment on the expiry of their term" }

def numsBoardMeetingsText : StatutoryText :=
  { act := "National University of Medical Sciences Act, 2015 (XVII of 2015)"
    citation := "Section 18(1)–(4)"
    pdfFile := numsPdf
    pdfPage := 19
    verbatim := "The Board of Governors shall meet at least twice a year for regular or scheduled meetings and may meet at any other time at which a special meeting thereof may be called by the Chairman of the Board of Governors or requisitioned in writing by not less than four members of the Board of Governors. (2) Not less than ten clear days' notice of a special meeting shall be given to the members of the Board of Governors and the agenda of the meeting shall be restricted to the matters specified in the agenda to be annexed to such notice. (3) The quorum for a meeting of The Board of Governors shall be one-half of its members, a fraction being counted as one. (4) The decisions of the Board of Governors shall be expressed in terms of the views of the majority of the members present and voting and, if the members are equally divided, the Chairman shall have and exercise a second or casting vote." }

def numsAcademicCouncilText : StatutoryText :=
  { act := "National University of Medical Sciences Act, 2015 (XVII of 2015)"
    citation := "Section 21(3)–(5)"
    pdfFile := numsPdf
    pdfPage := 23
    verbatim := "The members of the Academic Cotincil shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

/-- The Vice-Chancellor's four-year tenure is renewable with no stated cap (s. 11(4)).
The Act constitutes a Syndicate (s. 19) but fixes no quorum, meeting frequency or term
for it, so it is not listed. The official PDF is a scan whose text layer is garbled in
places ("Vice-Chano:11or", "Academic Cotincil"); the quotations reproduce it as is. -/
def nums : UniversityCharter :=
  { shortName := "NUMS"
    act := "National University of Medical Sciences Act, 2015 (XVII of 2015)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 1 2 true) (some 2) (some 10) (some 3) true,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 10. National University of Modern Languages Ordinance, 2000 -/

def numlRectorText : StatutoryText :=
  { act := "National University of Modern Languages Ordinance, 2000 (XVIII of 2000)"
    citation := "Section 10(2)"
    pdfFile := numlPdf
    pdfPage := 6
    verbatim := "A Rector shall hold office for a term of four years and shall be eligible for reappointment for a similar term or such shorter terms as the Board may determine." }

def numlBoardText : StatutoryText :=
  { act := "National University of Modern Languages Ordinance, 2000 (XVIII of 2000)"
    citation := "Section 14(1)–(3)"
    pdfFile := numlPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least twice during a year for regular or scheduled meetings and may meet at any other time at which a special meeting thereof may be called by the Chairman of the Board. (2) Not less than ten clear days notice of a special meeting shall be given to the members of the Board and the agenda of the meeting shall be restricted to the matter specified in the agenda to be annexed to such notice. (3) The quorum for a meeting of the Board shall not be less than fifty per cent of its members." }

def numlCouncilOfRegentsText : StatutoryText :=
  { act := "National University of Modern Languages Ordinance, 2000 (XVIII of 2000)"
    citation := "Section 19(3)"
    pdfFile := numlPdf
    pdfPage := 13
    verbatim := "The business of the Council of Regents shall be regulated by the Board as may be prescribed." }

/-- Follows the 1997 NUST pattern for the Rector and the Board. The Rector must be "a
senior serving or retired Army Officer" (s. 10(1)). -/
def numl : UniversityCharter :=
  { shortName := "NUML"
    act := "National University of Modern Languages Ordinance, 2000 (XVIII of 2000)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) none false,
        mkBody "Council of Regents" .delegated none none none false ] }

/-! ## 11. National University of Pakistan Act, 2023 -/

def nupRectorText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Section 12(6)"
    pdfFile := nupPdf
    pdfPage := 12
    verbatim := "The Rector shall be appointed for renewable terms of four years on such terms and conditions as may be prescribed by statutes. The term of an incumbent Rector may be renewed by the Chairman, on receipt of a resolution of the Board in support of such renewal" }

def nupBoardSizeText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Section 25(2)"
    pdfFile := nupPdf
    pdfPage := 22
    verbatim := "subject to the condition that total membership of the Board does not exceed twenty-one" }

def nupBoardText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Section 25(4), (5), (8), (9)"
    pdfFile := nupPdf
    pdfPage := 22
    verbatim := "The members appointed to the Board under clauses (j), (k), (l) and (m) of sub-section (I) shall not serve for two consecutive terms. | The Board shall meet at least twice in a caledar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two-third of its total membership, a fraction being counted as one." }

def nupSyndicateText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Section 28(2), (4), (5)"
    pdfFile := nupPdf
    pdfPage := 25
    verbatim := "Members of the Syndicate, other than ex-oficio members, shall hold office for a period of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of its members, a fraction being counted as one. (5) The Syndicate shall meet at least once in each quarter of the year." }

def nupAcademicCouncilText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Section 30(2), (3)"
    pdfFile := nupPdf
    pdfPage := 27
    verbatim := "A member of the Academic Council appointed by nomination shall hold office for three years. (3) The quorum for a meeting of the Academic Council shall be one-third of the total number of its members, a fraction being counted as one." }

def nupBoardOfFacultyText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Schedule (First Statutes), para. 2(2), (3)"
    pdfFile := nupPdf
    pdfPage := 36
    verbatim := "The members other than ex-officio members of a board of faculty shall hold office for a term of three years. (3) The quorum for a meeting of a board of faculty shall be one-half of the total number of members, a fraction being counted as one." }

def nupAdvancedStudiesText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Schedule (First Statutes), para. 3(2), (3)"
    pdfFile := nupPdf
    pdfPage := 37
    verbatim := "The term of office of the members of the board of advanced studies and research, other than ex-officio members, shall be three years. (3) The quorum for a meeting of the board of advanced studies and research shall be one-half of the total number of members, a fraction being counted as one." }

def nupSelectionBoardText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Schedule (First Statutes), para. 5(2), (3)"
    pdfFile := nupPdf
    pdfPage := 38
    verbatim := "The members, other than ex-officio members, shall hold office for a term of three years. (3) Six members including at least one expert shall constitute the quorum for a meeting of the selection board" }

def nupFinancePlanningText : StatutoryText :=
  { act := "National University of Pakistan Act, 2023 (XV of 2023)"
    citation := "Schedule (First Statutes), para. 9(2), (3)"
    pdfFile := nupPdf
    pdfPage := 40
    verbatim := "The term of office of the nominated members shall be three years. (3) Fifty-one percent members of the finance and planning committee shall constitute the quorum for its meeting, a fraction shall be rounded and counted as one." }

/-- The Rector is appointed for "renewable terms of four years" with no cap (s. 12(6)).
Section 25(4) bars four classes of Board member from serving "two consecutive terms",
yet the Act never states how long a Board term is, so `memberTermYears` is `none`.
The Finance and Planning Committee's quorum is "Fifty-one percent" of its members,
rounded up; the Selection Board's six must include at least one expert. -/
def nup : UniversityCharter :=
  { shortName := "NUP"
    act := "National University of Pakistan Act, 2023 (XV of 2023)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none none true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 3 true) none none (some 3) false,
        mkBody "Board of Faculty" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Board of Advanced Studies and Research" (.fraction 1 2 true) none none (some 3) false,
        mkBody "Selection Board" (.fixedCount 6) none none (some 3) false,
        mkBody "Finance and Planning Committee" (.fraction 51 100 true) none none (some 3) false ] }

/-! ## 12. National University of Sciences and Technology Act, 1997 -/

def nustRectorText : StatutoryText :=
  { act := "National University of Sciences and Technology Act, 1997 (XX of 1997)"
    citation := "Section 10(2)"
    pdfFile := nustPdf
    pdfPage := 7
    verbatim := "A Rector shall hold office for a term of four years and shall be eligible for reappointment for a similar term or such shorter terms as the Board may decide and his other terms and conditions of service shall be such as the Board may determine." }

def nustBoardText : StatutoryText :=
  { act := "National University of Sciences and Technology Act, 1997 (XX of 1997)"
    citation := "Section 13(1)–(3)"
    pdfFile := nustPdf
    pdfPage := 10
    verbatim := "The Board shall meet at least twice during a year for regular or scheduled meetings and may meet at any other time at which a special meeting thereof may be called by the chairman of the Board. (2) Not less than ten clear days' notice of a special meeting shall be given to the members of the Board and the agenda of the meeting shall be restricted to the matters specified in the agenda to be annexed to such notice. (3) The quorum for a meeting of the Board shall not be less than fifty per cent of its members." }

def nustCouncilOfRegentsText : StatutoryText :=
  { act := "National University of Sciences and Technology Act, 1997 (XX of 1997)"
    citation := "Section 17(3)"
    pdfFile := nustPdf
    pdfPage := 13
    verbatim := "The business of the Council of Regents shall be regulated by the Board as may be prescribed." }

/-- The oldest of the four charters here that share one Rector-and-Board pattern (see
`nust_pattern_shared`). -/
def nust : UniversityCharter :=
  { shortName := "NUST"
    act := "National University of Sciences and Technology Act, 1997 (XX of 1997)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) none false,
        mkBody "Council of Regents" .delegated none none none false ] }

/-! ## 13. National University of Technology Act, 2018 -/

def nutechRectorText : StatutoryText :=
  { act := "National University of Technology Act, 2018 (VI of 2018)"
    citation := "Section 10(2)"
    pdfFile := nutechPdf
    pdfPage := 10
    verbatim := "A Rector shall hold office for a term of four years, on terms and conditions prescribed by statutes and shall be eligible for re-appointment for similar term or such shorter term as the Board may decide." }

def nutechBoardText : StatutoryText :=
  { act := "National University of Technology Act, 2018 (VI of 2018)"
    citation := "Section 18(1)–(3)"
    pdfFile := nutechPdf
    pdfPage := 16
    verbatim := "The Board shall meet at least twice during a year for regular or scheduled meetings and may meet at any other time at which a special meeting thereof may be called by the Chairman. (2) Not less than ten clear days’ notice of a special meeting shall be given to the members of the Board and the agenda of the meeting shall be restricted to the matters specified in the agenda to be annexed to such notice. (3) The quorum for a meeting of the Board shall not be less than fifty percent of its members." }

def nutechSyndicateQuorumText : StatutoryText :=
  { act := "National University of Technology Act, 2018 (VI of 2018)"
    citation := "Section 19(4)"
    pdfFile := nutechPdf
    pdfPage := 17
    verbatim := "The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one." }

def nutechSyndicateMeetingsText : StatutoryText :=
  { act := "National University of Technology Act, 2018 (VI of 2018)"
    citation := "Section 19(5)"
    pdfFile := nutechPdf
    pdfPage := 18
    verbatim := "The Syndicate shall meet at least once in each quarter of a year." }

def nutechAcademicCouncilText : StatutoryText :=
  { act := "National University of Technology Act, 2018 (VI of 2018)"
    citation := "Section 21(3)–(5)"
    pdfFile := nutechPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one half of the total number of members." }

/-- The Academic Council's quorum is "one half of the total number of members"
(s. 21(5)). Unlike the Syndicate's two sections earlier, it has no "a fraction being
counted as one" clause. Read plainly, a quorum of one half still requires at least half
the members, so `roundUp = true`, as in `FederalUniversitiesA`, `B` and `D`. For
example, a 25-member Council needs 13, because 12 < 25/2. The Act fixes no term for
Board or Syndicate members. -/
def nutech : UniversityCharter :=
  { shortName := "NUTECH"
    act := "National University of Technology Act, 2018 (VI of 2018)"
    vcOrRectorTitle := "Rector"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) none false,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none none false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 14. NFC Institute of Engineering and Technology Multan Act, 2012 -/

def nfcVcText : StatutoryText :=
  { act := "NFC Institute of Engineering and Technology Multan Act, 2012 (XIII of 2012)"
    citation := "Section 12(4)"
    pdfFile := nfcPdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by statute. The tenure of an incumbent Vice Chancellor shall be renewed by the Chancellor on receipt of a resolution of the Senate in support of such renewal" }

def nfcSenateText : StatutoryText :=
  { act := "NFC Institute of Engineering and Technology Multan Act, 2012 (XIII of 2012)"
    citation := "Section 17(4), (5), (8), (9)"
    pdfFile := nfcPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the-person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

def nfcSyndicateText : StatutoryText :=
  { act := "NFC Institute of Engineering and Technology Multan Act, 2012 (XIII of 2012)"
    citation := "Section 20(2), (4), (5)"
    pdfFile := nfcPdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one half of the total number of members, a fraction being counted as one. (5) The Syndicate shall meet at least once in each quarter of the year." }

def nfcAcademicCouncilText : StatutoryText :=
  { act := "NFC Institute of Engineering and Technology Multan Act, 2012 (XIII of 2012)"
    citation := "Section 22(3)–(5)"
    pdfFile := nfcPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for a period of three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one half of the total number of members; a fraction being counted as one." }

/-- The Vice-Chancellor's four-year tenure is renewable with no stated cap (s. 12(4)). -/
def nfc : UniversityCharter :=
  { shortName := "NFC-IET"
    act := "NFC Institute of Engineering and Technology Multan Act, 2012 (XIII of 2012)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 15. Nippon Institute of Advanced Sciences Act, 2026 -/

def niasVcText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Section 11(4)"
    pdfFile := niasPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statutes." }

def niasBoardTermText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Section 21(4)"
    pdfFile := niasPdf
    pdfPage := 19
    verbatim := "Members of the Board, other than ex officio members, shall hold office for three years." }

def niasBoardText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Section 21(5), (9), (10)"
    pdfFile := niasPdf
    pdfPage := 20
    verbatim := "The Board of Governors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

def niasSyndicateText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Section 24(2), (4), (5)"
    pdfFile := niasPdf
    pdfPage := 22
    verbatim := "The members of the Syndicate, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one (5) The Syndicate shall meet at least once in each quarter of the year." }

def niasAcademicCouncilText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Section 26(3)–(5)"
    pdfFile := niasPdf
    pdfPage := 24
    verbatim := "Members of the Academic Council shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def niasBoardOfFacultyText : StatutoryText :=
  { act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    citation := "Schedule (First Statutes), para. 2(2), (3)"
    pdfFile := niasPdf
    pdfPage := 32
    verbatim := "The members other than ex-officio members of a board of faculty shall hold office for a term of three years. (3) The quorum for a meeting of a board of faculty shall be one-half of the total number of members, a fraction being counted as one." }

/-- The Vice-Chancellor has "a renewable tenure of four years" (s. 11(4)); unlike the
sibling charters, the subsection stops there and says nothing about how renewal happens.
In the official PDF, page 30 carries a stray duplicate of Schedule para. 2(3)–(5) inside
section 44; the Board of Faculty quotation is taken from the Schedule proper (page 32). -/
def nias : UniversityCharter :=
  { shortName := "NIAS"
    act := "Nippon Institute of Advanced Sciences Act, 2026 (XXI of 2026)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Board of Faculty" (.fraction 1 2 true) none none (some 3) false ] }

/-! ## 16. PAF Air War College Institute Act, 2021 -/

def pafPresidentText : StatutoryText :=
  { act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    citation := "Section 11(1)"
    pdfFile := pafPdf
    pdfPage := 11
    verbatim := "There shall be a President of the Institute, who shall be a senior officer from Pakistan Air Force and shall be appointed by the Chancellor on such terms and conditions as may be prescribed." }

def pafSenateTermText : StatutoryText :=
  { act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    citation := "Section 17(4), (5)"
    pdfFile := pafPdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for a term of three years. | The Senate shall meet, at least twice in a calendar year." }

def pafSenateQuorumText : StatutoryText :=
  { act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    citation := "Section 17(9), (10)"
    pdfFile := pafPdf
    pdfPage := 17
    verbatim := "In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its total membership, a fraction being counted as one." }

def pafSyndicateText : StatutoryText :=
  { act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    citation := "Section 20(2), (4), (5)"
    pdfFile := pafPdf
    pdfPage := 19
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for a term of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. (5) The Syndicate shall meet at least once in each quarter of a year." }

def pafAcademicCouncilText : StatutoryText :=
  { act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    citation := "Section 22(5)–(7)"
    pdfFile := pafPdf
    pdfPage := 21
    verbatim := "Members of the Academic Council shall hold office for a term of three years. (6) The Academic Council shall meet at least once in each quarter. (7) The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

/-- The President is "a senior officer from Pakistan Air Force", appointed "on such terms
and conditions as may be prescribed" (s. 11(1)); the Act fixes no term. -/
def paf : UniversityCharter :=
  { shortName := "PAF-AWCI"
    act := "PAF Air War College Institute Act, 2021 (XVI of 2021)"
    vcOrRectorTitle := "President"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 17. Pakistan Academy of Letters' Act, 2013 -/

def palBoardTermText : StatutoryText :=
  { act := "Pakistan Academy of Letters' Act, 2013 (IV of 2013)"
    citation := "Section 4(3)"
    pdfFile := palPdf
    pdfPage := 3
    verbatim := "The term of Members of Board of Governors except ex-officio Members, shall be three years and the Members shall be eligible for reappointment for such term, or terms as the Government may determine but shall cease to hold office on attaining the age of sixty-five years or the expiry of the term, whichever is earlier." }

def palBoardMeetingsText : StatutoryText :=
  { act := "Pakistan Academy of Letters' Act, 2013 (IV of 2013)"
    citation := "Section 7(3)–(5)"
    pdfFile := palPdf
    pdfPage := 4
    verbatim := "The meeting of the Board shall be held at least twice a year. (4) A simple majority of the total membership shall constitute the quorum for a meeting of the Board. (5) The decision of the Board shall be made by simple majority of the members present and voting" }

def palChairmanText : StatutoryText :=
  { act := "Pakistan Academy of Letters' Act, 2013 (IV of 2013)"
    citation := "Section 8(2)"
    pdfFile := palPdf
    pdfPage := 4
    verbatim := "The Chairman of the Academy shall be appointed by the Prime Minister or a person authorized by him on such terms and conditions as it may be deem appropriate and shall hold the office for a period of three years." }

/-- The only strict-majority quorum in the registry: "A simple majority of the total
membership" (s. 7(4)). The age of sixty-five in s. 4(3) removes Board members, not the
Chairman of the Academy, so `vcAgeLimit` is `none`. Because of that cutoff, the Board's
`memberTermYears = some 3` is the ordinary term. A non-ex-officio member who reaches
sixty-five first leaves office earlier. -/
def pal : UniversityCharter :=
  { shortName := "PAL"
    act := "Pakistan Academy of Letters' Act, 2013 (IV of 2013)"
    vcOrRectorTitle := "Chairman of the Academy"
    vcTermYears := some 3, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" .strictMajority (some 2) none (some 3) false ] }

/-! ## 18. Pakistan College of Physicians and Surgeons Ordinance, 1962 -/

def cpspCouncilText : StatutoryText :=
  { act := "Pakistan College of Physicians and Surgeons Ordinance, 1962 (XX of 1962)"
    citation := "Section 6(1), (2)"
    pdfFile := cpspPdf
    pdfPage := 3
    verbatim := "There shall be constituted a Council of the College consisting of twenty members elected, in the prescribed manner, by the Fellows from amongst themselves | A member of the Council shall, subject to his continuance as a Fellow, hold office for a period of four years and shall be eligible for a re-election" }

def cpspPresidentText : StatutoryText :=
  { act := "Pakistan College of Physicians and Surgeons Ordinance, 1962 (XX of 1962)"
    citation := "Section 7(2)"
    pdfFile := cpspPdf
    pdfPage := 4
    verbatim := "The President, Vice-President and the Treasurer shall hold office for a period of one year but each shall continue in office after the expiry of his term until his successor is elected and shall be eligible for re-election" }

def cpspRulesText : StatutoryText :=
  { act := "Pakistan College of Physicians and Surgeons Ordinance, 1962 (XX of 1962)"
    citation := "Section 19"
    pdfFile := cpspPdf
    pdfPage := 6
    verbatim := "The Council may make rules for carrying out the purposes of this Ordinance." }

def cpspExpulsionText : StatutoryText :=
  { act := "Pakistan College of Physicians and Surgeons Ordinance, 1962 (XX of 1962)"
    citation := "Sections 10(1)–(3) and 16(1)"
    pdfFile := cpspPdf
    pdfPage := 5
    verbatim := "the Council may expel such Fellow by a resolution at a meeting specially called for the purpose passed by not less than two-thirds of the total number of members of the Council. | The Council may also expel a Fellow for any other reason by a resolution at a meeting called for the purpose passed unanimously by all the members of the Council. | The notice of every meeting called under sub-section (1) or sub-section (2) shall be given to the Fellow who is proposed to be expelled together with a statement of charges against him | The Council shall, before the close of every financial year, call at such time and place as it may think fit the annual meeting of the College" }

/-- The President is elected by the Council for one year, holds over until a successor is
elected, and may be re-elected without limit (s. 7(2)). The Council has twenty elected
members with four-year terms. The Ordinance fixes no quorum and leaves procedure to rules
made by the Council (s. 19). Two special procedures are not modelled as body rules.
Expelling a Fellow for misconduct needs "not less than two-thirds of the total number of
members", 14 of 20 (`cpsp_expulsion_votes`), and expelling for any other reason needs a
unanimous vote of all twenty. Either way the meeting is called for the purpose and the
Fellow gets notice with a statement of charges (s. 10(1)–(3)). The College's annual
meeting (s. 16(1)) is also not modelled. -/
def cpsp : UniversityCharter :=
  { shortName := "CPSP"
    act := "Pakistan College of Physicians and Surgeons Ordinance, 1962 (XX of 1962)"
    vcOrRectorTitle := "President"
    vcTermYears := some 1, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Council" .delegated none none (some 4) false ] }

/-! ## 19. Pakistan Global Institute Act, 2023 -/

def pgiVcText : StatutoryText :=
  { act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    citation := "Section 14(4)"
    pdfFile := pgiPdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on such terms and conditions as may be prescribed by statutes. The tenure of an incumbent Vice-Chancellor shall be renewed by the Chancellor on receipt of a resolution of the Senate in support of such renewal" }

def pgiSenateTermText : StatutoryText :=
  { act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    citation := "Section 19(4)"
    pdfFile := pgiPdf
    pdfPage := 15
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years." }

def pgiSenateText : StatutoryText :=
  { act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    citation := "Section 19(5), (9), (10)"
    pdfFile := pgiPdf
    pdfPage := 16
    verbatim := "The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

def pgiSyndicateText : StatutoryText :=
  { act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    citation := "Section 21(2), (4), (5)"
    pdfFile := pgiPdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than er-officio members, shall hold office for a term of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. (5) The Syndicate shall meet at least once in each quarter of the year." }

def pgiAcademicCouncilText : StatutoryText :=
  { act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    citation := "Section 23(3)–(5)"
    pdfFile := pgiPdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. (4) The Academic Council shall meet at least once in each quarter. (5) The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

/-- The only five-year chief-executive term in the registry (s. 14(4)); every other
charter built on the same pattern uses four years. -/
def pgi : UniversityCharter :=
  { shortName := "PGI"
    act := "Pakistan Global Institute Act, 2023 (XI of 2023)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Senate" (.fraction 2 3 true) (some 2) none (some 3) true,
        mkBody "Syndicate" (.fraction 1 2 true) (some 4) none (some 3) false,
        mkBody "Academic Council" (.fraction 1 2 true) (some 4) none (some 3) false ] }

/-! ## 20. Pakistan Institute for Parliamentary Services Act, 2008 -/

def pipsBoardCompositionText : StatutoryText :=
  { act := "Pakistan Institute for Parliamentary Services Act, 2008 (III of 2008)"
    citation := "Section 6(1)(d)–(i)"
    pdfFile := pipsPdf
    pdfPage := 6
    verbatim := "The Speaker of each Provincial Assembly | Four members of the Senate to be nominated by the | Eight members of the National Assembly to be | Secretary Senate of Pakistan. | Secretary National Assembly of Pakistan | Executive Director of the Institute." }

def pipsBoardTermText : StatutoryText :=
  { act := "Pakistan Institute for Parliamentary Services Act, 2008 (III of 2008)"
    citation := "Section 8(1)"
    pdfFile := pipsPdf
    pdfPage := 7
    verbatim := "A member shall hold office for a period of three years from the date of his assuming the office and shall be eligible for being nominated for another term of three years only" }

def pipsBoardMeetingsText : StatutoryText :=
  { act := "Pakistan Institute for Parliamentary Services Act, 2008 (III of 2008)"
    citation := "Section 9(2)–(5)"
    pdfFile := pipsPdf
    pdfPage := 8
    verbatim := "Provided that the Board shall hold at least one meeting every four months in a year. | One-third of the total membership shall constitute the quorum of the meeting of the Board. | Each meeting of the Board shall be presided over by the President and in his absence by the Vice-President of the Board. | In case of equality of votes, the President shall have a casting vote." }

def pipsExecutiveDirectorText : StatutoryText :=
  { act := "Pakistan Institute for Parliamentary Services Act, 2008 (III of 2008)"
    citation := "Section 10(3)"
    pdfFile := pipsPdf
    pdfPage := 8
    verbatim := "The Executive Director shall hold office during the pleasure of the Board." }

/-- The Executive Director "shall hold office during the pleasure of the Board"
(s. 10(3)). The quorum is "One-third of the total membership" (s. 9(3)). It has no "a
fraction being counted as one" clause, but read plainly it requires at least one third of
the members, so `roundUp = true`, as in `FederalUniversitiesA`, `B` and `D`. Section 6(1)
gives 22 seats: President, Vice-President, the Minister, four Provincial Speakers, four
Senators, eight MNAs and three ex-officio members. One third of that is 7⅓, so the quorum
is 8, not 7 (`bare_fraction_quorums`). "At least one meeting every four months in a
year" gives three meetings. Board members may be nominated for one further three-year
term only (s. 8(1)). The casting vote belongs to "the President" by title (s. 9(5)), not
to the Vice-President who presides in his absence (s. 9(4)). -/
def pips : UniversityCharter :=
  { shortName := "PIPS"
    act := "Pakistan Institute for Parliamentary Services Act, 2008 (III of 2008)"
    vcOrRectorTitle := "Executive Director"
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := none
    governingBodies :=
      [ mkBody "Board of Governors" (.fraction 1 3 true) (some 3) none (some 3) true ] }

/-! ## The registry -/

def universitiesC : List UniversityCharter :=
  [ nih, nio, nit, nmip, nspp, nsu, ntu, nuces, nums, numl,
    nup, nust, nutech, nfc, nias, paf, pal, cpsp, pgi, pips ]

/-- Every listed body of every charter, in registry order. -/
def allBodies : List UniBodyGov :=
  universitiesC.foldr (fun u acc => u.governingBodies ++ acc) []

/-- Number of listed bodies that satisfy `p`. -/
def countBodies (p : UniBodyGov → Bool) : Nat := (allBodies.filter p).length

/-- Number of charters that satisfy `p`. -/
def countCharters (p : UniversityCharter → Bool) : Nat := (universitiesC.filter p).length

/-- The first-listed body of a charter: its Board, Senate, Trustees or Council. -/
def apexBody (u : UniversityCharter) : Option UniBodyGov := u.governingBodies.head?

/-! ## Generic lemmas (axiom-free) -/

theorem all_true_of_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    have h' : (p a && l.all p) = true := h
    cases hpa : p a with
    | false => rw [hpa] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hpa] at h'
      cases hx with
      | head => exact hpa
      | tail _ hm => exact all_true_of_mem h' x hm

theorem optAll_some {p : Nat → Bool} {o : Option Nat} {n : Nat}
    (h : optAll p o = true) (ho : o = some n) : p n = true := by
  rw [ho] at h
  exact h

theorem positive_of_wellFormed : ∀ (q : UniQuorum), q.wellFormed = true → q.Positive
  | .fixedCount n, h => show 0 < n from of_decide_eq_true h
  | .fraction num den _, h => by
    have h' : (decide (0 < num) && decide (num ≤ den)) = true := h
    cases h1 : decide (0 < num) with
    | false => rw [h1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [h1] at h'
      exact show 0 < num ∧ num ≤ den from ⟨of_decide_eq_true h1, of_decide_eq_true h'⟩
  | .strictMajority, _ => True.intro
  | .delegated, _ => True.intro

/-! ## Universal quorum theorems -/

/-- For any fraction of at most one, the computed quorum never exceeds the membership. -/
theorem quorum_le_total_for_valid_fractions (num den total q : Nat) (up : Bool)
    (hle : num ≤ den) (h : minQuorum (.fraction num den up) total = some q) : q ≤ total := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hmul : num * total ≤ (d + 1) * total := Nat.mul_le_mul_right total hle
    cases up with
    | true =>
      have hq : ceilDiv (num * total) (d + 1) = q := Option.some.inj h
      rw [← hq]
      exact ceilDiv_le_of_le_mul (Nat.succ_pos d) hmul
    | false =>
      have hq : floorDiv (num * total) (d + 1) = q := Option.some.inj h
      rw [← hq]
      apply floorDiv_le_of_lt
      rw [Nat.mul_succ]
      exact Nat.lt_of_le_of_lt hmul (Nat.lt_add_of_pos_right (Nat.succ_pos d))

/-- A rounded-up fractional quorum really reaches the fraction: `num/den ≤ q/total`. -/
theorem roundUp_quorum_reaches_fraction (num den total q : Nat)
    (h : minQuorum (.fraction num den true) total = some q) : num * total ≤ den * q := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hq : ceilDiv (num * total) (d + 1) = q := Option.some.inj h
    rw [← hq]
    exact le_mul_ceilDiv (Nat.succ_pos d)

/-- A rounded-up fractional quorum is the least head-count that reaches the fraction. -/
theorem roundUp_quorum_is_least (num den total q k : Nat)
    (h : minQuorum (.fraction num den true) total = some q) (hk : num * total ≤ den * k) :
    q ≤ k := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hq : ceilDiv (num * total) (d + 1) = q := Option.some.inj h
    rw [← hq]
    exact ceilDiv_le_of_le_mul (Nat.succ_pos d) hk

/-- With no rounding clause the integer part never exceeds the fraction. -/
theorem roundDown_quorum_within_fraction (num den total q : Nat)
    (h : minQuorum (.fraction num den false) total = some q) : den * q ≤ num * total := by
  cases den with
  | zero => exact Option.noConfusion h
  | succ d =>
    have hq : floorDiv (num * total) (d + 1) = q := Option.some.inj h
    rw [← hq]
    exact (floorDiv_spec (Nat.succ_pos d)).1

/-- The two readings of a bare fraction are ordered: integer part ≤ rounded-up count. -/
theorem roundDown_le_roundUp (num den total lo hi : Nat)
    (hlo : minQuorum (.fraction num den false) total = some lo)
    (hhi : minQuorum (.fraction num den true) total = some hi) : lo ≤ hi := by
  cases den with
  | zero => exact Option.noConfusion hlo
  | succ d =>
    have h1 : floorDiv (num * total) (d + 1) = lo := Option.some.inj hlo
    have h2 : ceilDiv (num * total) (d + 1) = hi := Option.some.inj hhi
    rw [← h1, ← h2]
    exact floorDiv_le_ceilDiv (Nat.succ_pos d)

/-- The two readings of a bare fraction differ by at most one member. -/
theorem roundUp_le_roundDown_succ (num den total lo hi : Nat)
    (hlo : minQuorum (.fraction num den false) total = some lo)
    (hhi : minQuorum (.fraction num den true) total = some hi) : hi ≤ lo + 1 := by
  cases den with
  | zero => exact Option.noConfusion hlo
  | succ d =>
    have h1 : floorDiv (num * total) (d + 1) = lo := Option.some.inj hlo
    have h2 : ceilDiv (num * total) (d + 1) = hi := Option.some.inj hhi
    rw [← h1, ← h2]
    exact ceilDiv_le_floorDiv_succ (Nat.succ_pos d)

/-- A strict-majority quorum is more than half the membership. -/
theorem strictMajority_exceeds_half (total q : Nat)
    (h : minQuorum .strictMajority total = some q) : total < 2 * q := by
  have hq : floorDiv total 2 + 1 = q := Option.some.inj h
  rw [← hq]
  exact (floorDiv_spec (Nat.succ_pos 1)).2

/-- A strict-majority quorum is the least head-count that is more than half. -/
theorem strictMajority_is_least (total q k : Nat)
    (h : minQuorum .strictMajority total = some q) (hk : total < 2 * k) : q ≤ k := by
  have hq : floorDiv total 2 + 1 = q := Option.some.inj h
  rw [← hq]
  cases Nat.lt_or_ge (floorDiv total 2) k with
  | inl hlt => exact hlt
  | inr hge =>
    have h1 : 2 * k ≤ 2 * floorDiv total 2 := Nat.mul_le_mul_left 2 hge
    have h2 : 2 * k ≤ total := Nat.le_trans h1 (floorDiv_spec (Nat.succ_pos 1)).1
    exact absurd (Nat.lt_of_lt_of_le hk h2) (Nat.lt_irrefl total)

/-- A non-empty body can always reach its strict-majority quorum. -/
theorem strictMajority_le_total (total q : Nat) (hpos : 0 < total)
    (h : minQuorum .strictMajority total = some q) : q ≤ total :=
  strictMajority_is_least total q total h (by
    have h1 : total + 0 < total + total := Nat.add_lt_add_left hpos total
    rw [← Nat.two_mul] at h1
    exact h1)

/-- Any quorum fraction above one half, once reached, is more than half of a non-empty
body: two quorate meetings must then share a member. -/
theorem supermajority_exceeds_half {num den total q : Nat} (hmaj : den < 2 * num)
    (hpos : 0 < total) (hreach : num * total ≤ den * q) : total < 2 * q := by
  cases Nat.lt_or_ge total (2 * q) with
  | inl h => exact h
  | inr hge =>
    have h1 : den * (2 * q) ≤ den * total := Nat.mul_le_mul_left den hge
    have h2 : 2 * (num * total) ≤ 2 * (den * q) := Nat.mul_le_mul_left 2 hreach
    have e1 : 2 * (den * q) = den * (2 * q) := by
      rw [← z_mul_assoc, Nat.mul_comm 2 den, z_mul_assoc]
    have e2 : 2 * (num * total) = 2 * num * total := (z_mul_assoc 2 num total).symm
    rw [e1, e2] at h2
    have h3 : (den + 1) * total ≤ 2 * num * total := Nat.mul_le_mul_right total hmaj
    have h4 : den * total + total ≤ den * total := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans h3 (Nat.le_trans h2 h1)
    have h5 : total + den * total ≤ 0 + den * total := by
      rw [Nat.zero_add, Nat.add_comm]
      exact h4
    exact absurd (Nat.lt_of_lt_of_le hpos (z_le_of_add_le_add_right h5)) (Nat.lt_irrefl 0)

/-- The two-thirds quorum of the Senates and Boards is always a strict majority. -/
theorem two_thirds_quorum_exceeds_half (total q : Nat) (hpos : 0 < total)
    (h : minQuorum (.fraction 2 3 true) total = some q) : total < 2 * q :=
  supermajority_exceeds_half (by decide +kernel) hpos
    (roundUp_quorum_reaches_fraction 2 3 total q h)

/-- NUP's "Fifty-one percent" quorum, rounded up, is always a strict majority. -/
theorem fifty_one_percent_quorum_exceeds_half (total q : Nat) (hpos : 0 < total)
    (h : minQuorum (.fraction 51 100 true) total = some q) : total < 2 * q :=
  supermajority_exceeds_half (by decide +kernel) hpos
    (roundUp_quorum_reaches_fraction 51 100 total q h)

/-- A one-half quorum with rounding reaches half the membership, but need not exceed it. -/
theorem half_quorum_reaches_half (total q : Nat)
    (h : minQuorum (.fraction 1 2 true) total = some q) : total ≤ 2 * q := by
  have h1 : 1 * total ≤ 2 * q := roundUp_quorum_reaches_fraction 1 2 total q h
  rw [Nat.one_mul] at h1
  exact h1

/-- "Not less than fifty percent" and "one-half, a fraction being counted as one" demand
the same head-count at every membership size. -/
theorem fifty_percent_eq_one_half (total : Nat) :
    minQuorum (.fraction 50 100 true) total = minQuorum (.fraction 1 2 true) total := by
  change some (ceilDiv (50 * total) 100) = some (ceilDiv (1 * total) 2)
  apply congrArg some
  apply Nat.le_antisymm
  · apply ceilDiv_le_of_le_mul (by decide +kernel)
    have h1 : 1 * total ≤ 2 * ceilDiv (1 * total) 2 := le_mul_ceilDiv (by decide +kernel)
    have h2 : 50 * (1 * total) ≤ 50 * (2 * ceilDiv (1 * total) 2) := Nat.mul_le_mul_left 50 h1
    have e : 50 * (1 * total) = 50 * total := congrArg (fun x => 50 * x) (Nat.one_mul total)
    rw [e, ← z_mul_assoc] at h2
    exact h2
  · apply ceilDiv_le_of_le_mul (by decide +kernel)
    have h1 : 50 * total ≤ 100 * ceilDiv (50 * total) 100 := le_mul_ceilDiv (by decide +kernel)
    have h2 : 50 * total ≤ 50 * (2 * ceilDiv (50 * total) 100) := by
      rw [← z_mul_assoc]
      exact h1
    rw [Nat.one_mul]
    exact le_of_mul_le_mul (by decide +kernel) h2

/-- A two-thirds quorum is never smaller than a one-half quorum of the same body. -/
theorem two_thirds_quorum_ge_half_quorum (total a b : Nat)
    (ha : minQuorum (.fraction 2 3 true) total = some a)
    (hb : minQuorum (.fraction 1 2 true) total = some b) : b ≤ a := by
  apply roundUp_quorum_is_least 1 2 total b a hb
  cases total with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [Nat.one_mul]
    exact Nat.le_of_lt (two_thirds_quorum_exceeds_half (n + 1) a (Nat.succ_pos n) ha)

/-! ## Registry-wide theorems -/

theorem universitiesC_count : universitiesC.length = 20 := rfl

theorem universitiesC_body_count : allBodies.length = 64 := rfl

private theorem bodiesNonemptyCheck :
    universitiesC.all (fun u => decide (0 < u.governingBodies.length)) = true := rfl

/-- Every charter in the registry has at least one listed body. -/
theorem every_charter_has_a_body :
    ∀ u, u ∈ universitiesC → 0 < u.governingBodies.length :=
  fun u hu => of_decide_eq_true (all_true_of_mem bodiesNonemptyCheck u hu)

private theorem quorumsCheck :
    universitiesC.all (fun u => u.governingBodies.all (fun b => b.quorum.wellFormed)) = true :=
  rfl

/-- Every quorum in the registry has positive parameters and a fraction of at most one. -/
theorem all_body_quorums_positive :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies → b.quorum.Positive := by
  intro u hu b hb
  have hu' : u.governingBodies.all (fun b => b.quorum.wellFormed) = true :=
    all_true_of_mem quorumsCheck u hu
  exact positive_of_wellFormed b.quorum (all_true_of_mem hu' b hb)

/-- Every fractional quorum in the registry can be met by the body's own membership, at
every membership size. -/
theorem registry_fraction_quorums_le_total :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up →
      ∀ total q, minQuorum b.quorum total = some q → q ≤ total := by
  intro u hu b hb num den up hq total q h
  have hp := all_body_quorums_positive u hu b hb
  rw [hq] at hp h
  exact quorum_le_total_for_valid_fractions num den total q up hp.2 h

/-- `false` exactly for a fractional quorum that takes the integer part. -/
def UniQuorum.roundsUp : UniQuorum → Bool
  | .fraction _ _ up => up
  | _ => true

private theorem roundsUpCheck :
    universitiesC.all (fun u => u.governingBodies.all (fun b => b.quorum.roundsUp)) = true :=
  rfl

/-- Every fractional quorum in the registry rounds up. The charter may say "a fraction
being counted as one" or "not less than", or it may give a bare fraction (PIPS Board,
NUTECH Academic Council). In every case the quorum must reach the fraction. -/
theorem all_fraction_quorums_round_up :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up → up = true := by
  intro u hu b hb num den up hq
  have h := all_true_of_mem (all_true_of_mem roundsUpCheck u hu) b hb
  rw [hq] at h
  exact h

/-- For every fractional body in the registry and every membership size, `minQuorum` is
exactly the least head-count that reaches the fraction. -/
theorem registry_fraction_quorums_least :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ num den up, b.quorum = .fraction num den up →
      ∀ total q, minQuorum b.quorum total = some q →
        num * total ≤ den * q ∧ ∀ k, num * total ≤ den * k → q ≤ k := by
  intro u hu b hb num den up hq total q h
  have hup := all_fraction_quorums_round_up u hu b hb num den up hq
  rw [hq, hup] at h
  exact ⟨roundUp_quorum_reaches_fraction num den total q h,
    fun k hk => roundUp_quorum_is_least num den total q k h hk⟩

private theorem vcTermsCheck :
    universitiesC.all (fun u => optAll (fun t => decide (1 ≤ t ∧ t ≤ 5)) u.vcTermYears) = true :=
  rfl

/-- Every stated chief-executive term is positive. -/
theorem all_vc_terms_positive :
    ∀ u, u ∈ universitiesC → ∀ t, u.vcTermYears = some t → 0 < t := by
  intro u hu t ht
  exact (of_decide_eq_true (optAll_some (all_true_of_mem vcTermsCheck u hu) ht)).1

/-- No charter gives its chief executive a term longer than five years. -/
theorem all_vc_terms_at_most_five :
    ∀ u, u ∈ universitiesC → ∀ t, u.vcTermYears = some t → t ≤ 5 := by
  intro u hu t ht
  exact (of_decide_eq_true (optAll_some (all_true_of_mem vcTermsCheck u hu) ht)).2

private theorem vcMaxTermsCheck :
    universitiesC.all (fun u => optAll (fun k => decide (1 ≤ k ∧ k ≤ 2)) u.vcMaxTerms) = true :=
  rfl

/-- Where a charter caps the number of terms, the cap is one or two. -/
theorem all_vc_term_caps_one_or_two :
    ∀ u, u ∈ universitiesC → ∀ k, u.vcMaxTerms = some k → 1 ≤ k ∧ k ≤ 2 := by
  intro u hu k hk
  exact of_decide_eq_true (optAll_some (all_true_of_mem vcMaxTermsCheck u hu) hk)

private theorem vcServiceCheck :
    universitiesC.all (fun u => optAll (fun y => decide (y ≤ 8)) (vcMaxServiceYears u)) = true :=
  rfl

/-- Where a charter caps total service, the cap is at most eight years. -/
theorem all_vc_max_service_at_most_eight :
    ∀ u, u ∈ universitiesC → ∀ y, vcMaxServiceYears u = some y → y ≤ 8 := by
  intro u hu y hy
  exact of_decide_eq_true (optAll_some (all_true_of_mem vcServiceCheck u hu) hy)

private theorem vcAgeCheck :
    universitiesC.all (fun u => optAll (fun a => decide (a = 65)) u.vcAgeLimit) = true := rfl

/-- The only chief-executive age limit found in the registry is sixty-five. -/
theorem all_vc_age_limits_are_sixty_five :
    ∀ u, u ∈ universitiesC → ∀ a, u.vcAgeLimit = some a → a = 65 := by
  intro u hu a ha
  exact of_decide_eq_true (optAll_some (all_true_of_mem vcAgeCheck u hu) ha)

private theorem memberTermsCheck :
    universitiesC.all (fun u => u.governingBodies.all
      (fun b => optAll (fun t => decide (2 ≤ t ∧ t ≤ 4)) b.memberTermYears)) = true := rfl

/-- Every stated member term lies between two and four years. This covers only the
ordinary term of continuing non-ex-officio members (`memberTermYears`). It ignores the
one- and two-year cohorts of inaugural Boards and Senates, the seat-specific terms in NIH
s. 5(3) and 6(3) and NSU para. 8(2), and the PAL s. 4(3) age-sixty-five cutoff. -/
theorem all_member_terms_between_two_and_four :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ t, b.memberTermYears = some t → 2 ≤ t ∧ t ≤ 4 := by
  intro u hu b hb t ht
  have hu' : u.governingBodies.all
      (fun b => optAll (fun t => decide (2 ≤ t ∧ t ≤ 4)) b.memberTermYears) = true :=
    all_true_of_mem memberTermsCheck u hu
  exact of_decide_eq_true (optAll_some (all_true_of_mem hu' b hb) ht)

private theorem meetingsCheck :
    universitiesC.all (fun u => u.governingBodies.all
      (fun b => optAll (fun m => decide (2 ≤ m ∧ m ≤ 4)) b.minMeetingsPerYear)) = true := rfl

/-- Every stated meeting minimum lies between two and four meetings a year. -/
theorem all_meeting_minimums_between_two_and_four :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ m, b.minMeetingsPerYear = some m → 2 ≤ m ∧ m ≤ 4 := by
  intro u hu b hb m hm
  have hu' : u.governingBodies.all
      (fun b => optAll (fun m => decide (2 ≤ m ∧ m ≤ 4)) b.minMeetingsPerYear) = true :=
    all_true_of_mem meetingsCheck u hu
  exact of_decide_eq_true (optAll_some (all_true_of_mem hu' b hb) hm)

private theorem noticeCheck :
    universitiesC.all (fun u => u.governingBodies.all
      (fun b => optAll (fun n => decide (n = 10)) b.noticeDays)) = true := rfl

/-- Every stated notice period is ten clear days, and every one applies to a special
meeting of a Board of Governors. -/
theorem all_notice_periods_are_ten_days :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      ∀ n, b.noticeDays = some n → n = 10 := by
  intro u hu b hb n hn
  have hu' : u.governingBodies.all (fun b => optAll (fun n => decide (n = 10)) b.noticeDays)
      = true := all_true_of_mem noticeCheck u hu
  exact of_decide_eq_true (optAll_some (all_true_of_mem hu' b hb) hn)

private theorem castingCheck :
    universitiesC.all (fun u => u.governingBodies.all
      (fun b => !b.hasCastingVote || b.minMeetingsPerYear.isSome)) = true := rfl

/-- Every body with a casting vote also has a stated minimum number of meetings.
`hasCastingVote` records only that a casting vote exists in the body, not who holds it. -/
theorem casting_vote_bodies_have_meeting_minimum :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      b.hasCastingVote = true → b.minMeetingsPerYear.isSome = true := by
  intro u hu b hb hc
  have hu' : u.governingBodies.all
      (fun b => !b.hasCastingVote || b.minMeetingsPerYear.isSome) = true :=
    all_true_of_mem castingCheck u hu
  have h : (!b.hasCastingVote || b.minMeetingsPerYear.isSome) = true :=
    all_true_of_mem hu' b hb
  rw [hc] at h
  exact h

private theorem noticeMeetingsCheck :
    universitiesC.all (fun u => u.governingBodies.all
      (fun b => !b.noticeDays.isSome || decide (b.minMeetingsPerYear = some 2))) = true := rfl

/-- A notice rule appears only on bodies that must meet at least twice a year. -/
theorem notice_bodies_meet_twice_a_year :
    ∀ u, u ∈ universitiesC → ∀ b, b ∈ u.governingBodies →
      b.noticeDays.isSome = true → b.minMeetingsPerYear = some 2 := by
  intro u hu b hb hn
  have hu' : u.governingBodies.all
      (fun b => !b.noticeDays.isSome || decide (b.minMeetingsPerYear = some 2)) = true :=
    all_true_of_mem noticeMeetingsCheck u hu
  have h : (!b.noticeDays.isSome || decide (b.minMeetingsPerYear = some 2)) = true :=
    all_true_of_mem hu' b hb
  rw [hn] at h
  exact of_decide_eq_true h

/-! ## Census -/

/-- How the 64 listed bodies fix their quorum: 44 by fraction, 13 by head-count, 6 not
at all, and 1 by strict majority. -/
theorem quorum_kind_census :
    countBodies (fun b => match b.quorum with | .fraction _ _ _ => true | _ => false) = 44 ∧
    countBodies (fun b => match b.quorum with | .fixedCount _ => true | _ => false) = 13 ∧
    countBodies (fun b => b.quorum == .delegated) = 6 ∧
    countBodies (fun b => b.quorum == .strictMajority) = 1 := by
  decide +kernel

/-- The fractions in use, all rounded up. Two of them (NUTECH Academic Council, PIPS
Board) are bare fractions read plainly as "at least" that fraction. -/
theorem fraction_census :
    countBodies (fun b => b.quorum == .fraction 1 2 true) = 28 ∧
    countBodies (fun b => b.quorum == .fraction 2 3 true) = 8 ∧
    countBodies (fun b => b.quorum == .fraction 50 100 true) = 4 ∧
    countBodies (fun b => b.quorum == .fraction 1 3 true) = 3 ∧
    countBodies (fun b => b.quorum == .fraction 51 100 true) = 1 ∧
    countBodies (fun b => match b.quorum with
      | .fraction _ _ false => true | _ => false) = 0 := by
  decide +kernel

/-- Twelve bodies have a casting vote and six have a notice rule. -/
theorem casting_and_notice_census :
    countBodies (fun b => b.hasCastingVote) = 12 ∧
    countBodies (fun b => b.noticeDays.isSome) = 6 := by
  decide +kernel

/-- Chief-executive terms: fourteen charters fix four years, one each fixes five, three
and one, and three fix none. -/
theorem head_term_census :
    countCharters (fun u => decide (u.vcTermYears = some 4)) = 14 ∧
    countCharters (fun u => decide (u.vcTermYears = some 5)) = 1 ∧
    countCharters (fun u => decide (u.vcTermYears = some 3)) = 1 ∧
    countCharters (fun u => decide (u.vcTermYears = some 1)) = 1 ∧
    countCharters (fun u => u.vcTermYears.isNone) = 3 := by
  decide +kernel

/-- Only four charters cap the number of terms, and only one sets an age limit. -/
theorem head_cap_census :
    countCharters (fun u => u.vcMaxTerms.isSome) = 4 ∧
    countCharters (fun u => u.vcAgeLimit.isSome) = 1 := by
  decide +kernel

/-- Apex-body quorums: seven charters use two-thirds, six use one-half (or fifty
percent), three use a fixed head-count, two fix none, and one each uses a strict
majority and one-third (PIPS, a bare fraction read as "at least"). -/
theorem apex_quorum_census :
    countCharters (fun u => (apexBody u).map (·.quorum) == some (.fraction 2 3 true)) = 7 ∧
    countCharters (fun u => (apexBody u).map (·.quorum) == some (.fraction 1 2 true)) = 2 ∧
    countCharters (fun u => (apexBody u).map (·.quorum) == some (.fraction 50 100 true)) = 4 ∧
    countCharters (fun u => match (apexBody u).map (·.quorum) with
      | some (UniQuorum.fixedCount _) => true | _ => false) = 3 ∧
    countCharters (fun u => (apexBody u).map (·.quorum) == some .delegated) = 2 ∧
    countCharters (fun u => (apexBody u).map (·.quorum) == some .strictMajority) = 1 ∧
    countCharters (fun u => (apexBody u).map (·.quorum) == some (.fraction 1 3 true)) = 1 := by
  decide +kernel

/-! ## Registry summary -/

/-- `(short name, chief-executive title, term, maximum service, number of bodies)`. The
maximum-service column is an outer bound, not a guaranteed tenure. For NMIP it is the
four-year term plus an extension "not exceeding four years" (s. 12(1)). For NIH it caps
the underlying Executive Director appointment, so a CEO designation made part-way
through that appointment does not restart it (s. 10(1), 10A(5), (7)). -/
def govSummary (u : UniversityCharter) : String × String × Option Nat × Option Nat × Nat :=
  (u.shortName, u.vcOrRectorTitle, u.vcTermYears, vcMaxServiceYears u, u.governingBodies.length)

theorem registry_summary :
    universitiesC.map govSummary =
      [ ("NIH", "Chief Executive Officer (an Executive Director)", some 4, some 8, 2),
        ("NIO", "Director General", none, none, 1),
        ("NIT", "Vice-Chancellor", some 4, some 8, 9),
        ("NMIP", "Director-General", some 4, some 8, 2),
        ("NSPP", "Rector", some 4, some 4, 1),
        ("NSU", "Vice-Chancellor", some 4, none, 8),
        ("NTU", "Rector", some 4, none, 2),
        ("FAST-NUCES", "Rector", some 4, none, 7),
        ("NUMS", "Vice-Chancellor", some 4, none, 2),
        ("NUML", "Rector", some 4, none, 2),
        ("NUP", "Rector", some 4, none, 7),
        ("NUST", "Rector", some 4, none, 2),
        ("NUTECH", "Rector", some 4, none, 3),
        ("NFC-IET", "Vice-Chancellor", some 4, none, 3),
        ("NIAS", "Vice-Chancellor", some 4, none, 4),
        ("PAF-AWCI", "President", none, none, 3),
        ("PAL", "Chairman of the Academy", some 3, none, 1),
        ("CPSP", "President", some 1, none, 1),
        ("PGI", "Vice-Chancellor", some 5, none, 3),
        ("PIPS", "Executive Director", none, none, 1) ] := rfl

/-- `(apex body, quorum rule, minimum meetings a year, casting vote)`. -/
def apexSummary (u : UniversityCharter) : Option (String × UniQuorum × Option Nat × Bool) :=
  (apexBody u).map (fun b => (b.bodyName, b.quorum, b.minMeetingsPerYear, b.hasCastingVote))

theorem apex_summary :
    universitiesC.map apexSummary =
      [ some ("Board of Governors", .fixedCount 5, some 4, true),
        some ("Board of Governors", .fixedCount 9, some 2, false),
        some ("Board of Governors", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .fixedCount 8, some 2, true),
        some ("Board of Governors", .delegated, none, false),
        some ("Senate", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .fraction 50 100 true, some 2, false),
        some ("Board of Trustees", .fraction 1 2 true, some 2, false),
        some ("Board of Governors", .fraction 1 2 true, some 2, true),
        some ("Board of Governors", .fraction 50 100 true, some 2, false),
        some ("Board of Governors", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .fraction 50 100 true, some 2, false),
        some ("Board of Governors", .fraction 50 100 true, some 2, false),
        some ("Senate", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .fraction 2 3 true, some 2, true),
        some ("Senate", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .strictMajority, some 2, false),
        some ("Council", .delegated, none, false),
        some ("Senate", .fraction 2 3 true, some 2, true),
        some ("Board of Governors", .fraction 1 3 true, some 3, true) ] := rfl

/-! ## Comparative and per-charter checks -/

/-- PGI has the longest stated chief-executive term (five years) and CPSP the shortest
(one year). -/
theorem longest_and_shortest_head_terms :
    pgi.vcTermYears = some 5 ∧ cpsp.vcTermYears = some 1 ∧
    ∀ u, u ∈ universitiesC → ∀ t, u.vcTermYears = some t → 1 ≤ t ∧ t ≤ 5 :=
  ⟨rfl, rfl, fun u hu t ht =>
    ⟨all_vc_terms_positive u hu t ht, all_vc_terms_at_most_five u hu t ht⟩⟩

/-- The four charters that cap total service. NIH, NIT and NMIP have an eight-year outer
bound and NSPP has four years (one non-extendable term). NIT allows one renewal of a
four-year term. NMIP allows a four-year term plus a discretionary extension "not
exceeding four years", which may be shorter. NIH's cap of two four-year terms governs the
Executive Director appointment from which the CEO is designated. -/
theorem capped_head_service :
    vcMaxServiceYears nih = some 8 ∧ vcMaxServiceYears nit = some 8 ∧
    vcMaxServiceYears nmip = some 8 ∧ vcMaxServiceYears nspp = some 4 ∧
    countCharters (fun u => (vcMaxServiceYears u).isSome) = 4 := by
  decide +kernel

/-- Years a chief executive can serve when appointed at a given age. The charter's cap on
total service is cut short by its age limit ("whichever is earlier"). With only an age
limit, the answer is the years left before that age. `none` only when the charter caps
neither. -/
def headServiceYears (u : UniversityCharter) (ageAtAppointment : Nat) : Option Nat :=
  match vcMaxServiceYears u, u.vcAgeLimit with
  | some y, some limit => some (min y (limit - ageAtAppointment))
  | some y, none => some y
  | none, some limit => some (limit - ageAtAppointment)
  | none, none => none

/-- `headServiceYears` is `none` exactly when the charter has neither a service cap nor
an age limit. -/
theorem headServiceYears_eq_none_iff (u : UniversityCharter) (age : Nat) :
    headServiceYears u age = none ↔ vcMaxServiceYears u = none ∧ u.vcAgeLimit = none := by
  unfold headServiceYears
  cases vcMaxServiceYears u with
  | some y =>
    cases u.vcAgeLimit with
    | some l => exact ⟨fun h => Option.noConfusion h, fun h => Option.noConfusion h.1⟩
    | none => exact ⟨fun h => Option.noConfusion h, fun h => Option.noConfusion h.1⟩
  | none =>
    cases u.vcAgeLimit with
    | some l => exact ⟨fun h => Option.noConfusion h, fun h => Option.noConfusion h.2⟩
    | none => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- A hypothetical charter with an age limit of sixty-five and no term cap, used to test
`headServiceYears`. It is not part of the registry. -/
def ageOnlyCharterExample : UniversityCharter :=
  { shortName := "example", act := "(hypothetical)", vcOrRectorTitle := "Rector",
    vcTermYears := none, vcMaxTerms := none, vcAgeLimit := some 65, governingBodies := [] }

/-- An age-only charter still bounds service. Appointed at sixty-four under a limit of
sixty-five, the head can serve one year. -/
theorem headServiceYears_age_only_example :
    vcMaxServiceYears ageOnlyCharterExample = none ∧
    headServiceYears ageOnlyCharterExample 64 = some 1 :=
  ⟨rfl, rfl⟩

/-- NSPP Rector: four years, or the years left before sixty-five if fewer. -/
theorem nspp_rector_service (age : Nat) :
    headServiceYears nspp age = some (min 4 (65 - age)) := rfl

/-- An NSPP Rector never serves more than the single four-year term. -/
theorem nspp_rector_service_le_four (age : Nat) : min 4 (65 - age) ≤ 4 :=
  z_min_le_left 4 (65 - age)

/-- An NSPP Rector appointed at sixty-one or younger can serve the full term. -/
theorem nspp_rector_full_term (age : Nat) (h : age ≤ 61) : min 4 (65 - age) = 4 := by
  have h4 : 4 ≤ 65 - age := sub_le_sub_left_of_le h 65
  rw [Nat.min_def, if_pos h4]

/-- An NSPP Rector appointed after sixty-one is cut short by the age limit. -/
theorem nspp_rector_cut_short (age : Nat) (h : 61 < age) : min 4 (65 - age) < 4 := by
  have h3 : 65 - age ≤ 3 := sub_le_sub_left_of_le h 65
  exact Nat.lt_of_le_of_lt (Nat.le_trans (z_min_le_right 4 (65 - age)) h3) (by decide +kernel)

/-- The NIH Board has nine members, so its fixed quorum of five is exactly a strict
majority. -/
theorem nih_board_quorum_is_strict_majority_of_nine :
    (apexBody nih).map (·.quorum) = some (.fixedCount 5) ∧
    minQuorum (.fixedCount 5) 9 = minQuorum .strictMajority 9 := by
  decide +kernel

/-- Chief-executive title, term and term cap, with the apex body's rules. -/
def headAndApex (u : UniversityCharter) :
    String × Option Nat × Option Nat × Option UniBodyGov :=
  (u.vcOrRectorTitle, u.vcTermYears, u.vcMaxTerms, apexBody u)

/-- NUST (1997), NUML (2000), NTU (2002) and NUTECH (2018) share one pattern: a Rector
with a four-year term and no cap, and a Board of Governors with a fifty-percent quorum,
two meetings a year, ten days' notice of special meetings, no member term and no casting
vote. NUML and NTU also copy NUST's Council of Regents. -/
theorem nust_pattern_shared :
    headAndApex nust = ("Rector", some 4, none,
      some (mkBody "Board of Governors" (.fraction 50 100 true) (some 2) (some 10) none false)) ∧
    headAndApex numl = headAndApex nust ∧ headAndApex ntu = headAndApex nust ∧
    headAndApex nutech = headAndApex nust ∧
    numl.governingBodies = nust.governingBodies ∧
    ntu.governingBodies = nust.governingBodies :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- NFC-IET (2012), PAF-AWCI (2021) and PGI (2023) have identical Senate, Syndicate and
Academic Council rules; NIT (2025) and NIAS (2026) use the same rules under a Board of
Governors. -/
theorem senate_pattern_shared :
    paf.governingBodies = nfc.governingBodies ∧ pgi.governingBodies = nfc.governingBodies ∧
    nit.governingBodies.take 3 = nias.governingBodies.take 3 ∧
    (nit.governingBodies.take 3).map (fun b => (b.quorum, b.minMeetingsPerYear,
        b.memberTermYears, b.hasCastingVote)) =
      nfc.governingBodies.map (fun b => (b.quorum, b.minMeetingsPerYear,
        b.memberTermYears, b.hasCastingVote)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- NSU is the only charter whose Syndicate needs two-thirds; the other seven
Syndicates need one-half. -/
theorem nsu_syndicate_is_the_only_two_thirds_syndicate :
    countBodies (fun b => b.bodyName == "Syndicate") = 8 ∧
    countBodies (fun b => b.bodyName == "Syndicate" && b.quorum == .fraction 1 2 true) = 7 ∧
    countBodies (fun b => b.bodyName == "Syndicate" && b.quorum == .fraction 2 3 true) = 1 ∧
    nsu.governingBodies[1]? =
      some (mkBody "Syndicate" (.fraction 2 3 true) (some 4) none (some 3) false) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- For a fifteen-member Syndicate: ten under NSU's rule, eight under the usual one. -/
theorem nsu_syndicate_example :
    minQuorum (.fraction 2 3 true) 15 = some 10 ∧ minQuorum (.fraction 1 2 true) 15 = some 8 :=
  ⟨rfl, rfl⟩

/-- The NUP Board may not exceed twenty-one members; at that size its two-thirds quorum
is fourteen. -/
theorem nup_board_quorum_at_maximum_size :
    (apexBody nup).map (·.quorum) = some (.fraction 2 3 true) ∧
    minQuorum (.fraction 2 3 true) 21 = some 14 := by
  decide +kernel

/-- Bounded check: `p` holds at every size from `0` to `n`. -/
def allUpTo (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && allUpTo p n

theorem allUpTo_spec {p : Nat → Bool} :
    ∀ {n : Nat}, allUpTo p n = true → ∀ k, k ≤ n → p k = true
  | 0, h, k, hk => by
    have hk0 : k = 0 := Nat.le_antisymm hk (Nat.zero_le k)
    rw [hk0]
    exact h
  | n + 1, h, k, hk => by
    have h' : (p (n + 1) && allUpTo p n) = true := h
    cases hp : p (n + 1) with
    | false => rw [hp] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hp] at h'
      cases Nat.lt_or_ge k (n + 1) with
      | inl hlt => exact allUpTo_spec h' k (Nat.le_of_lt_succ hlt)
      | inr hge =>
        have hkn : k = n + 1 := Nat.le_antisymm hk hge
        rw [hkn]
        exact hp

private theorem fiftyOneCheck :
    allUpTo (fun n => decide (n = 0 ∨
      minQuorum (.fraction 51 100 true) n = minQuorum .strictMajority n)) 50 = true := by
  decide +kernel

/-- For every committee of one to fifty members, NUP's "Fifty-one percent" quorum is
exactly a strict majority. -/
theorem fifty_one_percent_is_strict_majority_up_to_fifty (n : Nat) (hpos : 0 < n)
    (hle : n ≤ 50) :
    minQuorum (.fraction 51 100 true) n = minQuorum .strictMajority n := by
  cases of_decide_eq_true (allUpTo_spec fiftyOneCheck n hle) with
  | inl h0 => rw [h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | inr h => exact h

/-- At fifty-one members the two rules part: fifty-one percent needs 27, a strict
majority 26. -/
theorem fifty_one_percent_diverges_at_fifty_one :
    minQuorum (.fraction 51 100 true) 51 = some 27 ∧ minQuorum .strictMajority 51 = some 26 :=
  ⟨rfl, rfl⟩

/-- The two bare fractions in the registry, read plainly as "at least" the fraction.
The 22-seat PIPS Board needs 8, because 7 members fall short of one third (3 · 7 < 22).
A 25-member NUTECH Academic Council needs 13, because 12 falls short of one half
(2 · 12 < 25). Taking the integer part would give 7 and 12, which do not satisfy the
rule. -/
theorem bare_fraction_quorums :
    (apexBody pips).bind (fun b => minQuorum b.quorum 22) = some 8 ∧
    ¬ (1 * 22 ≤ 3 * 7) ∧
    (nutech.governingBodies[2]?).bind (fun b => minQuorum b.quorum 25) = some 13 ∧
    ¬ (1 * 25 ≤ 2 * 12) ∧
    minQuorum (.fraction 1 3 false) 22 = some 7 ∧ minQuorum (.fraction 1 2 false) 25 = some 12 :=
  ⟨rfl, by decide +kernel, rfl, by decide +kernel, rfl, rfl⟩

/-! ## Composition-qualified quorums

`minQuorum` gives only the head-count floor. These predicates state the three quorum
rules that also constrain who must be present. Each implies the floor recorded in the
registry, and each has a witness that reaches the floor but is not quorate. -/

/-- NIH s. 5(4): "five members of which at least three are members appointed under
clause (d) to (g)". `fromAtoC` counts members present from clauses (a)–(c), and
`fromDtoG` those from clauses (d)–(g). -/
def nihSearchQuorate (fromAtoC fromDtoG : Nat) : Bool :=
  decide (5 ≤ fromAtoC + fromDtoG) && decide (3 ≤ fromDtoG)

/-- NMIP s. 10(3): "Eight members of the Board including Chairman or Vice-Chairman". -/
def nmipBoardQuorate (present : Nat) (chairOrViceChairPresent : Bool) : Bool :=
  decide (8 ≤ present) && chairOrViceChairPresent

/-- NUP First Statutes para. 5(3): "Six members including at least one expert". -/
def nupSelectionQuorate (present expertsPresent : Nat) : Bool :=
  decide (6 ≤ present) && decide (1 ≤ expertsPresent)

/-- An NIH Search Committee quorum always reaches the registry's head-count floor. -/
theorem nih_search_quorate_reaches_floor (a d : Nat) (h : nihSearchQuorate a d = true) :
    (nih.governingBodies[1]?).bind (fun b => minQuorum b.quorum 7) = some 5 ∧
    5 ≤ a + d := by
  refine ⟨rfl, ?_⟩
  cases h5 : decide (5 ≤ a + d) with
  | false =>
    have h' : (decide (5 ≤ a + d) && decide (3 ≤ d)) = true := h
    rw [h5] at h'
    exact Bool.noConfusion h'
  | true => exact of_decide_eq_true h5

/-- Five NIH Search Committee members with only two from clauses (d)–(g) reach the
head-count but are not a quorum. Three from (a)–(c) and two from (d)–(g) is the
witness. -/
theorem nih_search_head_count_not_sufficient :
    3 + 2 = 5 ∧ nihSearchQuorate 3 2 = false ∧ nihSearchQuorate 2 3 = true :=
  ⟨rfl, rfl, rfl⟩

/-- An NMIP Board quorum always reaches the registry's head-count floor of eight. -/
theorem nmip_board_quorate_reaches_floor (n : Nat) (c : Bool)
    (h : nmipBoardQuorate n c = true) :
    (apexBody nmip).bind (fun b => minQuorum b.quorum n) = some 8 ∧ 8 ≤ n := by
  refine ⟨rfl, ?_⟩
  cases h8 : decide (8 ≤ n) with
  | false =>
    have h' : (decide (8 ≤ n) && c) = true := h
    rw [h8] at h'
    exact Bool.noConfusion h'
  | true => exact of_decide_eq_true h8

/-- Eight NMIP Board members with neither the Chairman nor the Vice-Chairman present
reach the head-count but are not a quorum. -/
theorem nmip_board_head_count_not_sufficient :
    nmipBoardQuorate 8 false = false ∧ nmipBoardQuorate 8 true = true :=
  ⟨rfl, rfl⟩

/-- An NUP Selection Board quorum always reaches the registry's head-count floor of six. -/
theorem nup_selection_quorate_reaches_floor (n e : Nat) (h : nupSelectionQuorate n e = true) :
    (nup.governingBodies[5]?).map (·.quorum) = some (.fixedCount 6) ∧ 6 ≤ n := by
  refine ⟨rfl, ?_⟩
  cases h6 : decide (6 ≤ n) with
  | false =>
    have h' : (decide (6 ≤ n) && decide (1 ≤ e)) = true := h
    rw [h6] at h'
    exact Bool.noConfusion h'
  | true => exact of_decide_eq_true h6

/-- Six NUP Selection Board members with no expert among them reach the head-count but are
not a quorum. -/
theorem nup_selection_head_count_not_sufficient :
    nupSelectionQuorate 6 0 = false ∧ nupSelectionQuorate 6 1 = true :=
  ⟨rfl, rfl⟩

/-- CPSP s. 10(1): expelling a Fellow for misconduct needs "not less than two-thirds of
the total number of members of the Council". For the twenty-member Council that is 14
votes, and 13 fall short. Expelling for any other reason (s. 10(2)) needs all twenty.
These are voting thresholds, not quorums, and are not encoded as body rules. -/
theorem cpsp_expulsion_votes :
    ceilDiv (2 * 20) 3 = 14 ∧ 2 * 20 ≤ 3 * 14 ∧ ¬ (2 * 20 ≤ 3 * 13) :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- The NMIP Executive Committee (s. 11) is listed with no quorum of its own, because the
Act leaves the conduct of its business to regulations (s. 24(2)(d)). -/
theorem nmip_executive_committee_delegated :
    nmip.governingBodies[1]? = some (mkBody "Executive Committee" .delegated none none none false) ∧
    ∀ total, (nmip.governingBodies[1]?).bind (fun b => minQuorum b.quorum total) = none :=
  ⟨rfl, fun _ => rfl⟩

/-- The Academy of Letters' strict-majority Board quorum is more than half at every
size, so any two quorate Board meetings share a member. -/
theorem pal_board_meetings_overlap (total q : Nat)
    (h : (apexBody pal).bind (fun b => minQuorum b.quorum total) = some q) : total < q + q := by
  have h' : minQuorum .strictMajority total = some q := h
  have h2 := strictMajority_exceeds_half total q h'
  rw [Nat.two_mul] at h2
  exact h2

/-- The CPSP Council has twenty members, but the Ordinance fixes no quorum for it; the
same holds for the NSPP Board. -/
theorem cpsp_and_nspp_fix_no_apex_quorum :
    (apexBody cpsp).bind (fun b => minQuorum b.quorum 20) = none ∧
    ∀ total, (apexBody nspp).bind (fun b => minQuorum b.quorum total) = none :=
  ⟨rfl, fun _ => rfl⟩

/-- Meeting intervals as yearly minimums: NIH's "once every three months" is four a
year, PIPS's "one meeting every four months" is three. -/
theorem meeting_interval_conversions :
    (apexBody nih).bind (·.minMeetingsPerYear) = some (floorDiv 12 3) ∧
    (apexBody pips).bind (·.minMeetingsPerYear) = some (floorDiv 12 4) :=
  ⟨rfl, rfl⟩

/-- FAST-NUCES is the only charter with two apex boards. Both need one-half and meet
twice a year, but only the Board of Governors has a casting vote and a notice rule. -/
theorem nuces_two_boards :
    nuces.governingBodies.take 2 =
      [ mkBody "Board of Trustees" (.fraction 1 2 true) (some 2) none (some 3) false,
        mkBody "Board of Governors" (.fraction 1 2 true) (some 2) (some 10) (some 3) true ] :=
  rfl

/-- NUP's Board is the only body that has a casting vote and a fixed quorum but no
stated member term, although s. 25(4) bars "two consecutive terms". -/
theorem nup_board_has_no_stated_term :
    (apexBody nup).map (·.memberTermYears) = some none ∧
    countBodies (fun b => b.hasCastingVote && b.memberTermYears.isNone) = 1 := by
  decide +kernel

end Statutes.FederalUniversitiesC
