import Godel.Procedures

/-! # Provincial Assemblies and Governors

Selected rules from Part IV of the Constitution of Pakistan (National Assembly,
14th ed.). Page numbers are physical PDF pages, not printed page numbers.
` | ` separates verbatim excerpts from the same page where necessary.

The model uses Art. 106's statutory seat allocations, not a count of sitting
members or a theory of vacancies. Clocks are elapsed from the triggering event
specified by each provision; calendar-counting conventions are not modeled.
-/

namespace Godel.Provincial

inductive Province where
  | balochistan | khyberPakhtunkhwa | punjab | sindh
  deriving DecidableEq, Repr

structure Seats where
  general : Nat
  women : Nat
  nonMuslims : Nat
  total : Nat
  deriving DecidableEq, Repr

def art106_1_text : ConstitutionalText :=
  { article := "Article 106(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 81
    verbatim := "Each Provincial Assembly shall consist of general seats and seats reserved for women and non-Muslims as specified herein below:- | General seats Women Non-Muslims Total | Balochistan 51 11 3 65 Khyber Pakhtunkhwa 115 26 4 145 Punjab 297 66 8 371 Sindh 130 29 9 168" }

def seats : Province → Seats
  | .balochistan => ⟨51, 11, 3, 65⟩
  | .khyberPakhtunkhwa => ⟨115, 26, 4, 145⟩
  | .punjab => ⟨297, 66, 8, 371⟩
  | .sindh => ⟨130, 29, 9, 168⟩

theorem seat_row_sums (p : Province) :
    (seats p).general + (seats p).women + (seats p).nonMuslims = (seats p).total := by
  cases p <;> rfl

/-- A sum across all four assemblies, not the size of a joint voting body. -/
theorem national_provincial_seat_total :
    (seats .balochistan).total + (seats .khyberPakhtunkhwa).total +
      (seats .punjab).total + (seats .sindh).total = 749 := rfl

/-! ## Advice and dissolution -/

def art105_1_text : ConstitutionalText :=
  { article := "Article 105(1) and proviso"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 80
    verbatim := "Subject to Constitution, in the performance of his functions, the Governor shall act on and in accordance with the advice of the Cabinet or the Chief Minister: Provided that within fifteen days the Governor may require the Cabinet or, as the case may be, the Chief Minister to reconsider such advice, whether generally or otherwise, and the Governor shall ,within ten days, act in accordance with the advice tendered after such reconsideration." }

/-- The second clock starts when reconsidered advice is tendered. This pair
does not impose a deadline on the Cabinet or Chief Minister's reconsideration. -/
def governorAdviceWindows : Nat × Nat := (15, 10)

def art48_1_text : ConstitutionalText :=
  { article := "Article 48(1) proviso"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 46
    verbatim := "Provided that within fifteen days the President may require the Cabinet or, as the case may be, the Prime Minister to reconsider such advice, either generally or otherwise, and the President shall , within ten days, act in accordance with the advice tendered after such reconsideration." }

theorem governor_advice_windows_match_president :
    governorAdviceWindows = (15, 10) ∧
    (clauseById "48.1").map (fun c => c.prov) =
      some (.adviceWindowRule .president governorAdviceWindows.1 governorAdviceWindows.2) := by
  decide +kernel

/-- No-confidence status at the moment the Chief Minister would give advice.
`clear` does not assert that any other prerequisites for holding office are met. -/
inductive DissolutionNoConfidence where
  | clear | noticeNotVotedOn | resolutionPassed
  deriving DecidableEq, Repr

def art112_1_text : ConstitutionalText :=
  { article := "Article 112(1) and Explanation"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 82
    verbatim := "The Governor shall dissolve the Provincial Assembly if so advised by the Chief Minister; and the Provincial Assembly shall, unless sooner dissolved, stand dissolved at the expiration of forty-eight hours after the Chief Minister has so advised. Explanation.–Reference in this Article to ‘Chief Minister’ shall not be construed to include reference to a Chief Minister against whom a notice of a resolution for a vote of no-confidence has been given in the Provincial Assembly but has not been voted upon or against whom a resolution for a vote of no-confidence has been passed." }

def dissolutionAdviceEligible : DissolutionNoConfidence → Bool
  | .clear => true
  | .noticeNotVotedOn | .resolutionPassed => false

def dissolutionAdviceHours : Nat := 48

/-- Automatic dissolution on advice if the Governor has not dissolved the
Assembly sooner. The discretionary path in Art. 112(2) is not modeled here. -/
def automaticallyDissolvedOnAdvice (status : DissolutionNoConfidence) (elapsedHours : Nat) : Bool :=
  dissolutionAdviceEligible status && decide (dissolutionAdviceHours ≤ elapsedHours)

theorem pending_or_passed_no_confidence_blocks_advised_dissolution (elapsedHours : Nat) :
    automaticallyDissolvedOnAdvice .noticeNotVotedOn elapsedHours = false ∧
    automaticallyDissolvedOnAdvice .resolutionPassed elapsedHours = false :=
  ⟨rfl, rfl⟩

def art58_1_text : ConstitutionalText :=
  { article := "Article 58(1) and Explanation"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 53
    verbatim := "The President shall dissolve the National Assembly if so advised by the Prime Minister; and the National Assembly shall, unless sooner dissolved, stand dissolved at the expiration of forty-eight hours after the Prime Minister has so advised. Explanation.- Reference in this Article to “Prime Minister” shall not be construed to include reference to a Prime Minister against whom a notice of a resolution for a vote of no-confidence has been given in the National Assembly but has not been voted upon or against whom such a resolution has been passed or who is continuing in office after his resignation or after the dissolution of the National Assembly." }

/-- The automatic deadlines match. Art. 58's Explanation also names a Prime
Minister continuing after resignation or dissolution, unlike Art. 112. -/
theorem dissolution_clock_matches_federal :
    automaticallyDissolvedOnAdvice .clear 47 = false ∧
    automaticallyDissolvedOnAdvice .clear 48 = true ∧
    deadlineOf "58.1" = some (dissolutionAdviceHours, .hours, true) := by
  decide +kernel

/-! ## Term, sessions, requisitions, and voting thresholds -/

def art107_text : ConstitutionalText :=
  { article := "Article 107"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 82
    verbatim := "A Provincial Assembly shall, unless sooner dissolved, continue for a term of five years from the day of its first meeting and shall stand dissolved at the expiration of its term." }

/-- Term in years from the first meeting, unless sooner dissolved. -/
def assemblyTermYears : Nat := 5

/-- Automatic dissolution by expiration of the term; earlier grounds such as
Art. 112 are not tested by this clock. -/
def assemblyDissolvedByTerm (elapsedYears : Nat) : Bool := decide (assemblyTermYears ≤ elapsedYears)

theorem assembly_dissolves_at_five_year_term_end :
    assemblyTermYears = 5 ∧
    assemblyDissolvedByTerm 4 = false ∧ assemblyDissolvedByTerm 5 = true := by
  decide +kernel

def art127_text : ConstitutionalText :=
  { article := "Article 127, paragraphs (a) and (g)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 89
    verbatim := "Subject to the Constitution, the provisions of clauses (2) to (8) of Article 53, clauses (2) and (3) of Article 54, Article 55, Articles 63 to 67, Article 69, Article 77, Article 87 and Article 88 shall apply to and in relation to a Provincial Assembly or a committee or members thereof or the Provincial Government, but so that – (a) any reference in those provisions to Majlis-e-Shoora (Parliament), a House or the National Assembly shall be read as a reference to the Provincial Assembly; | (g) the said clause (2) of Article 54 shall have effect as if, in the proviso thereto, for the words “one hundred and thirty” the words one hundred were substituted." }

def art54_2_text : ConstitutionalText :=
  { article := "Article 54(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 51
    verbatim := "There shall be at least three sessions of the National Assembly every year, and not more than one hundred and twenty days shall intervene between the last sitting of the Assembly in one session and the date appointed for its first sitting in the next session: Provided that the National Assembly shall meet for not less than one hundred and thirty working days in each year." }

/-- Minimum annual sessions, maximum intervening days between the last sitting
and the next appointed first sitting, and minimum annual working days.
The model does not compute working days from a calendar. -/
def assemblySessionQuota : Nat × Nat × Nat := (3, 120, 100)

theorem provincial_and_federal_session_quotas :
    assemblySessionQuota = (3, 120, 100) ∧ sessionQuotaOf "54.2" = some (3, 120, 130) := by
  decide +kernel

def art54_3_text : ConstitutionalText :=
  { article := "Article 54(3), applied by Article 127"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 51
    verbatim := "On a requisition signed by not less than one-fourth of the total membership of the National Assembly, the Speaker shall summon the National Assembly to meet, at such time and place as he thinks fit, within fourteen days of the receipt of the requisition; and when the Speaker has summoned the Assembly only he may prorogue it." }

/-- Sponsor quota, days from receipt to summoning the Assembly to meet, and
the only actor who may prorogue the resulting sitting. -/
def assemblyRequisitionRule : Quota × Nat × Actor := (oneQuarter, 14, .speaker)

def art130_4_text : ConstitutionalText :=
  { article := "Article 130(4), first poll"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 91
    verbatim := "The Chief Minsiter shall be elected by the votes of the majority of the total membership of the Provincial Assembly: Provided that, if no member secures such majority in the first poll, a second poll shall be held between the members who secure the two highest numbers of votes in the first poll and the member who secures a majority of votes of the members present and voting shall be declared to have been elected as Chief Minister:" }

/-- Applies only to the first poll; the subsequent-poll procedure in
Art. 130(4) uses a different denominator. -/
def chiefMinisterFirstPollQuota : Quota := majority

def art239_4_text : ConstitutionalText :=
  { article := "Article 239(4)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 173
    verbatim := "A Bill to amend the Constitution which would have the effect of altering the limits of a Province shall not be presented to the President for assent unless it has been passed by the Provincial Assembly of that Province by the votes of not less than two-thirds of its total membership." }

def boundaryAmendmentConsentQuota : Quota := twoThirds

def art136_1_text : ConstitutionalText :=
  { article := "Article 136(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 93
    verbatim := "A resolution for a vote of no-confidence moved by not less than twenty per centum of the total membership of the Provincial Assembly may be passed against the Chief Minister by the Provincial Assembly." }

/-- Art. 136 has only clauses (1)–(3). It does not include the restriction
on moving a resolution during consideration of budget demands in Art. 95(3). -/
def noConfidenceMotionQuota : Quota := oneFifth

def art136_2_text : ConstitutionalText :=
  { article := "Article 136(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 93
    verbatim := "A resolution referred to in clause (1) shall not be voted upon before the expiration of three days, or later than seven days, from the day on which such resolution is moved in the Provincial Assembly." }

def noConfidenceVotingWindow : Nat × Nat := (3, 7)

theorem no_confidence_voting_window_matches_federal :
    noConfidenceVotingWindow = (3, 7) ∧
    noConfidenceVotingWindow.2 - noConfidenceVotingWindow.1 = 4 ∧
    windowOf "95.2" = some noConfidenceVotingWindow := by
  decide +kernel

def art136_3_text : ConstitutionalText :=
  { article := "Article 136(3)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 93
    verbatim := "If the resolution referred to in clause (1) is passed by a majority of the total membership of the Provincial Assembly, the Chief Minister shall cease to hold office." }

def noConfidencePassageQuota : Quota := majority

/-- Tests the Art. 136 conditions for removal of the Chief Minister; both
counts are relative to total membership, not to members present and voting. -/
def noConfidenceRemoves (p : Province) (movers elapsedDays ayes : Nat) : Bool :=
  let total := (seats p).total
  decide (movers ≤ total) && noConfidenceMotionQuota.metBy movers total &&
    decide (noConfidenceVotingWindow.1 ≤ elapsedDays ∧ elapsedDays ≤ noConfidenceVotingWindow.2) &&
    decide (ayes ≤ total) && noConfidencePassageQuota.metBy ayes total

/-- Order: move no confidence, requisition, elect on the first poll, remove
by no confidence, consent to a constitutional boundary amendment. -/
def voteThresholds (p : Province) : Nat × Nat × Nat × Nat × Nat :=
  let total := (seats p).total
  (noConfidenceMotionQuota.minVotes total, assemblyRequisitionRule.1.minVotes total,
    chiefMinisterFirstPollQuota.minVotes total, noConfidencePassageQuota.minVotes total,
    boundaryAmendmentConsentQuota.minVotes total)

theorem balochistan_vote_thresholds : voteThresholds .balochistan = (13, 17, 33, 33, 44) := rfl
theorem khyber_pakhtunkhwa_vote_thresholds :
    voteThresholds .khyberPakhtunkhwa = (29, 37, 73, 73, 97) := rfl
theorem punjab_vote_thresholds : voteThresholds .punjab = (75, 93, 186, 186, 248) := rfl
theorem sindh_vote_thresholds : voteThresholds .sindh = (34, 42, 85, 85, 112) := rfl

/-- Every minimum fits in the relevant assembly; it passes, and every
nonnegative count strictly below it fails the underlying quota check. -/
theorem provincial_thresholds_are_attainable_and_minimal (p : Province) :
    ([noConfidenceMotionQuota, assemblyRequisitionRule.1, chiefMinisterFirstPollQuota,
        noConfidencePassageQuota, boundaryAmendmentConsentQuota].all fun q =>
      let total := (seats p).total
      let m := q.minVotes total
      decide (m ≤ total) && q.metBy m total && (List.range m).all (fun v => !q.metBy v total)) =
      true := by
  cases p <;> decide +kernel

theorem no_confidence_quota_and_window_boundaries (p : Province) :
    let minMovers := noConfidenceMotionQuota.minVotes (seats p).total
    let minAyes := noConfidencePassageQuota.minVotes (seats p).total
    noConfidenceRemoves p minMovers 3 minAyes = true ∧
    noConfidenceRemoves p minMovers 7 minAyes = true ∧
    noConfidenceRemoves p (minMovers - 1) 3 minAyes = false ∧
    noConfidenceRemoves p minMovers 3 (minAyes - 1) = false ∧
    noConfidenceRemoves p minMovers 2 minAyes = false ∧
    noConfidenceRemoves p minMovers 8 minAyes = false := by
  cases p <;> decide +kernel

/-! ## Assent to provincial Bills -/

def art116_2_text : ConstitutionalText :=
  { article := "Article 116(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 84
    verbatim := "When a Bill is presented to the Governor for assent, the Governor shall, within ten days,– (a) assent to the Bill; or (b) in the case of a Bill other than a Money Bill, return the Bill to the Provincial Assembly with a message requesting that the Bill, or any specified provision thereof, be reconsidered and that any amendment specified in the message be considered." }

def firstAssentDays : Nat := 10

def mayAssentOnFirstPresentation (elapsedDays : Nat) : Bool :=
  decide (elapsedDays ≤ firstAssentDays)

/-- Whether a return (with the required message) is allowed at the first
presentation. Assent is available to both kinds of Bill within the same limit. -/
def mayReturnBill (isMoney : Bool) (elapsedDays : Nat) : Bool :=
  !isMoney && mayAssentOnFirstPresentation elapsedDays

theorem money_bill_cannot_be_returned (elapsedDays : Nat) :
    mayReturnBill true elapsedDays = false := rfl

def art116_3_start_text : ConstitutionalText :=
  { article := "Article 116(3), opening"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 84
    verbatim := "When the Governor has returned a Bill to the Provincial Assembly, it shall be reconsidered by the Provincial" }

def art116_3_end_text : ConstitutionalText :=
  { article := "Article 116(3), continuation"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 85
    verbatim := "Assembly and, if it is again passed, with or without amendment, by the Provincial Assembly, by the votes of the majority of the members of the Provincial Assembly present and voting, it shall be again presented to the Governor and the Governor shall give his assent within ten days, failing which such assent shall be deemed to have been given." }

def repassageQuota : Quota := presentMajority

def secondAssentDays : Nat := 10

/-- The clock starts on re-presentation after a valid Art. 116(3) repassage.
There is no deemed-assent rule in the first window, and no bound here on the
time spent in the Assembly between return and re-presentation. -/
def assentDeemedOnRePresentation (assentedInTime : Bool) (elapsedDays : Nat) : Bool :=
  !assentedInTime && decide (secondAssentDays ≤ elapsedDays)

theorem governor_assent_windows :
    firstAssentDays = 10 ∧ secondAssentDays = 10 ∧
    mayAssentOnFirstPresentation 10 = true ∧ mayAssentOnFirstPresentation 11 = false ∧
    mayReturnBill false 10 = true ∧ mayReturnBill false 11 = false ∧
    assentDeemedOnRePresentation false 9 = false ∧
    assentDeemedOnRePresentation false 10 = true ∧
    assentDeemedOnRePresentation true 10 = false := by
  decide +kernel

/-! ## Ordinances -/

def art128_1_text : ConstitutionalText :=
  { article := "Article 128(1)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 89
    verbatim := "The Governor may, except when the Provincial Assembly is in session, if satisfied that circumstances exist which render it necessary to take immediate action, make and promul-gate an Ordinance as the circumstances may require." }

def mayPromulgateOrdinance (assemblyInSession governorSatisfiedOfUrgency : Bool) : Bool :=
  !assemblyInSession && governorSatisfiedOfUrgency

theorem provincial_ordinance_barred_in_session (governorSatisfiedOfUrgency : Bool) :
    mayPromulgateOrdinance true governorSatisfiedOfUrgency = false := rfl

structure OrdState where
  active : Bool
  extensions : Nat
  totalDays : Nat
  deriving DecidableEq, Repr

inductive OrdAction where
  | extendByAssembly | disapproveByAssembly | withdrawByGovernor | expire
  deriving DecidableEq, Repr

def art128_2_text : ConstitutionalText :=
  { article := "Article 128(2)"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 90
    verbatim := "An Ordinance promulgated under this Article shall have the same force and effect as an Act of the Provincial Assembly and shall be subject to like restrictions as the power of the Provincial Assembly to make laws, but every such Ordinance– (a) shall be laid before the Provincial Assembly and shall stand repealed at the expiration of ninety days from its promulgation or, if before the expiration of that period a resolution disapproving it is passed by the Assembly, upon the passing of that resolution : Provided that the Provincial Assembly may by a resolution extend the Ordinance for a further period of ninety days and it shall stand repealed at the expiration of the extended period, or if before the expiration of that period a resolution disapproving it is passed by the Assembly, upon the passing of that resolution: Provided further that extension for a further period may be made only once. (b) may be withdrawn at any time by the Governor." }

def provincialOrdPeriodDays : Nat := 90

def provincialOrdMaxExtensions : Nat := 1

def provincialOrdMaxDays : Nat := (provincialOrdMaxExtensions + 1) * provincialOrdPeriodDays

def initialOrdState : OrdState := ⟨true, 0, provincialOrdPeriodDays⟩

/-- `totalDays` is the authorized lifespan ceiling since promulgation, not
elapsed or actual days in force. Laying is required by Art. 128(2)(a), but is
not a transition in this lifespan model. Inputs represent duly passed
resolutions and timely actions; `expire` represents reaching the current
ceiling. Subsequent legislation is not an extension of this Ordinance. -/
def ordStep (s : OrdState) (action : OrdAction) : Option OrdState :=
  if s.active then
    match action with
    | .extendByAssembly =>
      if s.extensions < provincialOrdMaxExtensions then
        some { s with extensions := s.extensions + 1, totalDays := s.totalDays + provincialOrdPeriodDays }
      else none
    | .disapproveByAssembly | .withdrawByGovernor | .expire => some { s with active := false }
  else none

inductive OrdReach : OrdState → OrdState → Prop where
  | refl (s : OrdState) : OrdReach s s
  | step {s t u : OrdState} {action : OrdAction} :
      ordStep s action = some t → OrdReach t u → OrdReach s u

private theorem ord_reach_preserves_lifespan {s t : OrdState} (h : OrdReach s t) :
    (s.extensions ≤ provincialOrdMaxExtensions ∧
      s.totalDays = (s.extensions + 1) * provincialOrdPeriodDays) →
    (t.extensions ≤ provincialOrdMaxExtensions ∧
      t.totalDays = (t.extensions + 1) * provincialOrdPeriodDays) := by
  induction h with
  | refl _ => exact fun h => h
  | @step x y z action hstep _ ih =>
    intro ⟨hcount, hdays⟩
    apply ih
    rcases x with ⟨active, count, days⟩
    cases active
    · exact Option.noConfusion hstep
    · cases action with
      | extendByAssembly =>
        change (if count < provincialOrdMaxExtensions then
          some (⟨true, count + 1, days + provincialOrdPeriodDays⟩ : OrdState) else none) =
            some y at hstep
        by_cases hlt : count < provincialOrdMaxExtensions
        · rw [if_pos hlt] at hstep
          cases hstep
          refine ⟨hlt, ?_⟩
          change days = (count + 1) * provincialOrdPeriodDays at hdays
          change days + provincialOrdPeriodDays = (count + 1 + 1) * provincialOrdPeriodDays
          rw [hdays]
          exact (Nat.succ_mul (count + 1) provincialOrdPeriodDays).symm
        · rw [if_neg hlt] at hstep; exact Option.noConfusion hstep
      | disapproveByAssembly | withdrawByGovernor | expire =>
        cases hstep
        exact ⟨hcount, hdays⟩

theorem provincial_ordinance_lifespan_bounded_180 {s : OrdState}
    (h : OrdReach initialOrdState s) :
    s.extensions ≤ 1 ∧ s.totalDays ≤ 180 := by
  obtain ⟨hcount, hdays⟩ := ord_reach_preserves_lifespan h (by decide +kernel)
  exact ⟨hcount, hdays ▸ Nat.mul_le_mul_right provincialOrdPeriodDays (Nat.add_le_add_right hcount 1)⟩

theorem provincial_ordinance_180_is_reachable :
    OrdReach initialOrdState ⟨true, 1, 180⟩ :=
  .step (action := .extendByAssembly) rfl (.refl _)

def art89_2_start_text : ConstitutionalText :=
  { article := "Article 89(2)(a)(i)–(ii), limits"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 73
    verbatim := "one hundred and twenty days from its promulgation | the National Assembly may by a resolution extend the Ordinance for a further period of one hundred and twenty days | Provided further that extension for further period may be made only once; | either House may by a resolution extend it for a further period of one hundred and twenty days" }

def art89_2_end_text : ConstitutionalText :=
  { article := "Article 89(2)(a)(ii), further proviso"
    pdfFile := "constitution/6926e060076ed_467-4c33e1a857bd.pdf"
    pdfPage := 74
    verbatim := "Provided further that extension for a further period may be made only once;" }

theorem provincial_ordinance_max_180_strictly_below_federal_240 (isMoney : Bool) :
    provincialOrdMaxDays = 180 ∧
    (ordMaxExtensions isMoney + 1) * ordPeriodDays isMoney = 240 ∧
    provincialOrdMaxDays < (ordMaxExtensions isMoney + 1) * ordPeriodDays isMoney := by
  rw [ordMaxExtensions_eq, ordPeriodDays_eq]
  decide +kernel

end Godel.Provincial
