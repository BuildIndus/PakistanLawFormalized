import Godel.Constitution2025

/-! Executable constitutional procedures derived directly from the typed
`Provision` entries in `pakistan2025Clauses` (single source of truth).

1. Direct typed extraction from `pakistan2025Clauses`
2. Presidential impeachment (`Art. 47(2), (8)`)
3. National Assembly requisition shield and ordinance promulgation (`Arts. 54(3), 89(1)`)
4. Legislative assent and return (`Art. 75(1)–(2)` and the `Art. 239` limit)
5. Constitutional clock and quota consistency
6. Binding precedent hierarchy (`Art. 189(1)–(2)`)
7. Immunity and five-star rank scope (`Arts. 243(7)–(9), 248(2)–(3)`)
8. Ordinance laying, disapproval, and single-extension cap (`Art. 89(2)`)
9. JCP membership during dissolution and defection (`Arts. 175A(2)(vii) proviso, 63A(1)(b)`) -/

namespace Godel

structure ConstitutionalText where
  article  : String
  pdfFile  : String
  pdfPage  : Nat
  verbatim : String
  deriving Repr, DecidableEq

private def naConstitutionPdf : String :=
  "constitution/6926e060076ed_467-4c33e1a857bd.pdf"

private theorem decide_eq_true_iff_prop (p : Prop) [Decidable p] :
    decide p = true ↔ p := by
  by_cases h : p
  · exact ⟨fun _ => h, fun _ => decide_eq_true h⟩
  · exact ⟨fun hd => absurd (of_decide_eq_true hd) h, fun hp => absurd hp h⟩

private theorem mul_ge_const_iff {k m c v : Nat} (hk : 0 < k) (hc : c = m * k) :
    c ≤ v * k ↔ m ≤ v := by
  rw [hc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hk, fun h => Nat.mul_le_mul_right k h⟩

private theorem le_zero_add {a b : Nat} (h : a ≤ b) : 0 + a ≤ b := by
  rw [Nat.zero_add]; exact h

private theorem le_add_ten {a b : Nat} (ha : a ≤ 10) (hb : b ≤ 10) : a + b ≤ 20 :=
  Nat.add_le_add ha hb

/-! ## 1. Direct typed extraction from `pakistan2025Clauses` -/

def clauseById (id : String) : Option Clause :=
  pakistan2025Clauses.find? (fun c => c.id == id)

def voteQuotaOf (id : String) : Option (BodyChoice × Quota) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .voteRule _ body q => some (body, q)
    | _ => none
  | none => none

def requisitionOf (id : String) : Option (BodyChoice × Quota × Nat × Actor) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .requisitionRule body q days prorogueBy => some (body, q, days, prorogueBy)
    | _ => none
  | none => none

def deadlineOf (id : String) : Option (Nat × TimeUnit × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .deadlineRule _ _ amt unit deemed => some (amt, unit, deemed)
    | _ => none
  | none => none

def windowOf (id : String) : Option (Nat × Nat) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .windowRule _ lo hi => some (lo, hi)
    | _ => none
  | none => none

def sessionQuotaOf (id : String) : Option (Nat × Nat × Nat) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .sessionQuota _ minSess maxGap minWork => some (minSess, maxGap, minWork)
    | _ => none
  | none => none

def bodyTotal : BodyChoice → Option Nat
  | .na => some NA_TOTAL
  | .senate => some SENATE_TOTAL
  | .jointSitting => some JOINT_TOTAL
  | .jcp => some JCP_TOTAL
  | .specialCommittee => some SPECIAL_COMM_TOTAL
  | .eitherHouse => none
  | .bothHouses => none
  | .provincialAssembly => none

theorem clause_47_2_typed :
    voteQuotaOf "47.2" = some (.eitherHouse, notLessThanHalf) := by decide +kernel
theorem clause_47_8_typed :
    voteQuotaOf "47.8" = some (.jointSitting, twoThirds) := by decide +kernel
theorem clause_54_3_typed :
    requisitionOf "54.3" = some (.na, oneQuarter, 14, .speaker) := by decide +kernel
theorem clause_75_1_typed :
    deadlineOf "75.1" = some (10, .days, false) := by decide +kernel
theorem clause_75_2_typed :
    deadlineOf "75.2" = some (10, .days, true) := by decide +kernel
theorem clause_95_1_typed :
    voteQuotaOf "95.1" = some (.na, oneFifth) := by decide +kernel
theorem clause_95_2_typed :
    windowOf "95.2" = some (3, 7) := by decide +kernel
theorem clause_95_4_typed :
    voteQuotaOf "95.4" = some (.na, majority) := by decide +kernel
theorem clause_54_2_typed :
    sessionQuotaOf "54.2" = some (3, 120, 130) := by decide +kernel
theorem clause_224_1_typed :
    deadlineOf "224.1" = some (60, .days, false) := by decide +kernel
theorem clause_224_2_typed :
    deadlineOf "224.2" = some (90, .days, false) := by decide +kernel
theorem clause_48_5_a_typed :
    deadlineOf "48.5.a" = some (90, .days, false) := by decide +kernel
theorem clause_232_7_typed :
    deadlineOf "232.7" = some (2, .months, false) := by decide +kernel
theorem clause_232_8_typed :
    deadlineOf "232.8" = some (4, .months, false) := by decide +kernel

/-- Every typed `voteRule` and `requisitionRule` in `pakistan2025Clauses` whose
denominator is fixed in `Constitution2025.lean` has an attainable, exact least
passing vote count (`minVotes`). -/
theorem all_typed_clause_quotas_valid :
    pakistan2025Clauses.all (fun c =>
      match c.prov with
      | .voteRule _ body q =>
        if q.base == .presentAndVoting then true
        else match bodyTotal body with
        | some total =>
          let n := q.minVotes total
          decide (n ≤ total) && q.metBy n total && (List.range n).all (fun v => !q.metBy v total)
        | none =>
          if body == .eitherHouse then
            let nNA := q.minVotes NA_TOTAL
            let nSen := q.minVotes SENATE_TOTAL
            decide (nNA ≤ NA_TOTAL) && q.metBy nNA NA_TOTAL &&
              (List.range nNA).all (fun v => !q.metBy v NA_TOTAL) &&
              decide (nSen ≤ SENATE_TOTAL) && q.metBy nSen SENATE_TOTAL &&
              (List.range nSen).all (fun v => !q.metBy v SENATE_TOTAL)
          else true
      | .requisitionRule body q _ _ =>
        match bodyTotal body with
        | some total =>
          let n := q.minVotes total
          decide (n ≤ total) && q.metBy n total && (List.range n).all (fun v => !q.metBy v total)
        | none => true
      | _ => true) = true := by decide +kernel

/-- Art. 47(2) ("not less than one-half") is strictly lower than Art. 95(4)
("majority of the total membership"): 168 < 169 in the NA and 48 < 49 in the Senate. -/
theorem impeach_notice_strictly_below_majority :
    notLessThanHalf.minVotes NA_TOTAL < majority.minVotes NA_TOTAL ∧
    notLessThanHalf.minVotes SENATE_TOTAL < majority.minVotes SENATE_TOTAL := by
  decide +kernel

/-! ## 2. Presidential Impeachment (`Art. 47(2), (8)`) -/

def art47_2_text : ConstitutionalText :=
  { article := "Article 47(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 45
    verbatim := "Not less than one-half of the total membership of either House may give to the Speaker of the National Assembly or, as the case may be, the Chairman written notice of its intention to move a resolution for the removal of, or, as the case may be, to impeach, the President; and such notice shall set out the particulars of his incapacity or of the charge against him." }

def art47_8_text : ConstitutionalText :=
  { article := "Article 47(8)"
    pdfFile := naConstitutionPdf
    pdfPage := 46
    verbatim := "If, after consideration of the result of the investigation, if any, a resolution is passed at the joint sitting by the votes of not less than two-thirds of the total membership of Majlis-e-Shoora (Parliament) declaring that the President is unfit to hold the office due to incapacity or is guilty of violating the Constitution or of gross misconduct, the President shall cease to hold office immediately on the passing of the resolution." }

inductive ImpeachState where
  | none
  | noticed (byHouse : BodyChoice)
  | removed
  deriving DecidableEq, Repr, Inhabited

inductive ImpeachAction where
  | giveNoticeNA
  | giveNoticeSenate
  | voteRemoveJoint
  deriving DecidableEq, Repr, Inhabited

/-- Vote-threshold gate for `47.2`: restricts strictly to the two Houses of Parliament
(`.na` or `.senate`) and enforces `votes ≤ total`. Models numeric notice eligibility
(assuming substantive grounds, particulars, and notice delivery under Art. 47(1)–(7)). -/
def impeachNoticeMet (house : BodyChoice) (votes : Nat) : Bool :=
  match voteQuotaOf "47.2", house with
  | some (.eitherHouse, q), .na => decide (votes ≤ NA_TOTAL) && q.metBy votes NA_TOTAL
  | some (.eitherHouse, q), .senate => decide (votes ≤ SENATE_TOTAL) && q.metBy votes SENATE_TOTAL
  | _, _ => false

/-- Vote-threshold gate for `47.8` (joint sitting): enforces `jointVotes ≤ JOINT_TOTAL`. -/
def impeachRemoveMet (jointVotes : Nat) : Bool :=
  match voteQuotaOf "47.8" with
  | some (.jointSitting, q) => decide (jointVotes ≤ JOINT_TOTAL) && q.metBy jointVotes JOINT_TOTAL
  | _ => false

theorem impeachNoticeMet_rejects_non_houses (v : Nat) :
    impeachNoticeMet .jcp v = false ∧
    impeachNoticeMet .jointSitting v = false ∧
    impeachNoticeMet .specialCommittee v = false := by
  unfold impeachNoticeMet
  rw [clause_47_2_typed]
  exact ⟨rfl, rfl, rfl⟩

def impeachStep (naVotes senVotes : Nat) (s : ImpeachState) (a : ImpeachAction) : Option ImpeachState :=
  match s, a with
  | .none, .giveNoticeNA =>
    if impeachNoticeMet .na naVotes then some (.noticed .na) else none
  | .none, .giveNoticeSenate =>
    if impeachNoticeMet .senate senVotes then some (.noticed .senate) else none
  | .noticed _, .voteRemoveJoint =>
    if decide (naVotes ≤ NA_TOTAL) && decide (senVotes ≤ SENATE_TOTAL) &&
        impeachRemoveMet (naVotes + senVotes) then some .removed else none
  | _, _ => none

theorem impeachStep_rejects_impossible_house_tally :
    impeachStep 380 50 (.noticed .senate) .voteRemoveJoint = none := by decide +kernel

inductive ImpeachReach (naVotes senVotes : Nat) : ImpeachState → ImpeachState → Prop where
  | refl (s : ImpeachState) : ImpeachReach naVotes senVotes s s
  | tail {s t u : ImpeachState} (h : ImpeachReach naVotes senVotes s t) (a : ImpeachAction)
      (hs : impeachStep naVotes senVotes t a = some u) : ImpeachReach naVotes senVotes s u

theorem impeachNoticeMet_na_iff (v : Nat) (hbound : v ≤ NA_TOTAL) :
    impeachNoticeMet .na v = true ↔ 168 ≤ v := by
  unfold impeachNoticeMet
  rw [clause_47_2_typed, decide_eq_true hbound]
  unfold Quota.metBy notLessThanHalf NA_TOTAL
  dsimp only [Bool.true_and]
  exact (decide_eq_true_iff_prop (1 * 336 ≤ v * 2)).trans
    (mul_ge_const_iff (by decide : 0 < 2) (by decide : 1 * 336 = 168 * 2))

theorem impeachNoticeMet_senate_iff (v : Nat) (hbound : v ≤ SENATE_TOTAL) :
    impeachNoticeMet .senate v = true ↔ 48 ≤ v := by
  unfold impeachNoticeMet
  rw [clause_47_2_typed, decide_eq_true hbound]
  unfold Quota.metBy notLessThanHalf SENATE_TOTAL
  dsimp only [Bool.true_and]
  exact (decide_eq_true_iff_prop (1 * 96 ≤ v * 2)).trans
    (mul_ge_const_iff (by decide : 0 < 2) (by decide : 1 * 96 = 48 * 2))

theorem impeachRemoveMet_iff (v : Nat) (hbound : v ≤ JOINT_TOTAL) :
    impeachRemoveMet v = true ↔ 288 ≤ v := by
  unfold impeachRemoveMet
  rw [clause_47_8_typed, decide_eq_true hbound]
  unfold Quota.metBy twoThirds JOINT_TOTAL NA_TOTAL SENATE_TOTAL
  dsimp only [Bool.true_and]
  exact (decide_eq_true_iff_prop (2 * (336 + 96) ≤ v * 3)).trans
    (mul_ge_const_iff (by decide : 0 < 3) (by decide : 2 * (336 + 96) = 288 * 3))

theorem canNoticeImpeachment_iff (na sen : Nat) (hnaB : na ≤ NA_TOTAL) (hsenB : sen ≤ SENATE_TOTAL) :
    (∃ h, ImpeachReach na sen .none (.noticed h)) ↔ (168 ≤ na ∨ 48 ≤ sen) := by
  constructor
  · rintro ⟨h, hreach⟩
    have aux : ∀ s, ImpeachReach na sen .none s →
        s ≠ .none → (168 ≤ na ∨ 48 ≤ sen) := by
      intro s hr
      induction hr with
      | refl => intro hne; exact absurd rfl hne
      | @tail t u _ a hs ih =>
        intro _
        cases t with
        | none =>
          cases a with
          | giveNoticeNA =>
            dsimp only [impeachStep] at hs
            cases hmet : impeachNoticeMet .na na with
            | true => exact Or.inl ((impeachNoticeMet_na_iff na hnaB).mp hmet)
            | false => rw [hmet] at hs; exact Option.noConfusion hs
          | giveNoticeSenate =>
            dsimp only [impeachStep] at hs
            cases hmet : impeachNoticeMet .senate sen with
            | true => exact Or.inr ((impeachNoticeMet_senate_iff sen hsenB).mp hmet)
            | false => rw [hmet] at hs; exact Option.noConfusion hs
          | voteRemoveJoint => exact Option.noConfusion hs
        | noticed _ => exact ih (fun hEq => ImpeachState.noConfusion hEq)
        | removed => exact ih (fun hEq => ImpeachState.noConfusion hEq)
    exact aux (.noticed h) hreach (fun hEq => ImpeachState.noConfusion hEq)
  · rintro (hna | hsen)
    · refine ⟨.na, ImpeachReach.tail (.refl .none) .giveNoticeNA ?_⟩
      dsimp only [impeachStep]
      rw [(impeachNoticeMet_na_iff na hnaB).mpr hna]; rfl
    · refine ⟨.senate, ImpeachReach.tail (.refl .none) .giveNoticeSenate ?_⟩
      dsimp only [impeachStep]
      rw [(impeachNoticeMet_senate_iff sen hsenB).mpr hsen]; rfl

theorem canRemovePresident_iff (na sen : Nat) (hnaB : na ≤ NA_TOTAL) (hsenB : sen ≤ SENATE_TOTAL) :
    ImpeachReach na sen .none .removed ↔ ((168 ≤ na ∨ 48 ≤ sen) ∧ 288 ≤ na + sen) := by
  have hjB : na + sen ≤ JOINT_TOTAL := Nat.add_le_add hnaB hsenB
  constructor
  · intro hreach
    have aux : ∀ s, ImpeachReach na sen .none s →
        (s ≠ .none → 168 ≤ na ∨ 48 ≤ sen) ∧ (s = .removed → 288 ≤ na + sen) := by
      intro s hr
      induction hr with
      | refl =>
        exact ⟨fun hne => absurd rfl hne, fun heq => ImpeachState.noConfusion heq⟩
      | @tail t u _ a hs ih =>
        constructor
        · intro _
          cases t with
          | none =>
            cases a with
            | giveNoticeNA =>
              dsimp only [impeachStep] at hs
              cases hmet : impeachNoticeMet .na na with
              | true => exact Or.inl ((impeachNoticeMet_na_iff na hnaB).mp hmet)
              | false => rw [hmet] at hs; exact Option.noConfusion hs
            | giveNoticeSenate =>
              dsimp only [impeachStep] at hs
              cases hmet : impeachNoticeMet .senate sen with
              | true => exact Or.inr ((impeachNoticeMet_senate_iff sen hsenB).mp hmet)
              | false => rw [hmet] at hs; exact Option.noConfusion hs
            | voteRemoveJoint => exact Option.noConfusion hs
          | noticed _ => exact ih.1 (fun hEq => ImpeachState.noConfusion hEq)
          | removed => exact ih.1 (fun hEq => ImpeachState.noConfusion hEq)
        · intro hu
          cases hu
          cases t with
          | none =>
            cases a with
            | giveNoticeNA =>
              dsimp only [impeachStep] at hs
              cases hmet : impeachNoticeMet .na na <;> rw [hmet] at hs <;> cases hs
            | giveNoticeSenate =>
              dsimp only [impeachStep] at hs
              cases hmet : impeachNoticeMet .senate sen <;> rw [hmet] at hs <;> cases hs
            | voteRemoveJoint => exact Option.noConfusion hs
          | noticed _ =>
            cases a with
            | voteRemoveJoint =>
              dsimp only [impeachStep] at hs
              rw [decide_eq_true hnaB, decide_eq_true hsenB] at hs
              cases hmet : impeachRemoveMet (na + sen) with
              | true => exact (impeachRemoveMet_iff (na + sen) hjB).mp hmet
              | false => rw [hmet] at hs; exact Option.noConfusion hs
            | giveNoticeNA | giveNoticeSenate => exact Option.noConfusion hs
          | removed => cases a <;> exact Option.noConfusion hs
    have hboth := aux .removed hreach
    exact ⟨hboth.1 (fun hEq => ImpeachState.noConfusion hEq), hboth.2 rfl⟩
  · rintro ⟨hnot, hrem⟩
    have ⟨house, h1⟩ := (canNoticeImpeachment_iff na sen hnaB hsenB).mpr hnot
    refine ImpeachReach.tail h1 .voteRemoveJoint ?_
    dsimp only [impeachStep]
    rw [decide_eq_true hnaB, decide_eq_true hsenB,
      (impeachRemoveMet_iff (na + sen) hjB).mpr hrem]; rfl

/-- Even controlling 100% of the Senate (96/96) can give impeachment notice alone,
yet cannot remove the President unless at least 192 NA members join in joint sitting. -/
theorem full_senate_alone_cannot_remove (na : Nat) (hna : na ≤ NA_TOTAL) (h : na < 192) :
    ¬ ImpeachReach na SENATE_TOTAL .none .removed := by
  intro hr
  have hrem : 288 ≤ na + 96 := ((canRemovePresident_iff na SENATE_TOTAL hna (Nat.le_refl _)).mp hr).2
  have hlt : na + 96 < 192 + 96 := Nat.add_lt_add_right h 96
  exact Nat.not_le_of_lt hlt hrem

/-- Conversely, 288 to 336 NA members can clear both the Art. 47(2) notice threshold
and the Art. 47(8) joint-sitting removal threshold even with zero Senate votes. -/
theorem na_supermajority_removes_without_senate (na : Nat) (h : 288 ≤ na) (hna : na ≤ NA_TOTAL) :
    ImpeachReach na 0 .none .removed := by
  apply (canRemovePresident_iff na 0 hna (Nat.zero_le _)).mpr
  refine ⟨Or.inl (Nat.le_trans (by decide : 168 ≤ 288) h), ?_⟩
  rw [Nat.add_zero]
  exact h

/-! ## 3. Art. 54(3) Requisition Shield vs. Art. 89 Ordinance Loop

The model abstracts Art. 54(3)'s 14-day National Assembly summoning window into an
immediate transition. Senate requisition under Art. 61 is outside this
NA-focused model. -/

def art54_3_text : ConstitutionalText :=
  { article := "Article 54(3)"
    pdfFile := naConstitutionPdf
    pdfPage := 51
    verbatim := "On a requisition signed by not less than one-fourth of the total membership of the National Assembly, the Speaker shall summon the National Assembly to meet, at such time and place as he thinks fit, within fourteen days of the receipt of the requisition; and when the Speaker has summoned the Assembly only he may prorogue it." }

def art89_1_text : ConstitutionalText :=
  { article := "Article 89(1)"
    pdfFile := naConstitutionPdf
    pdfPage := 72
    verbatim := "The President may, except when the Senate or National Assembly is in session, if satisfied that circumstances exist which render it necessary to take immediate action, make and promulgate an Ordinance as the circumstances may require." }

inductive SessionMode where
  | inRecess
  | regularSession
  | requisitioned54_3
  deriving DecidableEq, Repr, Inhabited

structure OrdinanceShieldState where
  session : SessionMode
  senateInSession : Bool
  ordinancePromulgated : Bool
  deriving DecidableEq, Repr, Inhabited

structure ShieldActors where
  oppNAVotes : Nat
  holdsExecutive : Bool
  holdsSpeaker : Bool
  deriving DecidableEq, Repr, Inhabited

inductive ShieldAction where
  | requisition54_3
  | executiveProrogue
  | executiveProrogueSenate
  | speakerProrogue
  | promulgateOrdinance89
  deriving DecidableEq, Repr, Inhabited

/-- Requisition threshold check derived directly from `54.3` in `pakistan2025Clauses`. -/
def naRequisitionMet (votes : Nat) : Bool :=
  match requisitionOf "54.3" with
  | some (.na, q, _, _) => decide (votes ≤ NA_TOTAL) && q.metBy votes NA_TOTAL
  | _ => false

theorem naRequisitionMet_iff (v : Nat) (hbound : v ≤ NA_TOTAL) :
    naRequisitionMet v = true ↔ 84 ≤ v := by
  unfold naRequisitionMet
  rw [clause_54_3_typed, decide_eq_true hbound]
  unfold Quota.metBy oneQuarter NA_TOTAL
  dsimp only [Bool.true_and]
  exact (decide_eq_true_iff_prop (1 * 336 ≤ v * 4)).trans
    (mul_ge_const_iff (by decide : 0 < 4) (by decide : 1 * 336 = 84 * 4))

/-- Art. 54(3) assigns prorogation of a requisitioned NA session exclusively to the
Speaker; Art. 89(1) forbids Ordinance promulgation whenever *either* the Senate or
the National Assembly is in session (assuming presidential satisfaction of urgency,
matching `Semantics.lean`). -/
def shieldStep (act : ShieldActors) (s : OrdinanceShieldState) (a : ShieldAction) :
    Option OrdinanceShieldState :=
  match a, s.session with
  | .requisition54_3, .inRecess =>
    if naRequisitionMet act.oppNAVotes then some { s with session := .requisitioned54_3 } else none
  | .executiveProrogue, .regularSession =>
    if act.holdsExecutive then some { s with session := .inRecess } else none
  | .executiveProrogueSenate, _ =>
    if act.holdsExecutive && s.senateInSession then some { s with senateInSession := false } else none
  | .speakerProrogue, .requisitioned54_3 =>
    if act.holdsSpeaker then some { s with session := .inRecess } else none
  | .promulgateOrdinance89, .inRecess =>
    if act.holdsExecutive && !s.senateInSession then some { s with ordinancePromulgated := true } else none
  | _, _ => none

inductive ShieldReach (act : ShieldActors) :
    OrdinanceShieldState → OrdinanceShieldState → Prop where
  | refl (s : OrdinanceShieldState) : ShieldReach act s s
  | tail {s t u : OrdinanceShieldState} (h : ShieldReach act s t) (a : ShieldAction)
      (hs : shieldStep act t a = some u) : ShieldReach act s u

theorem executive_cannot_prorogue_requisitioned (act : ShieldActors) (sen ord : Bool) :
    shieldStep act ⟨.requisitioned54_3, sen, ord⟩ .executiveProrogue = none := rfl

theorem sitting_senate_blocks_ordinance89 (act : ShieldActors) (ord : Bool) :
    shieldStep act ⟨.inRecess, true, ord⟩ .promulgateOrdinance89 = none := by
  dsimp only [shieldStep]
  cases act.holdsExecutive <;> rfl

/-- Without a cooperating Speaker (`holdsSpeaker = false`), once an 84-seat
opposition has requisitioned the NA under Art. 54(3), NO sequence of actions
within this actor model can close the NA session or promulgate an Art. 89 Ordinance. -/
theorem requisition_blocks_ordinance_without_loyal_speaker
    (act : ShieldActors) (hNoSpk : act.holdsSpeaker = false) (sen : Bool)
    {t : OrdinanceShieldState}
    (h : ShieldReach act ⟨.requisitioned54_3, sen, false⟩ t) :
    t.session = .requisitioned54_3 ∧ t.ordinancePromulgated = false := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @tail u v _ a hs ih =>
    rcases ih with ⟨hsess, hord⟩
    cases u with
    | mk sess usen ord =>
      cases hsess; cases hord
      cases a with
      | requisition54_3 => exact Option.noConfusion hs
      | executiveProrogue => exact Option.noConfusion hs
      | executiveProrogueSenate =>
        dsimp only [shieldStep] at hs
        cases hcond : act.holdsExecutive && usen
        · rw [hcond] at hs; exact Option.noConfusion hs
        · rw [hcond] at hs; cases hs; exact ⟨rfl, rfl⟩
      | speakerProrogue =>
        dsimp only [shieldStep] at hs
        rw [hNoSpk] at hs
        exact Option.noConfusion hs
      | promulgateOrdinance89 => exact Option.noConfusion hs

/-- With both executive control and a cooperating Speaker (and Senate in recess),
`[speakerProrogue, promulgateOrdinance89]` defeats the Art. 54(3) shield. -/
theorem loyal_speaker_defeats_requisition_shield
    (act : ShieldActors) (hExec : act.holdsExecutive = true) (hSpk : act.holdsSpeaker = true) :
    ShieldReach act ⟨.requisitioned54_3, false, false⟩ ⟨.inRecess, false, true⟩ := by
  have h1 : shieldStep act ⟨.requisitioned54_3, false, false⟩ .speakerProrogue =
      some ⟨.inRecess, false, false⟩ := by
    dsimp only [shieldStep]; rw [hSpk]; rfl
  have h2 : shieldStep act ⟨.inRecess, false, false⟩ .promulgateOrdinance89 =
      some ⟨.inRecess, false, true⟩ := by
    dsimp only [shieldStep]; rw [hExec]; rfl
  exact ShieldReach.tail (ShieldReach.tail (.refl _) .speakerProrogue h1) .promulgateOrdinance89 h2

/-- Reachability characterization within this actor model: starting from an Art. 54(3)
requisitioned NA session (Senate in recess), an Art. 89 Ordinance is reachable iff the
actor controls both executive authority and Speaker prorogation. -/
theorem ordinance_from_requisitioned_iff (act : ShieldActors) :
    (∃ t, ShieldReach act ⟨.requisitioned54_3, false, false⟩ t ∧ t.ordinancePromulgated = true) ↔
      (act.holdsExecutive = true ∧ act.holdsSpeaker = true) := by
  constructor
  · rintro ⟨t, hr, ht⟩
    cases hspk : act.holdsSpeaker with
    | false =>
      have hblk := (requisition_blocks_ordinance_without_loyal_speaker act hspk false hr).2
      rw [hblk] at ht; exact Bool.noConfusion ht
    | true =>
      refine ⟨?_, rfl⟩
      cases hex : act.holdsExecutive with
      | true => rfl
      | false =>
        have noOrd : ∀ u, ShieldReach act ⟨.requisitioned54_3, false, false⟩ u → u.ordinancePromulgated = false := by
          intro u hru
          induction hru with
          | refl => rfl
          | @tail x y _ a hs ih =>
            cases x with
            | mk xsess xsen xord =>
              cases a <;> cases xsess <;> dsimp only [shieldStep] at hs
              · cases hreq : naRequisitionMet act.oppNAVotes <;> rw [hreq] at hs <;> cases hs; exact ih
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · rw [hex] at hs; exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · rw [hex] at hs; exact Option.noConfusion hs
              · rw [hex] at hs; exact Option.noConfusion hs
              · rw [hex] at hs; exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · rw [hspk] at hs; cases hs; exact ih
              · rw [hex] at hs; exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
        have hfalse := noOrd t hr
        rw [hfalse] at ht; exact Bool.noConfusion ht
  · rintro ⟨hExec, hSpk⟩
    exact ⟨⟨.inRecess, false, true⟩, loyal_speaker_defeats_requisition_shield act hExec hSpk, rfl⟩

/-! ## 4. Legislative Assent & Return Machine (`Art. 75(1)–(2)`)

Art. 75(1)(b) expressly excludes only Money Bills from return. The model does
not assume a separate bar on returning amendment Bills; it excludes them from
Art. 75(2)'s majority-of-members-present-and-voting joint-sitting procedure,
which cannot substitute for Art. 239's separate-House supermajorities.
The model does not cover additional proceedings under Part XI. -/

def art75_1_text : ConstitutionalText :=
  { article := "Article 75(1)"
    pdfFile := naConstitutionPdf
    pdfPage := 67
    verbatim := "When a Bill is presented to the President for assent, the President shall, within ten days,– (a) assent to the Bill; or (b) in the case of a Bill other than a Money Bill, return the Bill to the Majlis-e-Shoora (Parliament) with a message requesting that the Bill or any specified provision thereof, be reconsidered and that any amendment specified in the message be considered." }

def art75_2_text : ConstitutionalText :=
  { article := "Article 75(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 67
    verbatim := "When the President has returned a Bill to the Majlis-e-Shoora (Parliament), it shall be reconsidered by the Majlis-e-Shoora (Parliament) in joint sitting and, if it is again passed, with or without amendment, by the Majlis-e-Shoora (Parliament), by the votes of the majority of the members of both Houses present and voting, it shall be deemed for the purposes of the Constitution to have been passed by both Houses and shall be presented to the President, and the President shall give his assent within ten days, failing which such assent shall be deemed to have been given." }

inductive BillKind where
  | ordinary
  | money
  | constAmendment
  deriving DecidableEq, Repr, Inhabited

inductive BillStage where
  | presented
  | returned
  | repassedJoint
  | enacted
  deriving DecidableEq, Repr, Inhabited

structure BillState where
  kind : BillKind
  stage : BillStage
  delayDays : Nat
  deriving DecidableEq, Repr, Inhabited

inductive BillAction where
  | assentWithin (d : Nat)
  | returnWithin (d : Nat)
  | repassInJointSitting
  | assentAfterReturn (d : Nat)
  | deemedAssent
  deriving DecidableEq, Repr, Inhabited

def assentLimit1 : Nat :=
  match deadlineOf "75.1" with
  | some (d, .days, _) => d
  | _ => 0

def assentLimit2 : Nat :=
  match deadlineOf "75.2" with
  | some (d, .days, true) => d
  | _ => 0

theorem assentLimit1_eq : assentLimit1 = 10 := by decide +kernel
theorem assentLimit2_eq : assentLimit2 = 10 := by decide +kernel

def billStep (s : BillState) (a : BillAction) : Option BillState :=
  match s.stage, a, s.kind with
  | .presented, .assentWithin d, _ =>
    if d ≤ assentLimit1 then some { s with stage := .enacted, delayDays := s.delayDays + d }
    else none
  | .presented, .returnWithin d, .ordinary
  | .presented, .returnWithin d, .constAmendment =>
    if d ≤ assentLimit1 then some { s with stage := .returned, delayDays := s.delayDays + d }
    else none
  | .returned, .repassInJointSitting, .ordinary =>
    some { s with stage := .repassedJoint }
  | .repassedJoint, .assentAfterReturn d, _ =>
    if d ≤ assentLimit2 then some { s with stage := .enacted, delayDays := s.delayDays + d }
    else none
  | .repassedJoint, .deemedAssent, _ =>
    some { s with stage := .enacted, delayDays := s.delayDays + assentLimit2 }
  | _, _, _ => none

inductive BillReach : BillState → BillState → Prop where
  | refl (s : BillState) : BillReach s s
  | tail {s t u : BillState} (h : BillReach s t) (a : BillAction)
      (hs : billStep t a = some u) : BillReach s u

theorem money_bill_cannot_be_returned (d el : Nat) :
    billStep ⟨.money, .presented, el⟩ (.returnWithin d) = none := rfl

theorem art75_cannot_bypass_art239 (el : Nat) :
    billStep ⟨.constAmendment, .returned, el⟩ .repassInJointSitting = none := rfl

/-- Bounds on **Presidential processing days** across the two Art. 75 windows:
at most `10` days on first presentation (Art. 75(1), no deemed-assent clause) and at
most `20` cumulative Presidential days (`10 + 10`, with deemed assent on second-window
expiry under Art. 75(2)) for a returned ordinary Bill. Parliamentary reconsideration
time between return and re-presentation is not bounded by Art. 75. A returned
amendment Bill has no Art. 75(2) transition; these bounds do not cover Part XI
proceedings. -/
theorem bill_delay_bounds {k : BillKind} {t : BillState}
    (h : BillReach ⟨k, .presented, 0⟩ t) :
    t.kind = k ∧
    (t.stage = .presented → t.delayDays = 0) ∧
    (t.stage = .returned → k ≠ .money ∧ t.delayDays ≤ 10) ∧
    (t.stage = .repassedJoint → k = .ordinary ∧ t.delayDays ≤ 10) ∧
    (t.stage = .enacted → t.delayDays ≤ (match k with | .ordinary => 20 | _ => 10)) := by
  induction h with
  | refl =>
    exact ⟨rfl, fun _ => rfl,
      fun heq => BillStage.noConfusion heq,
      fun heq => BillStage.noConfusion heq,
      fun heq => BillStage.noConfusion heq⟩
  | @tail u v _ a hs ih =>
    rcases ih with ⟨hk, hpres, hret, hrep, hena⟩
    cases u with
    | mk uk ustage udelay =>
      cases hk
      cases ustage with
      | presented =>
        have h0 := hpres rfl
        cases h0
        cases a with
        | assentWithin d =>
          dsimp only [billStep] at hs
          rw [assentLimit1_eq] at hs
          by_cases hd : d ≤ 10
          · rw [if_pos hd] at hs; cases hs
            refine ⟨rfl, fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h,
              fun h => BillStage.noConfusion h, fun _ => ?_⟩
            cases uk with
            | ordinary => exact le_zero_add (Nat.le_trans hd (by decide : 10 ≤ 20))
            | money => exact le_zero_add hd
            | constAmendment => exact le_zero_add hd
          · rw [if_neg hd] at hs; exact Option.noConfusion hs
        | returnWithin d =>
          cases uk with
          | ordinary | constAmendment =>
            dsimp only [billStep] at hs
            rw [assentLimit1_eq] at hs
            by_cases hd : d ≤ 10
            · rw [if_pos hd] at hs; cases hs
              exact ⟨rfl, fun h => BillStage.noConfusion h,
                fun _ => ⟨fun h => BillKind.noConfusion h, le_zero_add hd⟩,
                fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h⟩
            · rw [if_neg hd] at hs; exact Option.noConfusion hs
          | money => exact Option.noConfusion hs
        | repassInJointSitting | assentAfterReturn _ | deemedAssent =>
          exact Option.noConfusion hs
      | returned =>
        cases a with
        | repassInJointSitting =>
          cases uk with
          | ordinary =>
            dsimp only [billStep] at hs
            cases hs
            exact ⟨rfl, fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h,
              fun _ => ⟨rfl, (hret rfl).2⟩, fun h => BillStage.noConfusion h⟩
          | money | constAmendment => exact Option.noConfusion hs
        | assentWithin _ | returnWithin _ | assentAfterReturn _ | deemedAssent =>
          exact Option.noConfusion hs
      | repassedJoint =>
        obtain ⟨hkord, h10⟩ := hrep rfl
        cases hkord
        cases a with
        | assentAfterReturn d =>
          dsimp only [billStep] at hs
          rw [assentLimit2_eq] at hs
          by_cases hd : d ≤ 10
          · rw [if_pos hd] at hs; cases hs
            exact ⟨rfl, fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h,
              fun h => BillStage.noConfusion h, fun _ => le_add_ten h10 hd⟩
          · rw [if_neg hd] at hs; exact Option.noConfusion hs
        | deemedAssent =>
          dsimp only [billStep] at hs
          rw [assentLimit2_eq] at hs
          cases hs
          exact ⟨rfl, fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h,
            fun h => BillStage.noConfusion h, fun _ => le_add_ten h10 (Nat.le_refl 10)⟩
        | assentWithin _ | returnWithin _ | repassInJointSitting =>
          exact Option.noConfusion hs
      | enacted =>
        cases a <;> exact Option.noConfusion hs

/-! ## 5. Constitutional Clock & Quota Consistency Theorems -/

def art54_2_text : ConstitutionalText :=
  { article := "Article 54(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 51
    verbatim := "There shall be at least three sessions of the National Assembly every year, and not more than one hundred and twenty days shall intervene between the last sitting of the Assembly in one session and the date appointed for its first sitting in the next session: Provided that the National Assembly shall meet for not less than one hundred and thirty working days in each year." }

def art95_2_text : ConstitutionalText :=
  { article := "Article 95(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 77
    verbatim := "A resolution referred to in clause (1) shall not be voted upon before the expiration of three days, or later than seven days, from the day on which such resolution is moved in the National Assembly." }

def art224_1_text : ConstitutionalText :=
  { article := "Article 224(1)"
    pdfFile := naConstitutionPdf
    pdfPage := 158
    verbatim := "A general election to the National Assembly or a Provincial Assembly shall be held within a period of sixty days immediately following the day on which the term of the Assembly is due to expire, unless the Assembly has been sooner dissolved, and the results of the election shall be declared not later than fourteen days before that day." }

def art224_2_text : ConstitutionalText :=
  { article := "Article 224(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 159
    verbatim := "When the National Assembly or a Provincial Assembly is dissolved, a general election to the Assembly shall be held within a period of ninety days after the dissolution, and the results of the election shall be declared not later than fourteen days after the conclusion of the polls." }

def art48_5_a_text : ConstitutionalText :=
  { article := "Article 48(5)(a)"
    pdfFile := naConstitutionPdf
    pdfPage := 47
    verbatim := "Where the President dissolves the National Assembly, notwithstanding anything contained in clause (1), he shall,–– (a) appoint a date, not later than ninety days from the date of the dissolution, for the holding of a general election to the Assembly;" }

def art232_7_a_text : ConstitutionalText :=
  { article := "Article 232(7)(a)"
    pdfFile := naConstitutionPdf
    pdfPage := 167
    verbatim := "shall cease to be in force at the expiration of two months unless before the expiration of that period it has been approved by a resolution of the joint sitting;" }

def art232_8_text : ConstitutionalText :=
  { article := "Article 232(8)"
    pdfFile := naConstitutionPdf
    pdfPage := 167
    verbatim := "Notwithstanding anything contained in clause (7), if the National Assembly stands dissolved at the time when a Proclamation of Emergency is issued, the Proclamation shall continue in force for a period of four months but, if a general election to the Assembly is not held before the expiration of that period; it shall cease to be in force at the expiration of that period unless it has earlier been approved by a resolution of the Senate." }

theorem art54_2_session_gap_bounds :
    match sessionQuotaOf "54.2" with
    | some (minSess, maxGap, minWork) =>
      minSess = 3 ∧ maxGap = 120 ∧ minWork = 130 ∧ minSess * maxGap ≤ 365 ∧ minWork ≤ 365
    | none => False := by
  rw [clause_54_2_typed]; decide

/-- Voting days are strictly after day `lo` and no later than day `hi`. -/
theorem art95_2_no_conf_window_valid :
    match windowOf "95.2" with
    | some (lo, hi) => lo = 3 ∧ hi = 7 ∧ lo ≤ hi ∧ hi - lo = 4
    | none => False := by
  rw [clause_95_2_typed]; decide

theorem art224_dissolution_exceeds_normal :
    match deadlineOf "224.1", deadlineOf "224.2", deadlineOf "48.5.a" with
    | some (dNorm, .days, _), some (dDiss, .days, _), some (dPres, .days, _) =>
      dNorm = 60 ∧ dDiss = 90 ∧ dDiss = dPres ∧ dNorm < dDiss
    | _, _, _ => False := by
  rw [clause_224_1_typed, clause_224_2_typed, clause_48_5_a_typed]; decide

theorem art232_dissolved_doubles_provisional_window :
    match deadlineOf "232.7", deadlineOf "232.8" with
    | some (mNorm, .months, _), some (mDiss, .months, _) =>
      mNorm = 2 ∧ mDiss = 4 ∧ mDiss = 2 * mNorm
    | _, _ => False := by
  rw [clause_232_7_typed, clause_232_8_typed]; decide

/-! ## 6. Binding Precedent Hierarchy (`Art. 189(1)–(2)`, 27th Amendment) -/

def art189_text : ConstitutionalText :=
  { article := "Article 189(1)–(2)"
    pdfFile := naConstitutionPdf
    pdfPage := 128
    verbatim := "Any decision of the Federal Constitutional Court shall, to the extent that it decides a question of law or is based upon or enunciates a principle of law, be binding on all other courts in Pakistan including the Supreme Court. (2) Any decision of the Supreme Court shall, to the extent that it decides a question of law or is based upon or enunciates a principle of law, be binding on all other courts in Pakistan except the Federal Constitutional Court." }

def precedentOf (id : String) : Option (Actor × Bool × PrecedentExempt) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .precedentRule src bindsAll exempt => some (src, bindsAll, exempt)
    | _ => none
  | none => none

theorem clause_189_1_typed :
    precedentOf "189.1" = some (.fcc, true, .none) := by decide +kernel

theorem clause_189_2_typed :
    precedentOf "189.2" = some (.supremeCourt, true, .exceptFcc) := by decide +kernel

def isCourt : Actor → Bool
  | .fcc | .supremeCourt | .highCourt | .shariatCourt => true
  | _ => false

/-- Whether a legal principle decided by `src` binds `dst` under Art. 189(1)–(2),
restricted strictly to courts in Pakistan (`isCourt dst = true`), derived directly
from clauses `"189.1"` and `"189.2"` in `pakistan2025Clauses`. -/
def courtBinds (src dst : Actor) : Bool :=
  if src == dst || !isCourt dst then
    false
  else
    let check (id : String) : Bool :=
      match precedentOf id with
      | some (s, true, .none)      => s == src
      | some (s, true, .exceptFcc) => s == src && dst != .fcc
      | _ => false
    check "189.1" || check "189.2"

theorem courtBinds_only_courts (src dst : Actor) (h : courtBinds src dst = true) :
    isCourt dst = true := by
  dsimp only [courtBinds] at h
  cases hc : isCourt dst
  · rw [hc] at h
    cases hsd : (src == dst) <;> rw [hsd] at h <;> exact Bool.noConfusion h
  · rfl

theorem courtBinds_rejects_non_courts :
    courtBinds .fcc .president = false ∧
    courtBinds .supremeCourt .citizens = false := by
  decide +kernel

theorem fcc_binds_supremeCourt_and_highCourts :
    courtBinds .fcc .supremeCourt = true ∧
    courtBinds .fcc .highCourt = true ∧
    courtBinds .fcc .shariatCourt = true := by
  decide +kernel

theorem supremeCourt_binds_highCourts_but_not_fcc :
    courtBinds .supremeCourt .highCourt = true ∧
    courtBinds .supremeCourt .shariatCourt = true ∧
    courtBinds .supremeCourt .fcc = false := by
  decide +kernel

theorem art189_precedent_asymmetry :
    courtBinds .fcc .supremeCourt = true ∧
    courtBinds .supremeCourt .fcc = false := by
  decide +kernel

/-! ## 7. Immunity & Five-Star Rank Scope (`Arts. 243(7)–(9), 248(2)–(3)`) -/

def art243_7_to_9_text : ConstitutionalText :=
  { article := "Article 243(7)–(9)"
    pdfFile := naConstitutionPdf
    pdfPage := 177
    verbatim := "(7) Where the Federal Government promotes a member of the Armed Forces to the rank of Field Marshal, Marshal of the Air Force or Admiral of the Fleet, such officer shall retain the rank, privileges and remain in uniform for life. (8) Field Marshal, Marshal of the Air Force and Admiral of the Fleet, being national heroes, shall not be removed from office except on the ground or charges and in the manner provided under Article 47. (9) The provisions of Article 248, as applicable to the President, shall mutatis mutandis apply to Field Marshal, Marshal of the Air Force and Admiral of the Fleet." }

def art248_2_to_3_text : ConstitutionalText :=
  { article := "Article 248(2)–(3)"
    pdfFile := naConstitutionPdf
    pdfPage := 180
    verbatim := "(2) No criminal proceedings whatsoever shall be initiated or continued against the President for his life and for a Governor during his term of office in any court. (3) No process for arrest or imprisonment of the President for his life and for a Governor during his term of office, shall be issued from any court: Provided that the provisions of clauses (2) and (3) shall not apply during the period the President holds a public office after he ceases to be the President." }

def rankPrivilegeOf (id : String) : Option (Power × RankScope × Bool × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .rankPrivilegeRule p sc life lifts => some (p, sc, life, lifts)
    | _ => none
  | none => none

def immunityOf (id : String) : Option (Actor × Bool × Bool × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .immunity a life impOnly governorInTerm => some (a, life, impOnly, governorInTerm)
    | _ => none
  | none => none

def immunityExceptionOf (id : String) : Option (RankScope × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .immunityException scope lifts => some (scope, lifts)
    | _ => none
  | none => none

theorem clause_243_9_typed :
    rankPrivilegeOf "243.9" = some (.controlArmedForces, .threeFiveStarRanks, true, true) := by
  decide +kernel

theorem clause_248_2_typed :
    immunityOf "248.2" = some (.president, true, false, true) := by decide +kernel

theorem clause_248_exception_typed :
    immunityExceptionOf "248.exception" = some (.exPresident, true) := by
  decide +kernel

inductive OfficeHolder where
  | sittingPresident
  | exPresident (holdingPublicOffice : Bool)
  | governor (inTerm : Bool)
  /-- `ceasedFiveStarOffice`: the officer has ceased to hold five-star office (in this model,
  by removal under Arts. 243(8) and 47); see `hasCriminalImmunity` for the assumption. -/
  | fiveStarRank (ceasedFiveStarOffice : Bool) (holdingPublicOffice : Bool)
  | ordinaryArmedForcesOfficer
  deriving DecidableEq, Repr

/-- Criminal-proceedings immunity follows `248.2`, `248.exception`, and `243.9`.
The President's lifetime immunity does not apply while holding public office after leaving
the presidency; a Governor is immune only during the term. Art. 243(9) applies Art. 248
mutatis mutandis: for a five-star officer, the public-office exception takes effect only
after the officer has ceased to hold five-star office and while holding another public office.

**Modeling assumption.** Art. 248's exception speaks of the President "after he ceases to be"
President. The model reads that phrase, transposed *mutatis mutandis* by Art. 243(9), as
"after he ceases to hold five-star office" (`ceasedFiveStarOffice`), and treats removal under
Arts. 243(8) and 47 as the way that office ends. The text of Art. 243(7)–(10) is ambiguous on
this point: Art. 243(7) says the rank, privileges and uniform are retained "for life" (which
leaves open whether the office can be resigned voluntarily), it does not say what duties follow
the end of a command appointment, and it does not say whether privileges survive removal under
Art. 243(8). The model does not settle these questions. -/
def hasCriminalImmunity (h : OfficeHolder) : Bool :=
  match immunityOf "248.2", immunityExceptionOf "248.exception", rankPrivilegeOf "243.9" with
  | some (.president, life, _, governorInTerm), some (.exPresident, liftsEx),
    some (_, .threeFiveStarRanks, life5, lifts5) =>
    match h with
    | .sittingPresident => life
    | .exPresident holdingPub => life && !(liftsEx && holdingPub)
    | .governor inTerm => governorInTerm && inTerm
    | .fiveStarRank ceased holdingPub => life5 && !(lifts5 && ceased && holdingPub)
    | .ordinaryArmedForcesOfficer => false
  | _, _, _ => false

theorem art248_president_and_governor_immunity :
    hasCriminalImmunity .sittingPresident = true ∧
    hasCriminalImmunity (.exPresident false) = true ∧
    hasCriminalImmunity (.exPresident true) = false ∧
    hasCriminalImmunity (.governor true) = true ∧
    hasCriminalImmunity (.governor false) = false := by
  decide +kernel

theorem art243_9_five_star_vs_ordinary_officer (holdingPub : Bool) :
    hasCriminalImmunity (.fiveStarRank false holdingPub) = true ∧
    hasCriminalImmunity (.fiveStarRank true false) = true ∧
    hasCriminalImmunity (.fiveStarRank true true) = false ∧
    hasCriminalImmunity .ordinaryArmedForcesOfficer = false := by
  cases holdingPub <;> decide +kernel

/-! ## 8. Ordinance Laying, Disapproval & Single-Extension Cap (`Art. 89(2)`) -/

def timeLimitOf (id : String) : Option (Nat × Option Nat) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .timeLimit _ days maxExt => some (days, maxExt)
    | _ => none
  | none => none

def layingOf (id : String) : Option (BodyChoice × BodyChoice × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .layingRule _ m nm dis => some (m, nm, dis)
    | _ => none
  | none => none

theorem clause_89_2_a_i_typed :
    timeLimitOf "89.2.a.i" = some (120, some 1) := by decide +kernel

theorem clause_89_2_a_ii_typed :
    timeLimitOf "89.2.a.ii" = some (120, some 1) := by decide +kernel

theorem clause_89_laying_typed :
    layingOf "89.laying" = some (.na, .bothHouses, true) := by decide +kernel

private def ordTimeLimit (isMoney : Bool) : Option (Nat × Option Nat) :=
  timeLimitOf (if isMoney then "89.2.a.i" else "89.2.a.ii")

def ordPeriodDays (isMoney : Bool) : Nat :=
  match ordTimeLimit isMoney with
  | some (d, _) => d
  | none => 0

def ordMaxExtensions (isMoney : Bool) : Nat :=
  match ordTimeLimit isMoney with
  | some (_, some m) => m
  | _ => 0

def senateCanActOnOrd (isMoney : Bool) : Bool :=
  match layingOf "89.laying" with
  | some (_, nonMoneyTarget, dis) => !isMoney && (nonMoneyTarget == .bothHouses) && dis
  | none => false

theorem ordPeriodDays_eq (isMoney : Bool) : ordPeriodDays isMoney = 120 := by
  cases isMoney <;> decide +kernel

theorem ordMaxExtensions_eq (isMoney : Bool) : ordMaxExtensions isMoney = 1 := by
  cases isMoney <;> decide +kernel

private theorem senateCanActOnOrd_eq (isMoney : Bool) : senateCanActOnOrd isMoney = !isMoney := by
  cases isMoney <;> decide +kernel

structure OrdState where
  isArt73Money : Bool
  active       : Bool
  extensions   : Nat
  totalDays    : Nat
  deriving DecidableEq, Repr

inductive OrdAction where
  | extendByNA
  | extendBySenate
  | disapproveByNA
  | disapproveBySenate
  | withdrawByPresident
  | expire
  deriving DecidableEq, Repr

def ordStep (s : OrdState) (a : OrdAction) : Option OrdState :=
  if !s.active then
    none
  else
    match a with
    | .extendByNA =>
      if s.extensions < ordMaxExtensions s.isArt73Money then
        some { s with
          extensions := s.extensions + 1
          totalDays := s.totalDays + ordPeriodDays s.isArt73Money }
      else
        none
    | .extendBySenate =>
      if senateCanActOnOrd s.isArt73Money then
        if s.extensions < ordMaxExtensions s.isArt73Money then
          some { s with
            extensions := s.extensions + 1
            totalDays := s.totalDays + ordPeriodDays s.isArt73Money }
        else
          none
      else
        none
    | .disapproveByNA =>
      some { s with active := false }
    | .disapproveBySenate =>
      if senateCanActOnOrd s.isArt73Money then
        some { s with active := false }
      else
        none
    | .withdrawByPresident =>
      some { s with active := false }
    | .expire =>
      some { s with active := false }

inductive OrdReach : OrdState → OrdState → Prop where
  | refl (s : OrdState) : OrdReach s s
  | step {s1 s2 s3 : OrdState} {a : OrdAction} :
      ordStep s1 a = some s2 → OrdReach s2 s3 → OrdReach s1 s3

/-- **Art. 89(2) Hard 240-Day Cap:** Across EVERY sequence of parliamentary actions
from a newly promulgated Ordinance (`120` days, `0` extensions), its cumulative
statutory lifespan can NEVER exceed `240` days (`120` initial + at most `1` extension). -/
theorem ordinance_lifespan_bounded_240 (isMoney : Bool) {t : OrdState}
    (h : OrdReach ⟨isMoney, true, 0, ordPeriodDays isMoney⟩ t) :
    t.extensions ≤ 1 ∧ t.totalDays ≤ 240 := by
  have hinv : ∀ s1 s2, OrdReach s1 s2 →
      (s1.extensions ≤ 1 ∧ s1.totalDays ≤ (s1.extensions + 1) * 120) →
      (s2.extensions ≤ 1 ∧ s2.totalDays ≤ (s2.extensions + 1) * 120) := by
    intro s1 s2 hreach
    induction hreach with
    | refl _ => exact fun hp => hp
    | @step x y z a hs _ ih =>
      intro ⟨hext, hdays⟩
      apply ih
      rcases x with ⟨isM, act, ext, days⟩
      dsimp only [ordStep] at hs hext hdays ⊢
      cases act
      · exact Option.noConfusion hs
      · cases a with
        | extendByNA =>
          rw [ordMaxExtensions_eq, ordPeriodDays_eq] at hs
          by_cases hlt : ext < 1
          · rw [if_pos hlt] at hs; cases hs
            have hx0 : ext = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
            rw [hx0] at hdays ⊢
            dsimp only
            exact ⟨Nat.le_refl 1, Nat.le_trans (Nat.add_le_add_right hdays 120) (by decide)⟩
          · rw [if_neg hlt] at hs; exact Option.noConfusion hs
        | extendBySenate =>
          rw [senateCanActOnOrd_eq, ordMaxExtensions_eq, ordPeriodDays_eq] at hs
          cases isM
          · by_cases hlt : ext < 1
            · rw [if_pos hlt] at hs; cases hs
              have hx0 : ext = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
              rw [hx0] at hdays ⊢
              dsimp only
              exact ⟨Nat.le_refl 1, Nat.le_trans (Nat.add_le_add_right hdays 120) (by decide)⟩
            · rw [if_neg hlt] at hs; exact Option.noConfusion hs
          · exact Option.noConfusion hs
        | disapproveByNA =>
          cases hs; exact ⟨hext, hdays⟩
        | disapproveBySenate =>
          rw [senateCanActOnOrd_eq] at hs
          cases isM
          · cases hs; exact ⟨hext, hdays⟩
          · exact Option.noConfusion hs
        | withdrawByPresident =>
          cases hs; exact ⟨hext, hdays⟩
        | expire =>
          cases hs; exact ⟨hext, hdays⟩
  have hbase : (0 : Nat) ≤ 1 ∧ ordPeriodDays isMoney ≤ (0 + 1) * 120 := by
    rw [ordPeriodDays_eq]; decide
  obtain ⟨h1, h2⟩ := hinv _ _ h hbase
  refine ⟨h1, Nat.le_trans h2 ?_⟩
  exact Nat.mul_le_mul_right 120 (Nat.add_le_add_right h1 1)

theorem nonMoney_ordinance_repealable_by_senate :
    ordStep ⟨false, true, 0, ordPeriodDays false⟩ .disapproveBySenate =
      some ⟨false, false, 0, ordPeriodDays false⟩ := by
  decide +kernel

theorem money_ordinance_cannot_be_disapproved_by_senate :
    ordStep ⟨true, true, 0, ordPeriodDays true⟩ .disapproveBySenate = none := by
  decide +kernel

/-! ## 9. JCP Dissolution Preservation (`Art. 175A(2)(vii) Proviso`) & Defection (`Art. 63A(1)(b)`) -/

def art175A_2_vii_prov_text : ConstitutionalText :=
  { article := "Article 175A(2)(vii) Proviso"
    pdfFile := naConstitutionPdf
    pdfPage := 114
    verbatim := "Provided that during the time when the National Assembly stands dissolved, the remaining two members, for the purpose of this paragraph, shall be nominated from the Senate in the manner as aforesaid, for such period;" }

def art63A_1_b_text : ConstitutionalText :=
  { article := "Article 63A(1)(b)"
    pdfFile := naConstitutionPdf
    pdfPage := 60
    verbatim := "votes or abstains from voting in the House contrary to any direction issued by the Parliamentary Party to which he belongs, in relation to– (i) election of the Prime Minister or the Chief Minister; or (ii) a vote of confidence or a vote of no-confidence; or (iii) a Money Bill or a Constitution (Amendment) Bill; he may be declared in writing by the Party Head to have defected from the political party" }

def jcpTotalMajOf (id : String) : Option (Nat × Nat) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .jcpComposition tot maj _ _ _ _ => some (tot, maj)
    | _ => none
  | none => none

def dissolutionSubOf (id : String) : Option (BodyChoice × BodyChoice × BodyChoice × Nat) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .dissolutionSubstitution b fh th k => some (b, fh, th, k)
    | _ => none
  | none => none

def defectionProcOf (id : String) : Option (Actor × Bool × Bool) :=
  match clauseById id with
  | some c =>
    match c.prov with
    | .defectionProcedure d sc aa => some (d, sc, aa)
    | _ => none
  | none => none

theorem clause_175A_2_typed : jcpTotalMajOf "175A.2" = some (13, 7) := by decide +kernel
theorem clause_175A_2_vii_prov_typed :
    dissolutionSubOf "175A.2.vii.prov" = some (.jcp, .na, .senate, 2) := by decide +kernel
theorem clause_63A_1_b_typed :
    defectionProcOf "63A.1.b" = some (.partyHead, true, false) := by decide +kernel

/-- Substituting 2 NA members with 2 Senate members under `175A.2.vii.prov` leaves
the 13-member JCP roster size and 7-vote majority invariant. -/
theorem jcp_dissolution_preserves_roster_13 :
    match jcpTotalMajOf "175A.2", dissolutionSubOf "175A.2.vii.prov" with
    | some (tot, maj), some (.jcp, .na, .senate, k) =>
      tot = 13 ∧ maj = 7 ∧ k = 2 ∧ tot - k + k = tot ∧ majority.minVotes (tot - k + k) = maj
    | _, _ => False := by
  rw [clause_175A_2_typed, clause_175A_2_vii_prov_typed]; decide

/-- Under `63A.1.b`, defection permits a Party Head declaration after show-cause
opportunity rather than automatic annulment of the vote. -/
theorem art63A_1_b_no_auto_annul :
    match defectionProcOf "63A.1.b" with
    | some (.partyHead, showCause, autoAnnul) =>
      showCause = true ∧ autoAnnul = false
    | _ => False := by
  rw [clause_63A_1_b_typed]; decide

end Godel
