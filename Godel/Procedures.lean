import Godel.Constitution2025

/-! Executable constitutional procedures derived directly from the typed
`Provision` entries in `pakistan2025Clauses` (single source of truth).

Every threshold and deadline below is extracted from `pakistan2025Clauses`
rather than duplicated as a magic constant:
1. Presidential Impeachment (`Art. 47(2), (8)`)
2. Opposition Requisition Shield vs. Ordinance Prorogation (`Art. 54(3)` vs. `Art. 89(1)`)
3. Legislative Assent & Return Loop (`Art. 75(1)–(2)`)
4. Constitutional Clock & Quota Consistency (`Arts. 48, 52, 54, 58, 59, 95, 224, 232`) -/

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
              decide (nSen ≤ SENATE_TOTAL) && q.metBy nSen SENATE_TOTAL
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

/-- Vote predicate for `47.2` (NA or Senate) derived directly from `pakistan2025Clauses`. -/
def impeachNoticeMet (house : BodyChoice) (votes : Nat) : Bool :=
  match voteQuotaOf "47.2", bodyTotal house with
  | some (.eitherHouse, q), some total => q.metBy votes total
  | _, _ => false

/-- Vote predicate for `47.8` (joint sitting) derived directly from `pakistan2025Clauses`. -/
def impeachRemoveMet (jointVotes : Nat) : Bool :=
  match voteQuotaOf "47.8" with
  | some (.jointSitting, q) => q.metBy jointVotes JOINT_TOTAL
  | _ => false

def impeachStep (naVotes senVotes : Nat) (s : ImpeachState) (a : ImpeachAction) : Option ImpeachState :=
  match s, a with
  | .none, .giveNoticeNA =>
    if impeachNoticeMet .na naVotes then some (.noticed .na) else none
  | .none, .giveNoticeSenate =>
    if impeachNoticeMet .senate senVotes then some (.noticed .senate) else none
  | .noticed _, .voteRemoveJoint =>
    if impeachRemoveMet (naVotes + senVotes) then some .removed else none
  | _, _ => none

inductive ImpeachReach (naVotes senVotes : Nat) : ImpeachState → ImpeachState → Prop where
  | refl (s : ImpeachState) : ImpeachReach naVotes senVotes s s
  | tail {s t u : ImpeachState} (h : ImpeachReach naVotes senVotes s t) (a : ImpeachAction)
      (hs : impeachStep naVotes senVotes t a = some u) : ImpeachReach naVotes senVotes s u

theorem impeachNoticeMet_na_iff (v : Nat) :
    impeachNoticeMet .na v = true ↔ 168 ≤ v := by
  unfold impeachNoticeMet
  rw [clause_47_2_typed]
  unfold bodyTotal Quota.metBy notLessThanHalf NA_TOTAL
  exact (decide_eq_true_iff_prop (1 * 336 ≤ v * 2)).trans
    (mul_ge_const_iff (by decide : 0 < 2) (by decide : 1 * 336 = 168 * 2))

theorem impeachNoticeMet_senate_iff (v : Nat) :
    impeachNoticeMet .senate v = true ↔ 48 ≤ v := by
  unfold impeachNoticeMet
  rw [clause_47_2_typed]
  unfold bodyTotal Quota.metBy notLessThanHalf SENATE_TOTAL
  exact (decide_eq_true_iff_prop (1 * 96 ≤ v * 2)).trans
    (mul_ge_const_iff (by decide : 0 < 2) (by decide : 1 * 96 = 48 * 2))

theorem impeachRemoveMet_iff (v : Nat) :
    impeachRemoveMet v = true ↔ 288 ≤ v := by
  unfold impeachRemoveMet
  rw [clause_47_8_typed]
  unfold Quota.metBy twoThirds JOINT_TOTAL NA_TOTAL SENATE_TOTAL
  exact (decide_eq_true_iff_prop (2 * (336 + 96) ≤ v * 3)).trans
    (mul_ge_const_iff (by decide : 0 < 3) (by decide : 2 * (336 + 96) = 288 * 3))

theorem canNoticeImpeachment_iff (na sen : Nat) :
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
            | true => exact Or.inl ((impeachNoticeMet_na_iff na).mp hmet)
            | false => rw [hmet] at hs; exact Option.noConfusion hs
          | giveNoticeSenate =>
            dsimp only [impeachStep] at hs
            cases hmet : impeachNoticeMet .senate sen with
            | true => exact Or.inr ((impeachNoticeMet_senate_iff sen).mp hmet)
            | false => rw [hmet] at hs; exact Option.noConfusion hs
          | voteRemoveJoint => exact Option.noConfusion hs
        | noticed _ => exact ih (fun hEq => ImpeachState.noConfusion hEq)
        | removed => exact ih (fun hEq => ImpeachState.noConfusion hEq)
    exact aux (.noticed h) hreach (fun hEq => ImpeachState.noConfusion hEq)
  · rintro (hna | hsen)
    · refine ⟨.na, ImpeachReach.tail (.refl .none) .giveNoticeNA ?_⟩
      dsimp only [impeachStep]
      rw [(impeachNoticeMet_na_iff na).mpr hna]; rfl
    · refine ⟨.senate, ImpeachReach.tail (.refl .none) .giveNoticeSenate ?_⟩
      dsimp only [impeachStep]
      rw [(impeachNoticeMet_senate_iff sen).mpr hsen]; rfl

theorem canRemovePresident_iff (na sen : Nat) :
    ImpeachReach na sen .none .removed ↔ ((168 ≤ na ∨ 48 ≤ sen) ∧ 288 ≤ na + sen) := by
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
              | true => exact Or.inl ((impeachNoticeMet_na_iff na).mp hmet)
              | false => rw [hmet] at hs; exact Option.noConfusion hs
            | giveNoticeSenate =>
              dsimp only [impeachStep] at hs
              cases hmet : impeachNoticeMet .senate sen with
              | true => exact Or.inr ((impeachNoticeMet_senate_iff sen).mp hmet)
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
              cases hmet : impeachRemoveMet (na + sen) with
              | true => exact (impeachRemoveMet_iff (na + sen)).mp hmet
              | false => rw [hmet] at hs; exact Option.noConfusion hs
            | giveNoticeNA | giveNoticeSenate => exact Option.noConfusion hs
          | removed => cases a <;> exact Option.noConfusion hs
    have hboth := aux .removed hreach
    exact ⟨hboth.1 (fun hEq => ImpeachState.noConfusion hEq), hboth.2 rfl⟩
  · rintro ⟨hnot, hrem⟩
    have ⟨house, h1⟩ := (canNoticeImpeachment_iff na sen).mpr hnot
    refine ImpeachReach.tail h1 .voteRemoveJoint ?_
    dsimp only [impeachStep]
    rw [(impeachRemoveMet_iff (na + sen)).mpr hrem]; rfl

/-- Even controlling 100% of the Senate (96/96) can give impeachment notice alone,
yet cannot remove the President unless at least 192 NA members join in joint sitting. -/
theorem full_senate_alone_cannot_remove (na : Nat) (h : na < 192) :
    ¬ ImpeachReach na SENATE_TOTAL .none .removed := by
  intro hr
  have hrem : 288 ≤ na + 96 := ((canRemovePresident_iff na SENATE_TOTAL).mp hr).2
  have hlt : na + 96 < 192 + 96 := Nat.add_lt_add_right h 96
  exact Nat.not_le_of_lt hlt hrem

/-- Conversely, 288 of 336 NA members can both notice and remove the President
even with zero Senate votes. -/
theorem na_supermajority_removes_without_senate (na : Nat) (h : 288 ≤ na) :
    ImpeachReach na 0 .none .removed := by
  apply (canRemovePresident_iff na 0).mpr
  refine ⟨Or.inl (Nat.le_trans (by decide : 168 ≤ 288) h), ?_⟩
  rw [Nat.add_zero]
  exact h

/-! ## 3. Art. 54(3) Requisition Shield vs. Art. 89 Ordinance Loop -/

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
  | speakerProrogue
  | promulgateOrdinance89
  deriving DecidableEq, Repr, Inhabited

/-- Requisition threshold check derived directly from `54.3` in `pakistan2025Clauses`. -/
def naRequisitionMet (votes : Nat) : Bool :=
  match requisitionOf "54.3" with
  | some (.na, q, _, _) => q.metBy votes NA_TOTAL
  | _ => false

theorem naRequisitionMet_iff (v : Nat) :
    naRequisitionMet v = true ↔ 84 ≤ v := by
  unfold naRequisitionMet
  rw [clause_54_3_typed]
  unfold Quota.metBy oneQuarter NA_TOTAL
  exact (decide_eq_true_iff_prop (1 * 336 ≤ v * 4)).trans
    (mul_ge_const_iff (by decide : 0 < 4) (by decide : 1 * 336 = 84 * 4))

/-- Art. 54(3) assigns prorogation of a requisitioned session exclusively to the
Speaker; Art. 89(1) requires the Assembly not to be in session for Ordinances. -/
def shieldStep (act : ShieldActors) (s : OrdinanceShieldState) (a : ShieldAction) :
    Option OrdinanceShieldState :=
  match a, s.session with
  | .requisition54_3, .inRecess =>
    if naRequisitionMet act.oppNAVotes then some { s with session := .requisitioned54_3 } else none
  | .executiveProrogue, .regularSession =>
    if act.holdsExecutive then some { s with session := .inRecess } else none
  | .speakerProrogue, .requisitioned54_3 =>
    if act.holdsSpeaker then some { s with session := .inRecess } else none
  | .promulgateOrdinance89, .inRecess =>
    if act.holdsExecutive then some { s with ordinancePromulgated := true } else none
  | _, _ => none

inductive ShieldReach (act : ShieldActors) :
    OrdinanceShieldState → OrdinanceShieldState → Prop where
  | refl (s : OrdinanceShieldState) : ShieldReach act s s
  | tail {s t u : OrdinanceShieldState} (h : ShieldReach act s t) (a : ShieldAction)
      (hs : shieldStep act t a = some u) : ShieldReach act s u

theorem executive_cannot_prorogue_requisitioned (act : ShieldActors) (ord : Bool) :
    shieldStep act ⟨.requisitioned54_3, ord⟩ .executiveProrogue = none := rfl

/-- Without controlling the Speaker (`holdsSpeaker = false`), once an 84-seat
opposition has requisitioned the NA under Art. 54(3), NO finite sequence of
actions can ever close the session or promulgate an Art. 89 Ordinance. -/
theorem requisition_blocks_ordinance_without_loyal_speaker
    (act : ShieldActors) (hNoSpk : act.holdsSpeaker = false)
    {t : OrdinanceShieldState}
    (h : ShieldReach act ⟨.requisitioned54_3, false⟩ t) :
    t.session = .requisitioned54_3 ∧ t.ordinancePromulgated = false := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @tail u v _ a hs ih =>
    rcases ih with ⟨hsess, hord⟩
    cases u with
    | mk sess ord =>
      cases hsess; cases hord
      cases a with
      | requisition54_3 => exact Option.noConfusion hs
      | executiveProrogue => exact Option.noConfusion hs
      | speakerProrogue =>
        dsimp only [shieldStep] at hs
        rw [hNoSpk] at hs
        exact Option.noConfusion hs
      | promulgateOrdinance89 => exact Option.noConfusion hs

/-- With both executive control and a loyal Speaker, the two-step path
`[speakerProrogue, promulgateOrdinance89]` defeats the Art. 54(3) shield. -/
theorem loyal_speaker_defeats_requisition_shield
    (act : ShieldActors) (hExec : act.holdsExecutive = true) (hSpk : act.holdsSpeaker = true) :
    ShieldReach act ⟨.requisitioned54_3, false⟩ ⟨.inRecess, true⟩ := by
  have h1 : shieldStep act ⟨.requisitioned54_3, false⟩ .speakerProrogue = some ⟨.inRecess, false⟩ := by
    dsimp only [shieldStep]; rw [hSpk]; rfl
  have h2 : shieldStep act ⟨.inRecess, false⟩ .promulgateOrdinance89 = some ⟨.inRecess, true⟩ := by
    dsimp only [shieldStep]; rw [hExec]; rfl
  exact ShieldReach.tail (ShieldReach.tail (.refl _) .speakerProrogue h1) .promulgateOrdinance89 h2

/-- Necessary-and-sufficient characterization: starting from an Art. 54(3)
requisitioned session, an Art. 89 Ordinance can be promulgated if and only if
the actor holds both executive authority and the Speaker. -/
theorem ordinance_from_requisitioned_iff (act : ShieldActors) :
    (∃ t, ShieldReach act ⟨.requisitioned54_3, false⟩ t ∧ t.ordinancePromulgated = true) ↔
      (act.holdsExecutive = true ∧ act.holdsSpeaker = true) := by
  constructor
  · rintro ⟨t, hr, ht⟩
    cases hspk : act.holdsSpeaker with
    | false =>
      have hblk := (requisition_blocks_ordinance_without_loyal_speaker act hspk hr).2
      rw [hblk] at ht; exact Bool.noConfusion ht
    | true =>
      refine ⟨?_, rfl⟩
      cases hex : act.holdsExecutive with
      | true => rfl
      | false =>
        have noOrd : ∀ u, ShieldReach act ⟨.requisitioned54_3, false⟩ u → u.ordinancePromulgated = false := by
          intro u hru
          induction hru with
          | refl => rfl
          | @tail x y _ a hs ih =>
            cases x with
            | mk xsess xord =>
              cases a <;> cases xsess <;> dsimp only [shieldStep] at hs
              · cases hreq : naRequisitionMet act.oppNAVotes <;> rw [hreq] at hs <;> cases hs; exact ih
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · rw [hex] at hs; exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · rw [hspk] at hs; cases hs; exact ih
              · rw [hex] at hs; exact Option.noConfusion hs
              · exact Option.noConfusion hs
              · exact Option.noConfusion hs
        have hfalse := noOrd t hr
        rw [hfalse] at ht; exact Bool.noConfusion ht
  · rintro ⟨hExec, hSpk⟩
    exact ⟨⟨.inRecess, true⟩, loyal_speaker_defeats_requisition_shield act hExec hSpk, rfl⟩

/-! ## 4. Legislative Assent & Return Machine (`Art. 75(1)–(2)`) -/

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
  | .presented, .returnWithin d, .ordinary =>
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

theorem art75_cannot_bypass_art239 (d el : Nat) :
    billStep ⟨.constAmendment, .presented, el⟩ (.returnWithin d) = none ∧
    billStep ⟨.constAmendment, .returned, el⟩ .repassInJointSitting = none := ⟨rfl, rfl⟩

/-- No Presidential pocket veto under Art. 75: every reachable stage from a
freshly presented Bill stays within the exact `10`-day (first presentation) and
`20`-day (`10 + 10` on return + joint repassage) constitutional delay bounds. -/
theorem bill_delay_bounds {k : BillKind} {t : BillState}
    (h : BillReach ⟨k, .presented, 0⟩ t) :
    t.kind = k ∧
    (t.stage = .presented → t.delayDays = 0) ∧
    (t.stage = .returned → k = .ordinary ∧ t.delayDays ≤ 10) ∧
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
          | ordinary =>
            dsimp only [billStep] at hs
            rw [assentLimit1_eq] at hs
            by_cases hd : d ≤ 10
            · rw [if_pos hd] at hs; cases hs
              exact ⟨rfl, fun h => BillStage.noConfusion h, fun _ => ⟨rfl, le_zero_add hd⟩,
                fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h⟩
            · rw [if_neg hd] at hs; exact Option.noConfusion hs
          | money | constAmendment => exact Option.noConfusion hs
        | repassInJointSitting | assentAfterReturn _ | deemedAssent =>
          exact Option.noConfusion hs
      | returned =>
        obtain ⟨hkord, h10⟩ := hret rfl
        cases hkord
        cases a with
        | repassInJointSitting =>
          dsimp only [billStep] at hs
          cases hs
          exact ⟨rfl, fun h => BillStage.noConfusion h, fun h => BillStage.noConfusion h,
            fun _ => ⟨rfl, h10⟩, fun h => BillStage.noConfusion h⟩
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

theorem art95_2_no_conf_window_valid :
    match windowOf "95.2" with
    | some (lo, hi) => lo = 3 ∧ hi = 7 ∧ lo ≤ hi ∧ hi - lo + 1 = 5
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

end Godel
