import PkLaw.Basic

namespace Godel

inductive Actor where
  | president | primeMinister | cabinet | nationalAssembly | senate | parliamentJoint
  | provincialAssembly | jcp | specialCommittee | fcc | supremeCourt | highCourt
  | shariatCourt | armedForces | speaker | caretakerCabinet | ecp | partyHead | citizens
  deriving DecidableEq, Repr, Inhabited

structure Anchor where
  ctx : String := "body"
  article : String
  subPath : String := ""
  deriving DecidableEq, Repr, Inhabited

def Anchor.resolvesIn (c : PkLaw.Instr) (a : Anchor) : Bool :=
  c.sections.any fun s =>
    s.ctx == a.ctx && s.label == a.article && s.status.isLive && PkLaw.activeSubExists s a.subPath

private theorem any_witness {xs : List α} {p : α → Bool} :
    xs.any p = true → ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro h; exact Bool.noConfusion h
  | cons y ys ih =>
    cases hp : p y with
    | true => exact fun _ => ⟨y, .head _, hp⟩
    | false =>
      intro h
      rw [List.any, hp] at h
      obtain ⟨x, hm, hx⟩ := ih h
      exact ⟨x, .tail _ hm, hx⟩

theorem Anchor.resolvesIn_sound {c : PkLaw.Instr} {a : Anchor} (h : a.resolvesIn c = true) :
    ∃ s ∈ c.sections, s.ctx = a.ctx ∧ s.label = a.article ∧ s.status = .inForce ∧
      (a.subPath = "" ∨ ∃ u ∈ s.subs, u.path = a.subPath ∧ u.status = .inForce) := by
  obtain ⟨s, hm, hs⟩ := any_witness h
  have andParts {b d : Bool} (hb : (b && d) = true) : b = true ∧ d = true := by
    cases b <;> cases d <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion hb
  have live {st : PkLaw.Status} (hs : st.isLive = true) : st = .inForce := by
    cases st <;> first | rfl | exact Bool.noConfusion hs
  obtain ⟨h1, hsub⟩ := andParts hs
  obtain ⟨h2, hst⟩ := andParts h1
  obtain ⟨hctx, hlab⟩ := andParts h2
  refine ⟨s, hm, beq_iff_eq.mp hctx, beq_iff_eq.mp hlab, live hst, ?_⟩
  cases he : a.subPath == "" with
  | true => exact .inl (beq_iff_eq.mp he)
  | false =>
    unfold PkLaw.activeSubExists at hsub
    rw [he] at hsub
    obtain ⟨u, hu, hmatch⟩ := any_witness hsub
    exact .inr ⟨u, hu, beq_iff_eq.mp (andParts hmatch).1, live (andParts hmatch).2⟩

inductive Base where
  | totalMembership | presentAndVoting | bodyMembers
  deriving DecidableEq, Repr, Inhabited

structure Quota where
  num : Nat
  den : Nat
  strict : Bool
  base : Base
  deriving DecidableEq, Repr, Inhabited

def Quota.metBy (q : Quota) (votes total : Nat) : Bool :=
  if total == 0 || q.den == 0 then false
  else if q.strict then votes * q.den > q.num * total else votes * q.den >= q.num * total

/-- A result above `total` means no attainable vote count; in particular a zero
    base or denominator cannot pass. Otherwise use floor-plus-one or ceiling. -/
def Quota.minVotes (q : Quota) (total : Nat) : Nat :=
  if total == 0 || q.den == 0 then total + 1
  else if q.strict then q.num * total / q.den + 1
  else (q.num * total + (q.den - 1)) / q.den

inductive Power where
  | amendConstitution | legislate | promulgateOrdinance | adviseDissolution
  | proclaimEmergency | suspendRights | callArmedForcesInAid | judicialReview
  | appointFCC | appointChiefJustice | evaluateHighCourtJudges | noConfidence
  | impeachHighOffice | controlArmedForces | alterProvinceLimits | extendNATerm
  | bindPartyVote | requisitionSession
  deriving DecidableEq, Repr, Inhabited

inductive EntrenchmentKind where
  | provincialLimits239_4 | highTreason6_2A | salientFeatures | islamicInjunctions2A_227
  | fundamentalRights8 | highCourtEmergencyShield232_2c
  deriving DecidableEq, Repr, Inhabited

inductive Regime where
  | textual | selfProtecting | salientFeatures | islamicSupremacy
  deriving DecidableEq, Repr, Inhabited

/-- A behavioral assumption of a model, not a statement about any sitting court. -/
inductive CourtPosture where
  | independent | deferentialToOuster | capturedFCC
  deriving DecidableEq, Repr, Inhabited

inductive NABand where
  | none | fifth | quarter | half | twoThirds | all
  deriving DecidableEq, Repr, Inhabited

def NABand.minSeats : NABand → Nat
  | .none => 0 | .fifth => 68 | .quarter => 84 | .half => 169 | .twoThirds => 224 | .all => 336

def NABand.rank : NABand → Nat
  | .none => 0 | .fifth => 1 | .quarter => 2 | .half => 3 | .twoThirds => 4 | .all => 5

inductive SenateBand where
  | none | half | twoThirds | all
  deriving DecidableEq, Repr, Inhabited

def SenateBand.minSeats : SenateBand → Nat
  | .none => 0 | .half => 49 | .twoThirds => 64 | .all => 96

def SenateBand.rank : SenateBand → Nat
  | .none => 0 | .half => 1 | .twoThirds => 2 | .all => 3

inductive BodyChoice where
  | na | senate | eitherHouse | bothHouses | jointSitting | jcp | specialCommittee | provincialAssembly
  deriving DecidableEq, Repr, Inhabited

inductive CourtScope where
  | anyCourt | highCourtArt199
  deriving DecidableEq, Repr, Inhabited

inductive TimeUnit where
  | hours | days | months | years
  deriving DecidableEq, Repr, Inhabited

inductive EntrenchEffect where
  | substantiveTextNoAmendVeto
  | criminalizesSubversion
  | barsJudicialValidation
  | voidsInconsistentLaw
  | forbidsAbridgingLaw
  | requiresStatutoryConformity
  | shieldsHighCourtInEmergency
  | requiresProvincialTwoThirds
  deriving DecidableEq, Repr, Inhabited

inductive GuardCondition where
  | constitutionallyEmpoweredDiscretion
  | noPendingOrPassedNoConfidence
  | noAlternativeMajorityAfterNoConf
  | neitherHouseInSession
  | notDuringBudgetGrants
  | warAggressionOrInternalDisturbance
  | provincialAssemblyResolutionRequired
  | excludesProvincialAssemblyAndHighCourt
  | liftsArts15To19And24UntilEmergencyEnds
  | suspendsCourtEnforcementOfSpecifiedRights
  | byActSubjectToPartXI
  | underFederalDirectionsSubjectToLaw
  deriving DecidableEq, Repr, Inhabited

inductive OfficeRole where
  | chiefJustice | firstFccChief | firstFccBatch | fccJudge
  | caretakerCabinet | serviceChiefs
  deriving DecidableEq, Repr, Inhabited

inductive JurisdictionScope where
  | interGovernmentalOriginalExclusive
  | publicImportanceFundamentalRights
  | highCourtConstitutionalAppeal
  | writWhereNoAdequateRemedy
  | constitutionExcludedFromLawDef
  deriving DecidableEq, Repr, Inhabited

inductive PrecedentExempt where
  | none | exceptFcc
  deriving DecidableEq, Repr, Inhabited

inductive RankScope where
  | threeFiveStarRanks | exPresident
  deriving DecidableEq, Repr, Inhabited

inductive Provision where
  | seatCount (actor : Actor) (seats : Nat)
  | voteRule (power : Power) (body : BodyChoice) (quota : Quota)
  | requisitionRule (body : BodyChoice) (quota : Quota) (summonDays : Nat) (prorogueBy : Actor)
  | deadlineRule (power : Power) (actor : Actor) (amount : Nat) (unit : TimeUnit) (deemedOnExpiry : Bool)
  | windowRule (power : Power) (minDays maxDays : Nat)
  | sessionQuota (body : BodyChoice) (minSessionsPerYear maxGapDays minWorkingDays : Nat)
  | ousterRule (power : Power) (scope : CourtScope) (savesPending : Bool)
  | amendMethod (separateHousesRequired : Bool)
  | amendRoute (naQuota senateQuota : Quota) (assent : Actor)
      (provTrigger : EntrenchmentKind) (provQuota : Quota)
  | amendOuster (forbidsJudicialReview noLimitation : Bool)
  | entrench (kind : EntrenchmentKind) (effect : EntrenchEffect)
  | guardRule (power : Power) (actor : Actor) (cond : GuardCondition)
  | adviceWindowRule (actor : Actor) (reconsiderDays postReconsiderDays : Nat)
  | discretionRule (actor : Actor) (oustsJudicialQuestioning : Bool)
  | layingRule (power : Power) (moneyTarget nonMoneyTarget : BodyChoice) (eitherHouseCanDisapprove : Bool)
  | approvalLayingRule (power : Power) (target : BodyChoice) (separateHouses : Bool)
  | stateEmergencyExemption (liftsArts15To19And24 lapsesOnRevocation : Bool)
  | termExtensionRule (maxYears maxMonthsPostEmergency : Nat)
  | caretakerRule (requiresOppConsultation hasArt224AFallback caretakerAdvisesCabinet : Bool)
  | appointmentRule (role : OfficeRole) (selector consultOrForward appointer : Actor)
      (topSeniorityPool : Nat) (oneTimeTransitional : Bool)
  | transitionalSunset (power : Power) (selfOmitting : Bool)
  | dissolutionSubstitution (body : BodyChoice) (fromHouse toHouse : BodyChoice) (seats : Nat)
  | oversightRule (power : Power) (actor : Actor) (grantsSummaryRemoval : Bool)
  | nominationRight (power : Power) (body : BodyChoice) (anyMemberMayPropose : Bool)
  | jurisdictionRule (court : Actor) (scope : JurisdictionScope) (requiresApplication : Bool)
  | precedentRule (sourceCourt : Actor) (bindsAllOtherCourts : Bool) (exempt : PrecedentExempt)
  | rankPrivilegeRule (power : Power) (scope : RankScope) (forLife liftsOnPublicOffice : Bool)
  | jcpComposition (total majority requisition judicial execTreasurySpeaker barOpp : Nat)
  | specialCommitteeRule (totalNormal twoThirdsNormal totalDissolved twoThirdsDissolved : Nat)
  | timeLimit (power : Power) (days : Nat) (maxExtensions : Option Nat)
  | immunity (actor : Actor) (lifetimeCriminal impeachmentOnly governorInTerm : Bool)
  | immunityException (scope : RankScope) (liftsOnPublicOffice : Bool)
  | antiDefection (actor : Actor) (bindsAmendments bindsNoConf : Bool)
  | defectionProcedure (declarer : Actor) (requiresShowCause autoAnnulsVote : Bool)
  deriving DecidableEq, Repr, Inhabited

structure Clause where
  id : String
  anchor : Anchor
  prov : Provision
  quote : String
  deriving DecidableEq, Repr, Inhabited

end Godel
