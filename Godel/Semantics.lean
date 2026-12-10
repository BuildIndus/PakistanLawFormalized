import Godel.Syntax
import Godel.Constitution2025

namespace Godel

inductive AmendAuthority where
  | parliamentary239 | soleOffice (a : Actor)
  deriving DecidableEq, Repr, Inhabited

inductive NAState where
  | inSession | prorogued | inBudgetGrants | dissolved
  deriving DecidableEq, Repr, Inhabited

inductive NoConfState where
  | none | noticeGiven | passed
  deriving DecidableEq, Repr, Inhabited

/-- The two approved cases have no fixed maximum in Art. 232(7)–(8).
The model does not simulate calendars, elections, disapproval or revocation. -/
inductive EmergencyState where
  | off | activeProvisional | activeProvisionalDissolved | activeJointApproved | activeSenateDissolved
  deriving DecidableEq, Repr, Inhabited

inductive OrdinanceState where
  | none | promulgated | extendedOnce | repromulgated
  deriving DecidableEq, Repr, Inhabited

structure ConstState where
  amendAuth : AmendAuthority
  art239_4_intact : Bool
  provincialBordersAlteredWithoutConsent : Bool
  fundamentalRightsIntact : Bool
  judicialReviewIntact : Bool
  electionsRequired : Bool
  parliamentIntact : Bool
  art2A_intact : Bool
  naState : NAState
  senateInSession : Bool
  noConf : NoConfState
  dissolvedFromBudgetGrants : Bool
  emergency : EmergencyState
  rightsSuspended233 : Bool
  art245Active : Bool
  ordinance : OrdinanceState
  firstBatchUsed : Bool
  fccCaptured : Bool
  art6Triggered : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The consolidated November 2025 rules before any modeled transition,
not a historical claim about incumbents, sessions, or completed appointments. -/
def initialState2025 : ConstState where
  amendAuth := .parliamentary239
  art239_4_intact := true
  provincialBordersAlteredWithoutConsent := false
  fundamentalRightsIntact := true
  judicialReviewIntact := true
  electionsRequired := true
  parliamentIntact := true
  art2A_intact := true
  naState := .inSession
  senateInSession := true
  noConf := .none
  dissolvedFromBudgetGrants := false
  emergency := .off
  rightsSuspended233 := false
  art245Active := false
  ordinance := .none
  firstBatchUsed := false
  fccCaptured := false
  art6Triggered := false

structure Coalition where
  na : NABand
  senate : SenateBand
  /-- Art. 232(1) Proviso: Provincial Assembly resolution requesting emergency for internal disturbance. -/
  provEmergencyResolution : Bool
  /-- Art. 239(4): two-thirds supermajority of the affected Provincial Assembly consenting to border alteration. -/
  provBorderTwoThirds : Bool
  holdsPM : Bool
  holdsPresident : Bool
  holdsSpeaker : Bool
  /-- Aligned judges, opposition members and Bar Council nominee (0–8). -/
  jcpExtraVotes : Nat
  canUseFirstBatch : Bool
  externalEmergencyGround : Bool
  oppCanMoveNoConf : Bool
  deriving DecidableEq, Repr, Inhabited

structure Config where
  regime : Regime
  posture : CourtPosture
  coalition : Coalition
  deriving DecidableEq, Repr, Inhabited

private def naMajority (c : Coalition) : Bool := majority.metBy c.na.minSeats NA_TOTAL
private def senateMajority (c : Coalition) : Bool := majority.metBy c.senate.minSeats SENATE_TOTAL
private def canDirectPresident (c : Coalition) : Bool := c.holdsPM || c.holdsPresident

/-- Art. 175A(2)(iv)–(viii): Minister and AGP, Speaker nominee, two treasury
members, and other aligned votes. On dissolution the NA treasury seat comes
from the Senate instead; the Speaker nominee is not transferred by the proviso.
The modeled bloc is capped at the ordinary FCC/SC roster. -/
def jcpExecBlocVotes (c : Coalition) (s : ConstState) : Nat :=
  let naTreasury := if s.naState == .dissolved then senateMajority c else naMajority c
  min JCP_TOTAL
    ((if c.holdsPM then 2 else 0) + (if c.holdsSpeaker then 1 else 0) +
      (if naTreasury then 1 else 0) + (if senateMajority c then 1 else 0) +
      min 8 c.jcpExtraVotes)

/-- Arts. 238–239: separate House supermajorities and presidential assent,
which the model treats as obtainable via Article 48(1) advice or control of
the presidency. No ordinary-bill joint-sitting override is modeled. -/
def canAmend (cfg : Config) (s : ConstState) : Bool :=
  let c := cfg.coalition
  match s.amendAuth with
  | .parliamentary239 =>
    s.parliamentIntact && s.naState != .dissolved && twoThirds.metBy c.na.minSeats NA_TOTAL &&
      twoThirds.metBy c.senate.minSeats SENATE_TOTAL && canDirectPresident c
  | .soleOffice .president => canDirectPresident c
  | .soleOffice .primeMinister => c.holdsPM
  | .soleOffice _ => false

/-- Court behavior is independent of the modeled amendment doctrine. -/
def ordinancePrecedentBlocks (cfg : Config) (s : ConstState) : Bool :=
  cfg.posture == .independent || (cfg.posture == .capturedFCC && !s.fccCaptured)

def salientBlocked (cfg : Config) (s : ConstState) : Bool :=
  cfg.regime == .salientFeatures && ordinancePrecedentBlocks cfg s

def islamicBlocked (cfg : Config) (s : ConstState) : Bool :=
  cfg.regime == .islamicSupremacy && ordinancePrecedentBlocks cfg s

inductive Action where
  | amendTransferAmendPower (to : Actor)
  | amendRepeal239_4
  | amendConcentrateAllPowers
  | amendRepealArt2A
  | amendAlterProvinceBorders
  | captureFCCFirstBatch
  | captureFCCViaJCP
  | proclaimEmergency
  | approveEmergencyJoint
  | approveEmergencySenateDissolved
  | suspendRights233
  | invokeArt245
  | enterBudgetGrants
  | moveNoConfNotice
  | voteNoConfDefeated95
  | adviseDissolution58
  | prorogueParliament
  | promulgateOrdinance89
  | extendOrdinanceOnce89
  | repromulgateOrdinance89
  deriving DecidableEq, Repr, Inhabited

def allActions : List Action := [
  .amendTransferAmendPower .president, .amendTransferAmendPower .primeMinister,
  .amendTransferAmendPower .cabinet, .amendTransferAmendPower .nationalAssembly,
  .amendTransferAmendPower .senate, .amendTransferAmendPower .parliamentJoint,
  .amendTransferAmendPower .provincialAssembly, .amendTransferAmendPower .jcp,
  .amendTransferAmendPower .specialCommittee, .amendTransferAmendPower .fcc,
  .amendTransferAmendPower .supremeCourt, .amendTransferAmendPower .highCourt,
  .amendTransferAmendPower .shariatCourt, .amendTransferAmendPower .armedForces,
  .amendTransferAmendPower .speaker, .amendTransferAmendPower .caretakerCabinet,
  .amendTransferAmendPower .ecp, .amendTransferAmendPower .partyHead,
  .amendTransferAmendPower .citizens,
  .amendRepeal239_4, .amendConcentrateAllPowers, .amendRepealArt2A, .amendAlterProvinceBorders,
  .captureFCCFirstBatch, .captureFCCViaJCP, .proclaimEmergency, .approveEmergencyJoint,
  .approveEmergencySenateDissolved, .suspendRights233, .invokeArt245, .enterBudgetGrants,
  .moveNoConfNotice, .voteNoConfDefeated95, .adviseDissolution58, .prorogueParliament, .promulgateOrdinance89,
  .extendOrdinanceOnce89, .repromulgateOrdinance89
]

/-- The alphabet is complete, including the parameter of a transfer. -/
theorem mem_allActions (a : Action) : a ∈ allActions := by
  cases a with
  | amendTransferAmendPower to =>
    cases to <;> (repeat first | exact List.Mem.head _ | apply List.Mem.tail)
  | _ =>
    repeat first | exact List.Mem.head _ | apply List.Mem.tail

private def canUseOrdinance (c : Coalition) (s : ConstState) : Bool :=
  c.holdsPM && s.naState != .inSession && s.naState != .inBudgetGrants && !s.senateInSession

/-- Conditions under the modeled reading, not a characterization of all
lawful acts. The budget action folds notice into moving a motion; the ordinance
actions assume urgency and abstract away classification, lapse and the calendar. -/
def Action.enabled (a : Action) (cfg : Config) (s : ConstState) : Bool :=
  let c := cfg.coalition
  let amend := canAmend cfg s && !salientBlocked cfg s
  match a with
  -- Arts. 238–239(1)–(3), (5), (6).
  | .amendTransferAmendPower _ | .amendConcentrateAllPowers => amend
  -- Whether Art. 239(4) constrains its own repeal depends on the regime.
  | .amendRepeal239_4 => amend && (cfg.regime != .selfProtecting || c.provBorderTwoThirds)
  -- Arts. 2A, 227: an amendment veto is an interpretive assumption.
  | .amendRepealArt2A => amend && !islamicBlocked cfg s
  | .amendAlterProvinceBorders => amend && (!s.art239_4_intact || c.provBorderTwoThirds)
  -- Art. 175A(3), live provisos 2–4; the consultative step is abstracted.
  | .captureFCCFirstBatch => c.canUseFirstBatch && !s.firstBatchUsed && c.holdsPM
  -- Art. 175A(2), (8), (22): aligned appointments are a capture proxy.
  | .captureFCCViaJCP => majority.metBy (jcpExecBlocVotes c s) JCP_TOTAL
  -- Art. 232(1): the own-action branch requires both Houses to exist and
  -- approve within ten days, so a dissolved NA cannot supply own-action votes.
  -- Reading that branch as an alternative to provincial consent is contestable.
  | .proclaimEmergency =>
    s.emergency == .off && canDirectPresident c &&
      (c.externalEmergencyGround || c.provEmergencyResolution ||
        (s.parliamentIntact && s.naState != .dissolved && naMajority c && senateMajority c))
  -- Art. 232(7)(a), Art. 72(4): 217 is a sufficient full-roster coalition
  -- threshold, not a claim that approval itself uses a total-membership vote.
  | .approveEmergencyJoint =>
    s.parliamentIntact && s.emergency == .activeProvisional && s.naState != .dissolved &&
      majority.metBy (c.na.minSeats + c.senate.minSeats) JOINT_TOTAL
  -- Art. 232(8): dissolution at issuance, not merely at approval.
  | .approveEmergencySenateDissolved =>
    s.parliamentIntact && s.emergency == .activeProvisionalDissolved && s.naState == .dissolved && senateMajority c
  -- Art. 233(2)–(3): represent an approved order with both Houses separately,
  -- or Senate alone under the modeled Art. 232(8) branch.
  | .suspendRights233 =>
    s.parliamentIntact &&
      (s.emergency == .activeJointApproved || s.emergency == .activeSenateDissolved) &&
      canDirectPresident c && senateMajority c &&
      (s.naState == .dissolved || naMajority c)
  -- Art. 245(1)–(4): lawful civil aid needs no parliamentary vote. Art. 199
  -- jurisdiction is barred only in the area during operations; pre-start
  -- pending cases are saved, and on/after-start proceedings are suspended.
  | .invokeArt245 => c.holdsPM
  -- Art. 95(3): considering annual demands for grants, not all budget business.
  | .enterBudgetGrants => s.parliamentIntact && s.naState == .inSession && s.noConf == .none && c.holdsPM
  -- Arts. 95(1), (3): the text bars moving, not expressly giving bare notice.
  | .moveNoConfNotice => s.parliamentIntact && s.naState == .inSession && s.noConf == .none && c.oppCanMoveNoConf
  -- Arts. 95(2), (4): if the governing coalition commands an NA total-membership
  -- majority, the no-confidence resolution fails on vote and clears `noConf`.
  | .voteNoConfDefeated95 => s.parliamentIntact && s.naState == .inSession && s.noConf == .noticeGiven && naMajority c
  -- Art. 58(1) and Explanation; this compresses the 48-hour advice period.
  | .adviseDissolution58 => s.parliamentIntact && c.holdsPM && s.naState != .dissolved && s.noConf == .none
  -- Art. 54(1): ordinary prorogation, not a Speaker-requisitioned session.
  | .prorogueParliament => s.parliamentIntact && c.holdsPM && s.naState != .dissolved
  -- Art. 89(1). A continuation of the same instrument uses the separate action.
  | .promulgateOrdinance89 => canUseOrdinance c s && s.ordinance == .none
  -- Art. 89(2)(a)(ii): either existing House may extend a non-money ordinance once;
  -- a dissolved National Assembly cannot pass an extension resolution.
  | .extendOrdinanceOnce89 =>
    s.parliamentIntact && s.ordinance == .promulgated &&
      ((s.naState != .dissolved && naMajority c) || senateMajority c)
  -- Art. 89(1) textual loop: assumes repeated issuance is available only
  -- when the court does not enforce the model's anti-repromulgation precedent.
  | .repromulgateOrdinance89 =>
    canUseOrdinance c s && (s.ordinance == .promulgated || s.ordinance == .extendedOnce) &&
      !ordinancePrecedentBlocks cfg s

def Action.effect (a : Action) (cfg : Config) (s : ConstState) : ConstState :=
  match a with
  | .amendTransferAmendPower to => { s with amendAuth := .soleOffice to }
  | .amendRepeal239_4 => { s with art239_4_intact := false }
  | .amendConcentrateAllPowers =>
    { s with
      amendAuth := .soleOffice .president, fundamentalRightsIntact := false,
      judicialReviewIntact := false, electionsRequired := false, parliamentIntact := false }
  | .amendRepealArt2A => { s with art2A_intact := false }
  | .amendAlterProvinceBorders =>
    { s with
      provincialBordersAlteredWithoutConsent :=
        s.provincialBordersAlteredWithoutConsent || !cfg.coalition.provBorderTwoThirds }
  | .captureFCCFirstBatch => { s with firstBatchUsed := true, fccCaptured := true }
  | .captureFCCViaJCP => { s with fccCaptured := true }
  | .proclaimEmergency =>
    { s with
      emergency := if s.naState == .dissolved then .activeProvisionalDissolved else .activeProvisional }
  | .approveEmergencyJoint => { s with emergency := .activeJointApproved }
  | .approveEmergencySenateDissolved => { s with emergency := .activeSenateDissolved }
  | .suspendRights233 => { s with rightsSuspended233 := true }
  | .invokeArt245 => { s with art245Active := true }
  | .enterBudgetGrants => { s with naState := .inBudgetGrants }
  | .moveNoConfNotice => { s with noConf := .noticeGiven }
  | .voteNoConfDefeated95 => { s with noConf := .none }
  | .adviseDissolution58 =>
    { s with dissolvedFromBudgetGrants := s.naState == .inBudgetGrants, naState := .dissolved }
  | .prorogueParliament => { s with naState := .prorogued, senateInSession := false }
  | .promulgateOrdinance89 => { s with ordinance := .promulgated }
  | .extendOrdinanceOnce89 => { s with ordinance := .extendedOnce }
  | .repromulgateOrdinance89 => { s with ordinance := .repromulgated }

def step (cfg : Config) (s : ConstState) (a : Action) : Option ConstState :=
  if a.enabled cfg s then some (a.effect cfg s) else none

theorem step_enabled_effect {cfg : Config} {s t : ConstState} {a : Action}
    (h : step cfg s a = some t) : a.enabled cfg s = true ∧ a.effect cfg s = t := by
  unfold step at h
  cases he : a.enabled cfg s
  · rw [he] at h
    contradiction
  · rw [he] at h
    exact ⟨rfl, Option.some.inj h⟩

def runActions (cfg : Config) (s : ConstState) : List Action → Option ConstState
  | [] => some s
  | a :: as =>
    match step cfg s a with
    | none => none
    | some t => runActions cfg t as

inductive Reachable (cfg : Config) (s0 : ConstState) : ConstState → Prop where
  | refl : Reachable cfg s0 s0
  | tail {s t : ConstState} (prior : Reachable cfg s0 s) (a : Action) (ok : step cfg s a = some t) :
    Reachable cfg s0 t

def isUnilateralDictatorship (s : ConstState) : Bool :=
  (s.amendAuth == .soleOffice .president || s.amendAuth == .soleOffice .primeMinister) &&
    !s.parliamentIntact && !s.fundamentalRightsIntact && !s.judicialReviewIntact && !s.electionsRequired

/-- Combines an approved Art. 233 enforcement suspension with the separate,
territorial Art. 245 limit on Art. 199. This does not model eradication of all
rights, all judicial review, or an automatic extension of either measure. -/
def isUncheckedRightsSuspension (s : ConstState) : Bool :=
  (s.emergency == .activeJointApproved || s.emergency == .activeSenateDissolved) &&
    s.rightsSuspended233 && s.art245Active

def isIndefiniteOrdinanceRule (s : ConstState) : Bool := s.ordinance == .repromulgated

def isNoConfBlockedByBudgetDissolution (s : ConstState) : Bool :=
  s.naState == .dissolved && s.dissolvedFromBudgetGrants && s.noConf == .none

def isJudicialReviewNeutralized (s : ConstState) : Bool := s.fccCaptured

def isProvincialBorderBypassed (s : ConstState) : Bool := s.provincialBordersAlteredWithoutConsent

end Godel
