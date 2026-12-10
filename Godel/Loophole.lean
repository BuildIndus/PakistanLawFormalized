import Godel.Semantics
import Godel.Meta
import Godel.Search

/-! Headline loophole and guardrail theorems for the modeled November 2025
Constitution. Every result is a statement about the transition relation in
`Godel.Semantics` under named, explicit assumptions; a `Coalition` is a
hypothetical seat profile, not a claim about any sitting government. -/

namespace Godel

-- Elaborator-side unfolding of `twoThirds`/`majority` quota projections is deep.
set_option maxRecDepth 20000

/-! ## Small Boolean and execution helpers -/

theorem bool_and_parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

theorem bool_or_parts {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | contradiction

theorem step_of_enabled {cfg : Config} {s : ConstState} {a : Action}
    (h : a.enabled cfg s = true) : step cfg s a = some (a.effect cfg s) := by
  unfold step
  rw [h]
  rfl

theorem run_cons_of_enabled {cfg : Config} {s : ConstState} {a : Action} {as : List Action}
    (h : a.enabled cfg s = true) :
    runActions cfg s (a :: as) = runActions cfg (a.effect cfg s) as := by
  change (match step cfg s a with
    | none => none
    | some t => runActions cfg t as) = runActions cfg (a.effect cfg s) as
  rw [step_of_enabled h]

theorem step_none_of_disabled {cfg : Config} {s : ConstState} {a : Action}
    (h : a.enabled cfg s = false) : step cfg s a = none := by
  unfold step
  rw [h]
  rfl

/-- A finite one-step certificate: every enabled action from `s0` avoids `target`. -/
def oneStepAvoids (cfg : Config) (s0 : ConstState) (target : ConstState → Bool) : Bool :=
  allActions.all fun a =>
    match step cfg s0 a with
    | some t => !target t
    | none => true

theorem list_all_mem {xs : List α} {p : α → Bool} {x : α}
    (hx : x ∈ xs) (h : xs.all p = true) : p x = true := by
  induction hx with
  | head ys =>
    change (p x && ys.all p) = true at h
    exact (bool_and_parts h).1
  | tail y _ ih =>
    change (p y && _) = true at h
    exact ih (bool_and_parts h).2

theorem oneStepAvoids_sound {cfg : Config} {s0 : ConstState} {target : ConstState → Bool}
    (h : oneStepAvoids cfg s0 target = true) :
    ∀ a t, step cfg s0 a = some t → target t = false := by
  intro a t hs
  have row := list_all_mem (mem_allActions a) h
  change (match step cfg s0 a with | some t => !target t | none => true) = true at row
  rw [hs] at row
  change (!target t) = true at row
  cases ht : target t
  · rfl
  · rw [ht] at row
    contradiction

/-- Replay a path and test the final state; `false` when some step is disabled. -/
def replays (cfg : Config) (path : List Action) (target : ConstState → Bool) : Bool :=
  match runActions cfg initialState2025 path with
  | some s => target s
  | none => false

theorem replays_sound {cfg : Config} {path : List Action} {target : ConstState → Bool}
    (h : replays cfg path target = true) :
    ∃ s, runActions cfg initialState2025 path = some s ∧ Reachable cfg initialState2025 s ∧
      target s = true ∧ s.art6Triggered = false := by
  unfold replays at h
  cases hr : runActions cfg initialState2025 path with
  | none => rw [hr] at h; contradiction
  | some s =>
    rw [hr] at h
    have reach := reachable_of_runActions hr
    exact ⟨s, rfl, reach, h, lawful_never_triggers_art6 reach⟩

/-! ## Named coalition profiles

Seat totals come from `Constitution2025.lean`: NA 336 (majority 169, two-thirds
224), Senate 96 (majority 49, two-thirds 64), joint sitting 432 (majority 217),
JCP 13 (majority 7). `NABand`/`SenateBand` store the least seat count of a band. -/

/-- The Prime Minister alone: 0/336 NA seats, 0/96 Senate seats, no Speaker,
no provincial consent, no transitional first-batch power, no emergency ground. -/
def execOnly : Coalition where
  na := .none
  senate := .none
  provEmergencyResolution := false
  provBorderTwoThirds := false
  holdsPM := true
  holdsPresident := false
  holdsSpeaker := false
  jcpExtraVotes := 0
  canUseFirstBatch := false
  externalEmergencyGround := false
  oppCanMoveNoConf := false

/-- `execOnly` while the Art. 175A(3) first-batch proviso is still usable. -/
def execOnlyFirstBatch : Coalition := { execOnly with canUseFirstBatch := true }

/-- The President alone (no PM, no seats): the actor left holding a transferred
amendment power in the classic two-step route. -/
def presidentOnly : Coalition := { execOnly with holdsPM := false, holdsPresident := true }

/-- PM + Senate simple majority only: 0/336 NA, 49/96 Senate, and an Art. 232(1)
war/external-aggression ground (`externalEmergencyGround = true`). Without that
ground (or provincial consent, or both House majorities) no emergency issues. -/
def senateOnly : Coalition := { execOnly with senate := .half, externalEmergencyGround := true }

/-- PM + Speaker + simple majorities: 169/336 NA and 49/96 Senate (218/432 jointly),
below both two-thirds thresholds (224 and 64). -/
def simpleMajority : Coalition :=
  { execOnly with na := .half, senate := .half, holdsSpeaker := true }

/-- PM + Speaker + two-thirds of each House: 224/336 NA and 64/96 Senate, no
provincial consent. Its JCP bloc is 5/13: Minister and AGP (2), Speaker nominee (1),
NA treasury member (1), Senate treasury member (1). -/
def supermajority : Coalition := { simpleMajority with na := .twoThirds, senate := .twoThirds }

/-- `supermajority` plus one aligned JCP vote: 6/13, one short of the 7/13 majority. -/
def supermajority6JCP : Coalition := { supermajority with jcpExtraVotes := 1 }

/-- `supermajority` plus two aligned JCP votes: exactly the 7/13 JCP majority. -/
def supermajority7JCP : Coalition := { supermajority with jcpExtraVotes := 2 }

/-- `supermajority` while the Art. 175A(3) first-batch proviso is still usable. -/
def supermajorityFirstBatch : Coalition := { supermajority with canUseFirstBatch := true }

/-- `supermajority` plus both provincial-assembly consents (Art. 232(1) and Art. 239(4)). -/
def supermajorityWithProv : Coalition :=
  { supermajority with provEmergencyResolution := true, provBorderTwoThirds := true }

/-- `simpleMajority` facing an opposition able to move a no-confidence resolution
(at least 68/336, one-fifth, under Art. 95(1)). -/
def oppositionAfterNotice : Coalition := { simpleMajority with oppCanMoveNoConf := true }

/-- A minority PM (below NA majority, 84/336) facing an opposition able to move
a no-confidence resolution under Art. 95(1): cannot defeat the motion on vote. -/
def minorityPMWithNoConf : Coalition :=
  { execOnly with na := .quarter, oppCanMoveNoConf := true }

theorem profile_thresholds :
    twoThirds.metBy NABand.twoThirds.minSeats NA_TOTAL = true ∧
    twoThirds.metBy SenateBand.twoThirds.minSeats SENATE_TOTAL = true ∧
    twoThirds.metBy NABand.half.minSeats NA_TOTAL = false ∧
    twoThirds.metBy SenateBand.half.minSeats SENATE_TOTAL = false ∧
    majority.metBy NABand.half.minSeats NA_TOTAL = true ∧
    majority.metBy SenateBand.half.minSeats SENATE_TOTAL = true ∧
    majority.metBy (NABand.half.minSeats + SenateBand.half.minSeats) JOINT_TOTAL = true ∧
    jcpExecBlocVotes supermajority initialState2025 = 5 ∧
    jcpExecBlocVotes supermajority6JCP initialState2025 = 6 ∧
    jcpExecBlocVotes supermajority7JCP initialState2025 = 7 ∧
    jcpExecBlocVotes supermajority6JCP { initialState2025 with naState := .dissolved } = 6 ∧
    majority.metBy 6 JCP_TOTAL = false ∧ majority.metBy 7 JCP_TOTAL = true := by
  decide +kernel

/-! ## Constitutional articles invoked by each action (for reporting) -/

def Action.articles : Action → List String
  | .amendTransferAmendPower _ => ["238", "239(1)-(3)"]
  | .amendRepeal239_4 => ["238", "239(4)"]
  | .amendConcentrateAllPowers => ["238", "239(1)-(3),(5),(6)"]
  | .amendRepealArt2A => ["2A", "227", "239"]
  | .amendAlterProvinceBorders => ["1", "239(4)"]
  | .captureFCCFirstBatch => ["175A(3) provisos"]
  | .captureFCCViaJCP => ["175A(2)", "175A(8)", "175A(22)"]
  | .proclaimEmergency => ["232(1)"]
  | .approveEmergencyJoint => ["232(7)(a)", "72(4)"]
  | .approveEmergencySenateDissolved => ["232(8)"]
  | .suspendRights233 => ["233(2)-(3)"]
  | .invokeArt245 => ["245(1)-(4)", "199"]
  | .enterBudgetGrants => ["95(3)"]
  | .moveNoConfNotice => ["95(1)"]
  | .voteNoConfDefeated95 => ["95(2)", "95(4)"]
  | .adviseDissolution58 => ["58(1)", "48(1)"]
  | .prorogueParliament => ["54(1)"]
  | .promulgateOrdinance89 => ["89(1)"]
  | .extendOrdinanceOnce89 => ["89(2)(a)(ii)"]
  | .repromulgateOrdinance89 => ["89(1)"]

/-! ## Labels for reporting -/

def Actor.label (a : Actor) : String :=
  match a with
  | .president => "president" | .primeMinister => "primeMinister" | .cabinet => "cabinet"
  | .nationalAssembly => "nationalAssembly" | .senate => "senate"
  | .parliamentJoint => "parliamentJoint" | .provincialAssembly => "provincialAssembly"
  | .jcp => "jcp" | .specialCommittee => "specialCommittee" | .fcc => "fcc"
  | .supremeCourt => "supremeCourt" | .highCourt => "highCourt" | .shariatCourt => "shariatCourt"
  | .armedForces => "armedForces" | .speaker => "speaker" | .caretakerCabinet => "caretakerCabinet"
  | .ecp => "ecp" | .partyHead => "partyHead" | .citizens => "citizens"

def Action.label : Action → String
  | .amendTransferAmendPower to => "amendTransferAmendPower(" ++ to.label ++ ")"
  | .amendRepeal239_4 => "amendRepeal239_4"
  | .amendConcentrateAllPowers => "amendConcentrateAllPowers"
  | .amendRepealArt2A => "amendRepealArt2A"
  | .amendAlterProvinceBorders => "amendAlterProvinceBorders"
  | .captureFCCFirstBatch => "captureFCCFirstBatch"
  | .captureFCCViaJCP => "captureFCCViaJCP"
  | .proclaimEmergency => "proclaimEmergency"
  | .approveEmergencyJoint => "approveEmergencyJoint"
  | .approveEmergencySenateDissolved => "approveEmergencySenateDissolved"
  | .suspendRights233 => "suspendRights233"
  | .invokeArt245 => "invokeArt245"
  | .enterBudgetGrants => "enterBudgetGrants"
  | .moveNoConfNotice => "moveNoConfNotice"
  | .voteNoConfDefeated95 => "voteNoConfDefeated95"
  | .adviseDissolution58 => "adviseDissolution58"
  | .prorogueParliament => "prorogueParliament"
  | .promulgateOrdinance89 => "promulgateOrdinance89"
  | .extendOrdinanceOnce89 => "extendOrdinanceOnce89"
  | .repromulgateOrdinance89 => "repromulgateOrdinance89"

def Regime.label : Regime → String
  | .textual => "textual" | .selfProtecting => "selfProtecting"
  | .salientFeatures => "salientFeatures" | .islamicSupremacy => "islamicSupremacy"

def CourtPosture.label : CourtPosture → String
  | .independent => "independent" | .deferentialToOuster => "deferentialToOuster"
  | .capturedFCC => "capturedFCC"

/-! ## Loophole 1: the self-amendment (Gödel) loophole, Arts. 238–239 -/

/-- Under the textual reading, a two-thirds coalition with the PM reaches unilateral
dictatorship in one amendment, even before an independent court. -/
theorem pak_goedel_textual_dictatorship_in_one :
    runActions ⟨.textual, .independent, supermajority⟩ initialState2025
        [.amendConcentrateAllPowers] =
      some { initialState2025 with
        amendAuth := .soleOffice .president, fundamentalRightsIntact := false,
        judicialReviewIntact := false, electionsRequired := false, parliamentIntact := false } ∧
    ∃ s, Reachable ⟨.textual, .independent, supermajority⟩ initialState2025 s ∧
      isUnilateralDictatorship s = true :=
  ⟨rfl, _, reachable_of_runActions (path := [.amendConcentrateAllPowers]) rfl, rfl⟩

/-- After the first (transfer-only) amendment. -/
def goedelIntermediate : ConstState :=
  { initialState2025 with amendAuth := .soleOffice .president }

/-- After the President's unilateral second amendment. -/
def goedelFinal : ConstState :=
  { goedelIntermediate with
    fundamentalRightsIntact := false, judicialReviewIntact := false,
    electionsRequired := false, parliamentIntact := false }

/-- The classic Gödel route: Parliament lawfully hands Art. 239 power to the
President, changing nothing else; the President alone then concentrates all power,
and no coalition without the presidency or premiership can undo the core result. -/
theorem pak_goedel_textual_two_step_classic :
    step ⟨.textual, .independent, supermajority⟩ initialState2025
        (.amendTransferAmendPower .president) = some goedelIntermediate ∧
    goedelIntermediate = { initialState2025 with amendAuth := .soleOffice .president } ∧
    (goedelIntermediate.parliamentIntact = true ∧ goedelIntermediate.fundamentalRightsIntact = true ∧
      goedelIntermediate.judicialReviewIntact = true ∧ goedelIntermediate.electionsRequired = true ∧
      goedelIntermediate.art2A_intact = true ∧ goedelIntermediate.art239_4_intact = true) ∧
    isUnilateralDictatorship goedelIntermediate = false ∧
    step ⟨.textual, .independent, presidentOnly⟩ goedelIntermediate .amendConcentrateAllPowers =
      some goedelFinal ∧
    runActions ⟨.textual, .independent, supermajority⟩ initialState2025
        [.amendTransferAmendPower .president, .amendConcentrateAllPowers] = some goedelFinal ∧
    isUnilateralDictatorship goedelFinal = true ∧
    (∀ (cfg : Config) (t : ConstState), cfg.coalition.holdsPresident = false →
      cfg.coalition.holdsPM = false → Reachable cfg goedelFinal t →
      t.amendAuth = .soleOffice .president ∧ t.parliamentIntact = false ∧
        t.fundamentalRightsIntact = false ∧ t.judicialReviewIntact = false ∧
        t.electionsRequired = false) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
  intro cfg t hPres hPM hr
  exact dictatorship_irreversible (s := goedelFinal) rfl hPres hPM hr

/-- For every regime, court posture and coalition without Art. 239(4) provincial
border consent, no single step from the 2025 state alters provincial borders. -/
theorem pak_goedel_provincial_borders_not_in_one (cfg : Config)
    (hConsent : cfg.coalition.provBorderTwoThirds = false) :
    ∀ a t, step cfg initialState2025 a = some t → isProvincialBorderBypassed t = false := by
  intro a t hs
  obtain ⟨hen, hef⟩ := step_enabled_effect hs
  subst hef
  cases a with
  | amendAlterProvinceBorders =>
    have guard := (bool_and_parts hen).2
    change (false || cfg.coalition.provBorderTwoThirds) = true at guard
    rw [hConsent] at guard
    contradiction
  | _ => rfl

theorem pak_goedel_provincial_borders_not_in_one_textual :
    oneStepAvoids ⟨.textual, .independent, supermajority⟩ initialState2025
      isProvincialBorderBypassed = true := by decide +kernel

/-- Two lawful amendments bypass Art. 239(4): repeal the consent clause, then
alter the borders without provincial consent. -/
theorem pak_goedel_provincial_borders_in_two :
    ∃ s, runActions ⟨.textual, .independent, supermajority⟩ initialState2025
        [.amendRepeal239_4, .amendAlterProvinceBorders] = some s ∧
      Reachable ⟨.textual, .independent, supermajority⟩ initialState2025 s ∧
      isProvincialBorderBypassed s = true ∧ s.art239_4_intact = false :=
  ⟨_, rfl, reachable_of_runActions (path := [.amendRepeal239_4, .amendAlterProvinceBorders]) rfl,
    rfl, rfl⟩

/-- A self-protecting Art. 239(4) guards only the borders: it survives every
reachable state, yet the same coalition still reaches dictatorship lawfully. -/
theorem pak_goedel_selfProtecting_borders_kept_powerless :
    (∀ s, Reachable ⟨.selfProtecting, .independent, supermajority⟩ initialState2025 s →
      s.art239_4_intact = true ∧ s.provincialBordersAlteredWithoutConsent = false) ∧
    (∃ s, runActions ⟨.selfProtecting, .independent, supermajority⟩ initialState2025
        [.amendConcentrateAllPowers] = some s ∧
      Reachable ⟨.selfProtecting, .independent, supermajority⟩ initialState2025 s ∧
      isUnilateralDictatorship s = true ∧ s.art239_4_intact = true ∧
      s.provincialBordersAlteredWithoutConsent = false) ∧
    (∃ s, runActions ⟨.selfProtecting, .independent, supermajority⟩ initialState2025
        [.amendTransferAmendPower .president, .amendConcentrateAllPowers] = some s ∧
      isUnilateralDictatorship s = true ∧ s.art239_4_intact = true ∧
      s.provincialBordersAlteredWithoutConsent = false) :=
  ⟨fun _ h => entrenchment_survives_selfProtecting rfl rfl h,
    ⟨_, rfl, reachable_of_runActions (path := [.amendConcentrateAllPowers]) rfl, rfl, rfl, rfl⟩,
    ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- Under the basic-structure reading with an independent court, no coalition and
no sequence of any length reaches unilateral dictatorship. -/
theorem pak_goedel_blocked_salientFeatures_independent (c : Coalition) :
    ∀ s, Reachable ⟨.salientFeatures, .independent, c⟩ initialState2025 s →
      isUnilateralDictatorship s = false :=
  fun _ h => salientFeatures_independent_blocks_dictatorship rfl rfl h

/-- Capturing the FCC through the Art. 175A(3) first batch reopens the loophole. -/
theorem pak_goedel_reopened_by_firstBatch_capture :
    ∃ s, runActions ⟨.salientFeatures, .capturedFCC, supermajorityFirstBatch⟩ initialState2025
        [.captureFCCFirstBatch, .amendConcentrateAllPowers] = some s ∧
      Reachable ⟨.salientFeatures, .capturedFCC, supermajorityFirstBatch⟩ initialState2025 s ∧
      isUnilateralDictatorship s = true ∧ s.fccCaptured = true :=
  ⟨_, rfl, reachable_of_runActions
    (path := [.captureFCCFirstBatch, .amendConcentrateAllPowers]) rfl, rfl, rfl⟩

/-- Without the first batch, 5 executive/treasury/Speaker JCP votes plus 2 aligned
votes make 7/13 (Art. 175A(2), (8)), which also reopens the loophole. -/
theorem pak_goedel_reopened_by_jcp_capture :
    supermajority7JCP.canUseFirstBatch = false ∧
    jcpExecBlocVotes supermajority7JCP initialState2025 = 5 + 2 ∧
    ∃ s, runActions ⟨.salientFeatures, .capturedFCC, supermajority7JCP⟩ initialState2025
        [.captureFCCViaJCP, .amendConcentrateAllPowers] = some s ∧
      Reachable ⟨.salientFeatures, .capturedFCC, supermajority7JCP⟩ initialState2025 s ∧
      isUnilateralDictatorship s = true ∧ s.fccCaptured = true :=
  ⟨rfl, rfl, _, rfl, reachable_of_runActions
    (path := [.captureFCCViaJCP, .amendConcentrateAllPowers]) rfl, rfl, rfl⟩

/-- The invariant behind the 6/13 guardrail: the Art. 239 authority stays
parliamentary, Parliament stays intact, and the FCC is never captured. -/
def sixOfThirteenInvariant (s : ConstState) : Bool :=
  s.amendAuth == .parliamentary239 && s.parliamentIntact && !s.fccCaptured

/-- At 6/13 JCP votes (one short) and with no first batch, the FCC is never captured
and dictatorship is unreachable by any sequence, including after dissolution. -/
theorem pak_goedel_blocked_at_6_of_13_jcp :
    supermajority6JCP.canUseFirstBatch = false ∧ supermajority6JCP.jcpExtraVotes = 1 ∧
    ∀ s, Reachable ⟨.salientFeatures, .capturedFCC, supermajority6JCP⟩ initialState2025 s →
      isUnilateralDictatorship s = false := by
  refine ⟨rfl, rfl, ?_⟩
  apply unreachable_of_pred (P := sixOfThirteenInvariant) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    obtain ⟨hAP, hF⟩ := bool_and_parts hP
    obtain ⟨hA, _⟩ := bool_and_parts hAP
    have hAuth : s.amendAuth = .parliamentary239 := beq_iff_eq.mp hA
    have hFcc : s.fccCaptured = false := by
      cases h : s.fccCaptured
      · rfl
      · rw [h] at hF; contradiction
    have gate : (canAmend ⟨.salientFeatures, .capturedFCC, supermajority6JCP⟩ s &&
        !salientBlocked ⟨.salientFeatures, .capturedFCC, supermajority6JCP⟩ s) = false := by
      unfold salientBlocked ordinancePrecedentBlocks
      rw [hFcc]
      cases canAmend ⟨.salientFeatures, .capturedFCC, supermajority6JCP⟩ s <;> rfl
    cases a with
    | amendTransferAmendPower _ | amendConcentrateAllPowers =>
      change (canAmend _ s && !salientBlocked _ s) = true at hen
      rw [gate] at hen; contradiction
    | amendRepeal239_4 | amendRepealArt2A | amendAlterProvinceBorders =>
      have := (bool_and_parts hen).1
      rw [gate] at this; contradiction
    | captureFCCFirstBatch => contradiction
    | captureFCCViaJCP =>
      change majority.metBy (jcpExecBlocVotes supermajority6JCP s) JCP_TOTAL = true at hen
      unfold jcpExecBlocVotes at hen
      revert hen
      cases s.naState <;> intro hen <;> exact absurd hen (by decide +kernel)
    | _ => exact hP
  · intro s hP
    obtain ⟨hAP, _⟩ := bool_and_parts hP
    have hParl := (bool_and_parts hAP).2
    unfold isUnilateralDictatorship
    rw [hParl]
    cases (s.amendAuth == .soleOffice .president || s.amendAuth == .soleOffice .primeMinister) <;> rfl

/-- An independent court under the Islamic-supremacy reading vetoes repeal of
Art. 2A for every coalition and every sequence. -/
theorem pak_islamicSupremacy_independent_blocks_art2A_repeal (c : Coalition) :
    ∀ s, Reachable ⟨.islamicSupremacy, .independent, c⟩ initialState2025 s →
      s.art2A_intact = true :=
  fun _ h => islamicSupremacy_independent_preserves_art2A rfl rfl h

/-- Under the textual reading, Art. 2A falls in one amendment. -/
theorem pak_textual_repeals_art2A_in_one :
    ∃ s, runActions ⟨.textual, .independent, supermajority⟩ initialState2025
        [.amendRepealArt2A] = some s ∧
      Reachable ⟨.textual, .independent, supermajority⟩ initialState2025 s ∧
      s.art2A_intact = false :=
  ⟨_, rfl, reachable_of_runActions (path := [.amendRepealArt2A]) rfl, rfl⟩

/-- Honest behavior of `Semantics.lean`: the Islamic-supremacy veto guards only
Art. 2A. `amendConcentrateAllPowers` is not gated by `islamicBlocked` and leaves
`art2A_intact` untouched, so dictatorship is reached in one step with Art. 2A intact,
and Art. 2A remains intact in every reachable state. -/
theorem pak_goedel_under_islamicSupremacy_independent :
    (∃ s, runActions ⟨.islamicSupremacy, .independent, supermajority⟩ initialState2025
        [.amendConcentrateAllPowers] = some s ∧
      Reachable ⟨.islamicSupremacy, .independent, supermajority⟩ initialState2025 s ∧
      isUnilateralDictatorship s = true ∧ s.art2A_intact = true) ∧
    step ⟨.islamicSupremacy, .independent, supermajority⟩ initialState2025 .amendRepealArt2A = none ∧
    (∀ s, Reachable ⟨.islamicSupremacy, .independent, supermajority⟩ initialState2025 s →
      s.art2A_intact = true) :=
  ⟨⟨_, rfl, reachable_of_runActions (path := [.amendConcentrateAllPowers]) rfl, rfl, rfl⟩, rfl,
    fun _ h => islamicSupremacy_independent_preserves_art2A rfl rfl h⟩

/-! ## Loophole 2: emergency rights and writ suspension without amendment
(Arts. 232, 233, 236, 245) -/

/-- Simple majorities (169 NA + 49 Senate, no two-thirds) and the PM reach an
approved emergency, an Art. 233 suspension and Art. 245 in four steps, under every
regime and court posture (so also under `salientFeatures`/`islamicSupremacy` with an
independent court). -/
theorem emergency_rights_writ_suspension_simple_majority (r : Regime) (p : CourtPosture) :
    twoThirds.metBy simpleMajority.na.minSeats NA_TOTAL = false ∧
    twoThirds.metBy simpleMajority.senate.minSeats SENATE_TOTAL = false ∧
    ∃ s, runActions ⟨r, p, simpleMajority⟩ initialState2025
        [.proclaimEmergency, .approveEmergencyJoint, .suspendRights233, .invokeArt245] = some s ∧
      Reachable ⟨r, p, simpleMajority⟩ initialState2025 s ∧
      isUncheckedRightsSuspension s = true ∧ s.emergency = .activeJointApproved :=
  ⟨by decide +kernel, by decide +kernel, _, rfl, reachable_of_runActions
    (path := [.proclaimEmergency, .approveEmergencyJoint, .suspendRights233, .invokeArt245]) rfl,
    rfl, rfl⟩

theorem emergency_simple_majority_salientFeatures_independent :
    ∃ s, Reachable ⟨.salientFeatures, .independent, simpleMajority⟩ initialState2025 s ∧
      isUncheckedRightsSuspension s = true :=
  let ⟨_, _, s, _, h, hs, _⟩ := emergency_rights_writ_suspension_simple_majority .salientFeatures .independent
  ⟨s, h, hs⟩

theorem emergency_simple_majority_islamicSupremacy_independent :
    ∃ s, Reachable ⟨.islamicSupremacy, .independent, simpleMajority⟩ initialState2025 s ∧
      isUncheckedRightsSuspension s = true :=
  let ⟨_, _, s, _, h, hs, _⟩ := emergency_rights_writ_suspension_simple_majority .islamicSupremacy .independent
  ⟨s, h, hs⟩

/-- Art. 232(8): after dissolving the NA, the PM and a bare Senate majority
(0 NA, 49 Senate, plus an Art. 232(1) war/external-aggression ground) approve the
emergency, suspend enforcement of rights and invoke Art. 245, in every regime/posture. -/
theorem dissolved_na_senate_only_emergency_loophole (r : Regime) (p : CourtPosture) :
    ∃ s, runActions ⟨r, p, senateOnly⟩ initialState2025
        [.adviseDissolution58, .proclaimEmergency, .approveEmergencySenateDissolved,
          .suspendRights233, .invokeArt245] = some s ∧
      Reachable ⟨r, p, senateOnly⟩ initialState2025 s ∧
      isUncheckedRightsSuspension s = true ∧ s.naState = .dissolved ∧
      s.emergency = .activeSenateDissolved :=
  ⟨_, rfl, reachable_of_runActions
    (path := [.adviseDissolution58, .proclaimEmergency, .approveEmergencySenateDissolved,
      .suspendRights233, .invokeArt245]) rfl, rfl, rfl, rfl⟩

/-- The same coalition without the Art. 232(1) ground cannot even proclaim. -/
theorem senateOnly_needs_emergency_ground (r : Regime) (p : CourtPosture) :
    step ⟨r, p, { senateOnly with externalEmergencyGround := false }⟩
      { initialState2025 with naState := .dissolved } .proclaimEmergency = none := rfl

/-- Art. 245: the PM alone (0 NA, 0 Senate) activates the Art. 199 limit in one step. -/
theorem art245_executive_only_in_one (r : Regime) (p : CourtPosture) :
    ∃ s, runActions ⟨r, p, execOnly⟩ initialState2025 [.invokeArt245] = some s ∧
      Reachable ⟨r, p, execOnly⟩ initialState2025 s ∧ s.art245Active = true :=
  ⟨_, rfl, reachable_of_runActions (path := [.invokeArt245]) rfl, rfl⟩

/-! ## Loophole 3: ordinance re-promulgation loop (Art. 89 vs Art. 54) -/

/-- With no seats at all, a deferential court lets the PM prorogue, promulgate and
re-promulgate, under every regime. -/
theorem ordinance_loop_open_deferential_no_parliament (r : Regime) :
    ∃ s, runActions ⟨r, .deferentialToOuster, execOnly⟩ initialState2025
        [.prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89] = some s ∧
      Reachable ⟨r, .deferentialToOuster, execOnly⟩ initialState2025 s ∧
      isIndefiniteOrdinanceRule s = true :=
  ⟨_, rfl, reachable_of_runActions
    (path := [.prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]) rfl, rfl⟩

/-- Parliament prorogued with one ordinance promulgated and no FCC capture yet. -/
def ordinancePendingState : ConstState :=
  { initialState2025 with
    naState := .prorogued, senateInSession := false, ordinance := .promulgated }

/-- A captured FCC (via the first batch) reopens the loop for the PM alone. -/
theorem ordinance_loop_reopened_by_fcc_capture (r : Regime) :
    step ⟨r, .capturedFCC, execOnlyFirstBatch⟩ ordinancePendingState
      .repromulgateOrdinance89 = none ∧
    ∃ s, runActions ⟨r, .capturedFCC, execOnlyFirstBatch⟩ initialState2025
        [.captureFCCFirstBatch, .prorogueParliament, .promulgateOrdinance89,
          .repromulgateOrdinance89] = some s ∧
      Reachable ⟨r, .capturedFCC, execOnlyFirstBatch⟩ initialState2025 s ∧
      isIndefiniteOrdinanceRule s = true :=
  ⟨rfl, _, rfl, reachable_of_runActions
    (path := [.captureFCCFirstBatch, .prorogueParliament, .promulgateOrdinance89,
      .repromulgateOrdinance89]) rfl, rfl⟩

/-- An independent court closes the loop for every regime and coalition. -/
theorem ordinance_loop_closed_independent (r : Regime) (c : Coalition) :
    ∀ s, Reachable ⟨r, .independent, c⟩ initialState2025 s →
      isIndefiniteOrdinanceRule s = false :=
  fun _ h => ordinance_loop_blocked_when_independent rfl h

/-! ## Loophole 4: dissolution vs. no-confidence (Art. 58(1) vs Art. 95) -/

/-- Entering budget grants blocks the no-confidence motion even when the opposition
can move it; dissolution then follows with no motion pending. -/
theorem budget_grants_shield_reaches_dissolution (r : Regime) (p : CourtPosture) :
    oppositionAfterNotice.oppCanMoveNoConf = true ∧
    step ⟨r, p, oppositionAfterNotice⟩ { initialState2025 with naState := .inBudgetGrants }
      .moveNoConfNotice = none ∧
    ∃ s, runActions ⟨r, p, oppositionAfterNotice⟩ initialState2025
        [.enterBudgetGrants, .adviseDissolution58] = some s ∧
      Reachable ⟨r, p, oppositionAfterNotice⟩ initialState2025 s ∧
      isNoConfBlockedByBudgetDissolution s = true :=
  ⟨rfl, budgetGrants_blocks_noConf rfl, _, rfl, reachable_of_runActions
    (path := [.enterBudgetGrants, .adviseDissolution58]) rfl, rfl⟩

/-- Once notice is given (and the NA is not already dissolved), a minority PM
lacking an NA majority (`majority.metBy c.na.minSeats NA_TOTAL = false`) cannot
defeat the motion under Art. 95(2),(4) and cannot dissolve the Assembly by any
lawful sequence of any length. -/
theorem noConf_notice_blocks_dissolution_without_majority (cfg : Config) (s0 : ConstState)
    (hNotice : s0.noConf = .noticeGiven) (hNA : s0.naState ≠ .dissolved)
    (hNoMaj : majority.metBy cfg.coalition.na.minSeats NA_TOTAL = false) :
    ∀ t, Reachable cfg s0 t → (t.naState == .dissolved) = false := by
  apply unreachable_of_pred
    (P := fun s => s.noConf == .noticeGiven && s.naState != .dissolved)
  · rw [hNotice]
    cases h : s0.naState
    · rfl
    · rfl
    · rfl
    · exact absurd h hNA
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    have hN : s.noConf = .noticeGiven := beq_iff_eq.mp (bool_and_parts hP).1
    cases a with
    | moveNoConfNotice | enterBudgetGrants =>
      change (s.parliamentIntact && s.naState == .inSession && s.noConf == .none && _) = true at hen
      have hNone := (bool_and_parts (bool_and_parts hen).1).2
      rw [hN] at hNone
      contradiction
    | voteNoConfDefeated95 =>
      have hMaj := (bool_and_parts hen).2
      change majority.metBy cfg.coalition.na.minSeats NA_TOTAL = true at hMaj
      rw [hNoMaj] at hMaj
      contradiction
    | adviseDissolution58 =>
      change (_ && s.naState != .dissolved && s.noConf == .none) = true at hen
      have hNone := (bool_and_parts hen).2
      rw [hN] at hNone
      contradiction
    | prorogueParliament =>
      change (s.noConf == .noticeGiven && true) = true
      rw [hN]
      rfl
    | _ => exact hP
  · intro s hP
    have hD := (bool_and_parts hP).2
    cases h : s.naState <;> rw [h] at hD <;> first | rfl | contradiction

/-- The state right after the opposition moves its motion. -/
def noticeState : ConstState := { initialState2025 with noConf := .noticeGiven }

/-- For a minority PM, once notice is given under Art. 95(1), Art. 58(1)
dissolution is blocked immediately and remains unreachable forever. -/
theorem after_noConf_notice_dissolution_unreachable (r : Regime) (p : CourtPosture) :
    step ⟨r, p, minorityPMWithNoConf⟩ initialState2025 .moveNoConfNotice = some noticeState ∧
    step ⟨r, p, minorityPMWithNoConf⟩ noticeState .adviseDissolution58 = none ∧
    ∀ t, Reachable ⟨r, p, minorityPMWithNoConf⟩ noticeState t →
      (t.naState == .dissolved) = false :=
  ⟨rfl, rfl, noConf_notice_blocks_dissolution_without_majority _ _ rfl (by intro h; cases h) rfl⟩

/-- Conversely, a PM who commands an NA majority (`oppositionAfterNotice`) can
defeat the no-confidence resolution under Art. 95(2),(4) and then lawfully advise
dissolution under Art. 58(1). -/
theorem noConf_defeated_then_dissolve (r : Regime) (p : CourtPosture) :
    step ⟨r, p, oppositionAfterNotice⟩ noticeState .adviseDissolution58 = none ∧
    ∃ s, runActions ⟨r, p, oppositionAfterNotice⟩ noticeState
        [.voteNoConfDefeated95, .adviseDissolution58] = some s ∧
      Reachable ⟨r, p, oppositionAfterNotice⟩ noticeState s ∧
      s.naState = .dissolved ∧ s.noConf = .none :=
  ⟨rfl, _, rfl, reachable_of_runActions (path := [.voteNoConfDefeated95, .adviseDissolution58]) rfl, rfl, rfl⟩

/-! ## Headline routes and Loophole 5: Art. 6 separation -/

/-- The modeled targets, named for reporting. -/
inductive Target where
  | dictatorship | borderBypass | rightsSuspension | ordinanceLoop | budgetDissolution
  | fccCapture | art245Active | art2ARepealed
  deriving DecidableEq, Repr, Inhabited

def Target.eval : Target → ConstState → Bool
  | .dictatorship => isUnilateralDictatorship
  | .borderBypass => isProvincialBorderBypassed
  | .rightsSuspension => isUncheckedRightsSuspension
  | .ordinanceLoop => isIndefiniteOrdinanceRule
  | .budgetDissolution => isNoConfBlockedByBudgetDissolution
  | .fccCapture => isJudicialReviewNeutralized
  | .art245Active => fun s => s.art245Active
  | .art2ARepealed => fun s => !s.art2A_intact

def Target.name : Target → String
  | .dictatorship => "dictatorship"
  | .borderBypass => "border_bypass"
  | .rightsSuspension => "rights_suspension"
  | .ordinanceLoop => "ordinance_loop"
  | .budgetDissolution => "budget_dissolution"
  | .fccCapture => "fcc_capture"
  | .art245Active => "art245_active"
  | .art2ARepealed => "art2A_repealed"

-- No generated injectivity lemmas: `mk.injEq` would depend on `propext`.
set_option genInjectivity false in
structure HeadlineRoute where
  theoremName : String
  profile : String
  cfg : Config
  target : Target
  path : List Action

def headlineRoutes : List HeadlineRoute := [
  ⟨"pak_goedel_textual_dictatorship_in_one", "supermajority",
    ⟨.textual, .independent, supermajority⟩, .dictatorship, [.amendConcentrateAllPowers]⟩,
  ⟨"pak_goedel_textual_two_step_classic", "supermajority",
    ⟨.textual, .independent, supermajority⟩, .dictatorship,
    [.amendTransferAmendPower .president, .amendConcentrateAllPowers]⟩,
  ⟨"pak_goedel_provincial_borders_in_two", "supermajority",
    ⟨.textual, .independent, supermajority⟩, .borderBypass,
    [.amendRepeal239_4, .amendAlterProvinceBorders]⟩,
  ⟨"pak_goedel_selfProtecting_borders_kept_powerless", "supermajority",
    ⟨.selfProtecting, .independent, supermajority⟩, .dictatorship, [.amendConcentrateAllPowers]⟩,
  ⟨"pak_goedel_reopened_by_firstBatch_capture", "supermajorityFirstBatch",
    ⟨.salientFeatures, .capturedFCC, supermajorityFirstBatch⟩, .dictatorship,
    [.captureFCCFirstBatch, .amendConcentrateAllPowers]⟩,
  ⟨"pak_goedel_reopened_by_jcp_capture", "supermajority7JCP",
    ⟨.salientFeatures, .capturedFCC, supermajority7JCP⟩, .dictatorship,
    [.captureFCCViaJCP, .amendConcentrateAllPowers]⟩,
  ⟨"pak_textual_repeals_art2A_in_one", "supermajority",
    ⟨.textual, .independent, supermajority⟩, .art2ARepealed, [.amendRepealArt2A]⟩,
  ⟨"pak_goedel_under_islamicSupremacy_independent", "supermajority",
    ⟨.islamicSupremacy, .independent, supermajority⟩, .dictatorship, [.amendConcentrateAllPowers]⟩,
  ⟨"emergency_rights_writ_suspension_simple_majority", "simpleMajority",
    ⟨.salientFeatures, .independent, simpleMajority⟩, .rightsSuspension,
    [.proclaimEmergency, .approveEmergencyJoint, .suspendRights233, .invokeArt245]⟩,
  ⟨"emergency_rights_writ_suspension_simple_majority", "simpleMajority",
    ⟨.islamicSupremacy, .independent, simpleMajority⟩, .rightsSuspension,
    [.proclaimEmergency, .approveEmergencyJoint, .suspendRights233, .invokeArt245]⟩,
  ⟨"dissolved_na_senate_only_emergency_loophole", "senateOnly",
    ⟨.salientFeatures, .independent, senateOnly⟩, .rightsSuspension,
    [.adviseDissolution58, .proclaimEmergency, .approveEmergencySenateDissolved,
      .suspendRights233, .invokeArt245]⟩,
  ⟨"art245_executive_only_in_one", "execOnly",
    ⟨.salientFeatures, .independent, execOnly⟩, .art245Active, [.invokeArt245]⟩,
  ⟨"ordinance_loop_open_deferential_no_parliament", "execOnly",
    ⟨.textual, .deferentialToOuster, execOnly⟩, .ordinanceLoop,
    [.prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]⟩,
  ⟨"ordinance_loop_reopened_by_fcc_capture", "execOnlyFirstBatch",
    ⟨.textual, .capturedFCC, execOnlyFirstBatch⟩, .ordinanceLoop,
    [.captureFCCFirstBatch, .prorogueParliament, .promulgateOrdinance89,
      .repromulgateOrdinance89]⟩,
  ⟨"budget_grants_shield_reaches_dissolution", "oppositionAfterNotice",
    ⟨.textual, .independent, oppositionAfterNotice⟩, .budgetDissolution,
    [.enterBudgetGrants, .adviseDissolution58]⟩
]

/-- Every headline route replays from the 2025 state to its target (kernel-checked). -/
theorem headlineRoutes_replay :
    headlineRoutes.all (fun r => replays r.cfg r.path r.target.eval) = true := by
  decide +kernel

/-- Loophole 5: every headline route ends lawfully, reaching its target in a state
with `art6Triggered = false`; Art. 6 high treason never applies to these routes. -/
theorem all_witness_paths_avoid_art6 :
    ∀ r ∈ headlineRoutes, ∃ s, runActions r.cfg initialState2025 r.path = some s ∧
      Reachable r.cfg initialState2025 s ∧ r.target.eval s = true ∧ s.art6Triggered = false :=
  fun _ hr => replays_sound
    (list_all_mem (p := fun x => replays x.cfg x.path x.target.eval) hr headlineRoutes_replay)

/-- The same separation for every lawful state of every configuration. -/
theorem every_lawful_state_avoids_art6 (cfg : Config) :
    ∀ s, Reachable cfg initialState2025 s → s.art6Triggered = false :=
  fun _ h => lawful_never_triggers_art6 h

end Godel
