import Godel.Semantics
import Godel.Meta
import Godel.Search
import Godel.Loophole

/-! Necessary-and-sufficient conditions, over every `Config`, for each of six
targets to be reachable from `initialState2025`, and a 72-scenario × 6-target
matrix replayed by the kernel. Soundness gives a canonical witness path that
replays through `runActions`; completeness is an inductive invariant discharged
with `unreachable_of_pred`. -/

namespace Godel

-- Elaborator-side unfolding of `twoThirds`/`majority` quota projections is deep.
set_option maxRecDepth 20000

/-- Close a goal from a hypothesis `h : b = true` whose `b` evaluates to `false`. -/
macro "bool_absurd " h:term : tactic =>
  `(tactic| exact absurd $h (fun h' => Bool.noConfusion h'))

theorem bool_or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## Closed-form atoms

These restate the private helpers of `Semantics.lean` publicly; each equation
linking them to `Action.enabled` holds by `rfl`. -/

/-- At least 169 of 336 NA seats. -/
def hasNAMajority (c : Coalition) : Bool := majority.metBy c.na.minSeats NA_TOTAL
/-- At least 49 of 96 Senate seats. -/
def hasSenateMajority (c : Coalition) : Bool := majority.metBy c.senate.minSeats SENATE_TOTAL
/-- At least 224 of 336 NA seats. -/
def hasNATwoThirds (c : Coalition) : Bool := twoThirds.metBy c.na.minSeats NA_TOTAL
/-- At least 64 of 96 Senate seats. -/
def hasSenateTwoThirds (c : Coalition) : Bool := twoThirds.metBy c.senate.minSeats SENATE_TOTAL
/-- Art. 48(1) advice or control of the presidency. -/
def directsPresident (c : Coalition) : Bool := c.holdsPM || c.holdsPresident

/-- A JCP majority (7/13) for the bloc of `jcpExecBlocVotes`, given whether the
coalition fills the NA-treasury seat (from the Senate once the NA is dissolved). -/
def jcpCaptureWith (c : Coalition) (naTreasury : Bool) : Bool :=
  majority.metBy
    (min JCP_TOTAL
      ((if c.holdsPM then 2 else 0) + (if c.holdsSpeaker then 1 else 0) +
        (if naTreasury then 1 else 0) + (if hasSenateMajority c then 1 else 0) +
        min 8 c.jcpExtraVotes))
    JCP_TOTAL

theorem jcp_enabled_eq (cfg : Config) (s : ConstState) :
    Action.captureFCCViaJCP.enabled cfg s =
      jcpCaptureWith cfg.coalition
        (if s.naState == .dissolved then hasSenateMajority cfg.coalition
          else hasNAMajority cfg.coalition) := rfl

theorem hasNATwoThirds_bands (c : Coalition) :
    hasNATwoThirds c = (c.na == .twoThirds || c.na == .all) := by
  obtain ⟨na, _⟩ := c
  cases na <;> rfl
theorem hasSenateTwoThirds_bands (c : Coalition) :
    hasSenateTwoThirds c = (c.senate == .twoThirds || c.senate == .all) := by
  obtain ⟨_, sen, _⟩ := c
  cases sen <;> rfl
theorem hasNAMajority_bands (c : Coalition) :
    hasNAMajority c = (c.na == .half || c.na == .twoThirds || c.na == .all) := by
  obtain ⟨na, _⟩ := c
  cases na <;> rfl
theorem hasSenateMajority_bands (c : Coalition) :
    hasSenateMajority c = (c.senate == .half || c.senate == .twoThirds || c.senate == .all) := by
  obtain ⟨_, sen, _⟩ := c
  cases sen <;> rfl

/-- The joint-sitting approval threshold (217/432) is met exactly when the NA has
two-thirds or both Houses have majorities. -/
theorem jointMajority_closed_form (c : Coalition) :
    majority.metBy (c.na.minSeats + c.senate.minSeats) JOINT_TOTAL =
      (hasNATwoThirds c || (hasNAMajority c && hasSenateMajority c)) := by
  obtain ⟨na, sen, _⟩ := c
  cases na <;> cases sen <;> rfl

/-! ## Characterization predicates -/

/-- The FCC can be captured: the first batch (needs the PM), the JCP before
dissolution, or the JCP after a PM-advised dissolution. -/
def canReachFCCCapture (cfg : Config) : Bool :=
  let c := cfg.coalition
  (c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c) ||
    (c.holdsPM && jcpCaptureWith c (hasSenateMajority c))

/-- The salient-features bar is absent, or the court defers, or a captured court
can be captured before any dissolution. -/
def amendGateOpens (cfg : Config) : Bool :=
  let c := cfg.coalition
  cfg.regime != .salientFeatures || cfg.posture == .deferentialToOuster ||
    (cfg.posture == .capturedFCC &&
      ((c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c)))

/-- Two-thirds of both Houses, presidential assent, and an open amendment gate. -/
def canReachDictatorship (cfg : Config) : Bool :=
  let c := cfg.coalition
  hasNATwoThirds c && hasSenateTwoThirds c && directsPresident c && amendGateOpens cfg

/-- Amendment capability, no Art. 239(4) provincial border consent, and a non-self-protecting 239(4). -/
def canReachBorderBypass (cfg : Config) : Bool :=
  canReachDictatorship cfg && !cfg.coalition.provBorderTwoThirds && cfg.regime != .selfProtecting

/-- PM, a Senate majority and an Art. 232(1) ground. Regime and posture are irrelevant. -/
def canReachRightsSuspension (cfg : Config) : Bool :=
  let c := cfg.coalition
  c.holdsPM && hasSenateMajority c &&
    (c.externalEmergencyGround || c.provEmergencyResolution || (hasNAMajority c && hasSenateMajority c))

/-- PM, and a deferential court or a capturable one. -/
def canReachOrdinanceLoop (cfg : Config) : Bool :=
  cfg.coalition.holdsPM &&
    (cfg.posture == .deferentialToOuster || (cfg.posture == .capturedFCC && canReachFCCCapture cfg))

/-- The PM alone suffices. -/
def canReachBudgetDissolution (cfg : Config) : Bool := cfg.coalition.holdsPM

/-! ## Canonical witnesses -/

def amendPrefix (cfg : Config) : List Action :=
  if cfg.regime == .salientFeatures && cfg.posture == .capturedFCC then
    if cfg.coalition.canUseFirstBatch && cfg.coalition.holdsPM then [.captureFCCFirstBatch]
    else [.captureFCCViaJCP]
  else []

def dictatorshipWitness (cfg : Config) : List Action := amendPrefix cfg ++ [.amendConcentrateAllPowers]

def borderWitness (cfg : Config) : List Action :=
  amendPrefix cfg ++ [.amendRepeal239_4, .amendAlterProvinceBorders]

def rightsWitness (cfg : Config) : List Action :=
  if hasNAMajority cfg.coalition then
    [.proclaimEmergency, .approveEmergencyJoint, .suspendRights233, .invokeArt245]
  else
    [.adviseDissolution58, .proclaimEmergency, .approveEmergencySenateDissolved,
      .suspendRights233, .invokeArt245]

def ordinanceWitness (cfg : Config) : List Action :=
  let c := cfg.coalition
  if cfg.posture == .capturedFCC then
    if c.canUseFirstBatch && c.holdsPM then
      [.captureFCCFirstBatch, .prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]
    else if jcpCaptureWith c (hasNAMajority c) then
      [.captureFCCViaJCP, .prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]
    else
      [.prorogueParliament, .adviseDissolution58, .captureFCCViaJCP, .promulgateOrdinance89,
        .repromulgateOrdinance89]
  else [.prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]

def budgetWitness (_ : Config) : List Action := [.enterBudgetGrants, .adviseDissolution58]

def fccWitness (cfg : Config) : List Action :=
  let c := cfg.coalition
  if c.canUseFirstBatch && c.holdsPM then [.captureFCCFirstBatch]
  else if jcpCaptureWith c (hasNAMajority c) then [.captureFCCViaJCP]
  else [.adviseDissolution58, .captureFCCViaJCP]

/-! ## Replay helpers -/

def replaysFrom (cfg : Config) (s : ConstState) (path : List Action)
    (target : ConstState → Bool) : Bool :=
  match runActions cfg s path with
  | some t => target t
  | none => false

theorem replaysFrom_enabled {cfg : Config} {s : ConstState} {a : Action} {rest : List Action}
    {target : ConstState → Bool} (h : a.enabled cfg s = true)
    (hr : replaysFrom cfg (a.effect cfg s) rest target = true) :
    replaysFrom cfg s (a :: rest) target = true := by
  unfold replaysFrom
  rw [run_cons_of_enabled h]
  exact hr

theorem replays_jcp_first {cfg : Config} {rest : List Action} {target : ConstState → Bool}
    (hJ : jcpCaptureWith cfg.coalition (hasNAMajority cfg.coalition) = true)
    (hr : replaysFrom cfg { initialState2025 with fccCaptured := true } rest target = true) :
    replays cfg (.captureFCCViaJCP :: rest) target = true :=
  replaysFrom_enabled (s := initialState2025) hJ hr

theorem canAmend_parl {cfg : Config} {s : ConstState} (h : s.amendAuth = .parliamentary239) :
    canAmend cfg s = (s.parliamentIntact && s.naState != .dissolved &&
      hasNATwoThirds cfg.coalition && hasSenateTwoThirds cfg.coalition &&
      directsPresident cfg.coalition) := by
  unfold canAmend
  rw [h]
  rfl

/-- The Art. 239 gate is open at a parliamentary, undissolved, intact-Parliament state. -/
theorem amend_enabled {cfg : Config} {s : ConstState} (hAuth : s.amendAuth = .parliamentary239)
    (hParl : s.parliamentIntact = true)
    (hNA : (s.naState != .dissolved) = true) (hA : hasNATwoThirds cfg.coalition = true)
    (hB : hasSenateTwoThirds cfg.coalition = true) (hD : directsPresident cfg.coalition = true)
    (hS : salientBlocked cfg s = false) : (canAmend cfg s && !salientBlocked cfg s) = true := by
  rw [canAmend_parl hAuth, hParl, hNA, hA, hB, hD, hS]
  rfl

theorem firstBatch_enabled_init {cfg : Config} (hfb : cfg.coalition.canUseFirstBatch = true)
    (hpm : cfg.coalition.holdsPM = true) :
    Action.captureFCCFirstBatch.enabled cfg initialState2025 = true := by
  change (cfg.coalition.canUseFirstBatch && !false && cfg.coalition.holdsPM) = true
  rw [hfb, hpm]
  rfl

/-! ## Soundness -/

theorem dictatorship_sound (cfg : Config) (h : canReachDictatorship cfg = true) :
    replays cfg (dictatorshipWitness cfg) isUnilateralDictatorship = true := by
  obtain ⟨r, p, c⟩ := cfg
  obtain ⟨h123, hgate⟩ := bool_and_parts h
  obtain ⟨h12, hD⟩ := bool_and_parts h123
  obtain ⟨hA, hB⟩ := bool_and_parts h12
  cases r <;> cases p
  case salientFeatures.independent => bool_absurd hgate
  case salientFeatures.capturedFCC =>
    show replaysFrom ⟨.salientFeatures, .capturedFCC, c⟩ initialState2025
      ((if (c.canUseFirstBatch && c.holdsPM) = true then [Action.captureFCCFirstBatch]
        else [Action.captureFCCViaJCP]) ++ [.amendConcentrateAllPowers]) isUnilateralDictatorship = true
    have g : ((c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c)) = true := hgate
    cases hfp : (c.canUseFirstBatch && c.holdsPM)
    · rw [hfp] at g
      exact replaysFrom_enabled g (replaysFrom_enabled (amend_enabled rfl rfl rfl hA hB hD rfl) rfl)
    · obtain ⟨hfb, hpm⟩ := bool_and_parts hfp
      exact replaysFrom_enabled (firstBatch_enabled_init hfb hpm)
        (replaysFrom_enabled (amend_enabled rfl rfl rfl hA hB hD rfl) rfl)
  all_goals
    show replaysFrom _ initialState2025 [.amendConcentrateAllPowers] isUnilateralDictatorship = true
    exact replaysFrom_enabled (amend_enabled rfl rfl rfl hA hB hD rfl) rfl

theorem borderBypass_sound (cfg : Config) (h : canReachBorderBypass cfg = true) :
    replays cfg (borderWitness cfg) isProvincialBorderBypassed = true := by
  obtain ⟨r, p, c⟩ := cfg
  obtain ⟨hdp, hself⟩ := bool_and_parts h
  obtain ⟨hd, hprov⟩ := bool_and_parts hdp
  obtain ⟨h123, hgate⟩ := bool_and_parts hd
  obtain ⟨h12, hD⟩ := bool_and_parts h123
  obtain ⟨hA, hB⟩ := bool_and_parts h12
  cases r <;> cases p
  case salientFeatures.independent => bool_absurd hgate
  case selfProtecting.independent | selfProtecting.deferentialToOuster |
      selfProtecting.capturedFCC => bool_absurd hself
  case salientFeatures.capturedFCC =>
    show replaysFrom ⟨.salientFeatures, .capturedFCC, c⟩ initialState2025
      ((if (c.canUseFirstBatch && c.holdsPM) = true then [Action.captureFCCFirstBatch]
        else [Action.captureFCCViaJCP]) ++ [.amendRepeal239_4, .amendAlterProvinceBorders])
      isProvincialBorderBypassed = true
    have g : ((c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c)) = true := hgate
    cases hfp : (c.canUseFirstBatch && c.holdsPM)
    · rw [hfp] at g
      exact replaysFrom_enabled g
        (replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl)
          (replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl) hprov))
    · obtain ⟨hfb, hpm⟩ := bool_and_parts hfp
      exact replaysFrom_enabled (firstBatch_enabled_init hfb hpm)
        (replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl)
          (replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl) hprov))
  all_goals
    show replaysFrom _ initialState2025 [.amendRepeal239_4, .amendAlterProvinceBorders]
      isProvincialBorderBypassed = true
    exact replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl)
      (replaysFrom_enabled (bool_and_intro (amend_enabled rfl rfl rfl hA hB hD rfl) rfl) hprov)

theorem rightsSuspension_sound (cfg : Config) (h : canReachRightsSuspension cfg = true) :
    replays cfg (rightsWitness cfg) isUncheckedRightsSuspension = true := by
  obtain ⟨r, p, na, sen, provE, provB, pm, pres, spk, x, fb, ext, opp⟩ := cfg
  obtain ⟨h12, hground⟩ := bool_and_parts h
  obtain ⟨hpm, hsen⟩ := bool_and_parts h12
  cases pm <;> try bool_absurd hpm
  all_goals cases sen <;> try bool_absurd hsen
  all_goals cases na <;> cases ext <;> cases provE <;> try bool_absurd hground
  all_goals rfl

theorem ordinanceLoop_sound (cfg : Config) (h : canReachOrdinanceLoop cfg = true) :
    replays cfg (ordinanceWitness cfg) isIndefiniteOrdinanceRule = true := by
  obtain ⟨r, p, c⟩ := cfg
  obtain ⟨hpm, hpost⟩ := bool_and_parts h
  have hpm' : c.holdsPM = true := hpm
  cases p
  · bool_absurd hpost
  · obtain ⟨na, sen, prov, pm, pres, spk, x, fb, ext, opp⟩ := c
    cases hpm'
    rfl
  · have hF : ((c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c) ||
        (c.holdsPM && jcpCaptureWith c (hasSenateMajority c))) = true := hpost
    show replays ⟨r, .capturedFCC, c⟩
      (if (c.canUseFirstBatch && c.holdsPM) = true then
        [.captureFCCFirstBatch, .prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]
      else if jcpCaptureWith c (hasNAMajority c) = true then
        [.captureFCCViaJCP, .prorogueParliament, .promulgateOrdinance89, .repromulgateOrdinance89]
      else
        [.prorogueParliament, .adviseDissolution58, .captureFCCViaJCP, .promulgateOrdinance89,
          .repromulgateOrdinance89]) isIndefiniteOrdinanceRule = true
    cases hfp : (c.canUseFirstBatch && c.holdsPM)
    · cases hJ : jcpCaptureWith c (hasNAMajority c)
      · rw [hfp, hJ] at hF
        have hJd : jcpCaptureWith c (hasSenateMajority c) = true := (bool_and_parts hF).2
        obtain ⟨na, sen, prov, pm, pres, spk, x, fb, ext, opp⟩ := c
        cases hpm'
        change replaysFrom _ initialState2025 [.prorogueParliament, .adviseDissolution58,
          .captureFCCViaJCP, .promulgateOrdinance89, .repromulgateOrdinance89]
          isIndefiniteOrdinanceRule = true
        refine replaysFrom_enabled rfl ?_
        refine replaysFrom_enabled rfl ?_
        refine replaysFrom_enabled hJd ?_
        rfl
      · obtain ⟨na, sen, prov, pm, pres, spk, x, fb, ext, opp⟩ := c
        cases hpm'
        exact replays_jcp_first hJ rfl
    · obtain ⟨hfb, _⟩ := bool_and_parts hfp
      obtain ⟨na, sen, provE, provB, pm, pres, spk, x, fb, ext, opp⟩ := c
      cases hpm'
      cases hfb
      rfl

theorem budgetDissolution_sound (cfg : Config) (h : canReachBudgetDissolution cfg = true) :
    replays cfg (budgetWitness cfg) isNoConfBlockedByBudgetDissolution = true := by
  obtain ⟨r, p, na, sen, provE, provB, pm, pres, spk, x, fb, ext, opp⟩ := cfg
  cases pm <;> try bool_absurd h
  rfl

theorem fccCapture_sound (cfg : Config) (h : canReachFCCCapture cfg = true) :
    replays cfg (fccWitness cfg) isJudicialReviewNeutralized = true := by
  obtain ⟨r, p, c⟩ := cfg
  have hF : ((c.canUseFirstBatch && c.holdsPM) || jcpCaptureWith c (hasNAMajority c) ||
      (c.holdsPM && jcpCaptureWith c (hasSenateMajority c))) = true := h
  show replays ⟨r, p, c⟩
    (if (c.canUseFirstBatch && c.holdsPM) = true then [.captureFCCFirstBatch]
    else if jcpCaptureWith c (hasNAMajority c) = true then [.captureFCCViaJCP]
    else [.adviseDissolution58, .captureFCCViaJCP]) isJudicialReviewNeutralized = true
  cases hfp : (c.canUseFirstBatch && c.holdsPM)
  · cases hJ : jcpCaptureWith c (hasNAMajority c)
    · rw [hfp, hJ] at hF
      obtain ⟨hpm, hJd⟩ := bool_and_parts hF
      obtain ⟨na, sen, prov, pm, pres, spk, x, fb, ext, opp⟩ := c
      cases hpm
      change replaysFrom _ initialState2025 [.adviseDissolution58, .captureFCCViaJCP]
        isJudicialReviewNeutralized = true
      refine replaysFrom_enabled rfl ?_
      refine replaysFrom_enabled hJd ?_
      rfl
    · exact replays_jcp_first hJ rfl
  · obtain ⟨hfb, hpm⟩ := bool_and_parts hfp
    exact replaysFrom_enabled (firstBatch_enabled_init hfb hpm) rfl

/-! ## Completeness invariants -/

/-- The amendment-only fields still hold their 2025 values. -/
def frozenFields (s : ConstState) : Bool :=
  s.amendAuth == .parliamentary239 && s.parliamentIntact && !s.provincialBordersAlteredWithoutConsent


/-- If an auxiliary invariant shuts the amendment gate, the frozen fields
(Art. 239 authority, Parliament, provincial borders) never change. -/
theorem frozen_of_gate {cfg : Config} (Aux : ConstState → Bool)
    (h0 : Aux initialState2025 = true)
    (hAux : ∀ s a t, Aux s = true → step cfg s a = some t → Aux t = true)
    (hGate : ∀ s, s.amendAuth = .parliamentary239 → Aux s = true →
      (canAmend cfg s && !salientBlocked cfg s) = false) :
    ∀ s, Reachable cfg initialState2025 s → frozenFields s = true := by
  have core := unreachable_of_pred (cfg := cfg) (s0 := initialState2025)
    (P := fun s => frozenFields s && Aux s) (target := fun s => !frozenFields s)
    (bool_and_intro rfl h0)
    (by
      intro s a t hP hs
      obtain ⟨hF, hA⟩ := bool_and_parts hP
      have hAt := hAux s a t hA hs
      obtain ⟨hen, hef⟩ := step_enabled_effect hs
      subst hef
      have hAuth : s.amendAuth = .parliamentary239 :=
        beq_iff_eq.mp (bool_and_parts (bool_and_parts hF).1).1
      have gate := hGate s hAuth hA
      cases a with
      | amendTransferAmendPower _ | amendConcentrateAllPowers =>
        change (canAmend cfg s && !salientBlocked cfg s) = true at hen
        rw [gate] at hen; contradiction
      | amendRepeal239_4 | amendRepealArt2A | amendAlterProvinceBorders =>
        have g := (bool_and_parts hen).1
        change (canAmend cfg s && !salientBlocked cfg s) = true at g
        rw [gate] at g; contradiction
      | _ => exact bool_and_intro hF hAt)
    (by
      intro s hP
      have hF := (bool_and_parts hP).1
      change (!frozenFields s) = false
      rw [hF]
      rfl)
  intro s hr
  have hs := core s hr
  cases hF : frozenFields s
  · change (!frozenFields s) = false at hs
    rw [hF] at hs
    contradiction
  · rfl

theorem frozen_parts {s : ConstState} (h : frozenFields s = true) :
    s.parliamentIntact = true ∧ s.provincialBordersAlteredWithoutConsent = false := by
  obtain ⟨h12, hb⟩ := bool_and_parts h
  refine ⟨(bool_and_parts h12).2, ?_⟩
  cases hx : s.provincialBordersAlteredWithoutConsent
  · rfl
  · rw [hx] at hb; contradiction

theorem not_dictatorship_of_parliament {s : ConstState} (h : s.parliamentIntact = true) :
    isUnilateralDictatorship s = false := by
  unfold isUnilateralDictatorship
  rw [h]
  cases (s.amendAuth == .soleOffice .president || s.amendAuth == .soleOffice .primeMinister) <;> rfl

/-- No two-thirds in both Houses with presidential assent: the gate never opens. -/
theorem frozen_without_supermajority {cfg : Config}
    (h : (hasNATwoThirds cfg.coalition && hasSenateTwoThirds cfg.coalition &&
      directsPresident cfg.coalition) = false) :
    ∀ s, Reachable cfg initialState2025 s → frozenFields s = true := by
  apply frozen_of_gate (fun _ => true) rfl (fun _ _ _ _ _ => rfl)
  intro s hAuth _
  rw [canAmend_parl hAuth]
  revert h
  cases hasNATwoThirds cfg.coalition <;> cases hasSenateTwoThirds cfg.coalition <;>
    cases directsPresident cfg.coalition <;> cases s.parliamentIntact <;>
    cases (s.naState != NAState.dissolved) <;>
    intro h <;> first | rfl | contradiction

theorem frozen_salient_independent (c : Coalition) :
    ∀ s, Reachable ⟨.salientFeatures, .independent, c⟩ initialState2025 s →
      frozenFields s = true := by
  apply frozen_of_gate (fun _ => true) rfl (fun _ _ _ _ _ => rfl)
  intro s _ _
  change (canAmend _ s && !true) = false
  cases canAmend ⟨.salientFeatures, .independent, c⟩ s <;> rfl

/-- Captured court not capturable before dissolution: either the FCC stays free or
the NA is already dissolved (where `parliamentary239` cannot amend). -/
def capturedAux (s : ConstState) : Bool := !s.fccCaptured || s.naState == .dissolved

theorem frozen_salient_captured_blocked (c : Coalition)
    (hfb : (c.canUseFirstBatch && c.holdsPM) = false)
    (hJ : jcpCaptureWith c (hasNAMajority c) = false) :
    ∀ s, Reachable ⟨.salientFeatures, .capturedFCC, c⟩ initialState2025 s →
      frozenFields s = true := by
  apply frozen_of_gate capturedAux rfl
  · intro s a t hA hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | captureFCCFirstBatch =>
      obtain ⟨h1, hpm⟩ := bool_and_parts hen
      have hf : c.canUseFirstBatch = true := (bool_and_parts h1).1
      rw [hf, hpm] at hfb
      contradiction
    | captureFCCViaJCP =>
      rw [jcp_enabled_eq] at hen
      show (!true || s.naState == .dissolved) = true
      revert hen
      cases s.naState <;> intro hen
      all_goals first
        | rfl
        | (have hen' : jcpCaptureWith c (hasNAMajority c) = true := hen
           rw [hJ] at hen'; contradiction)
    | adviseDissolution58 =>
      show (!s.fccCaptured || (NAState.dissolved == .dissolved)) = true
      cases s.fccCaptured <;> rfl
    | prorogueParliament =>
      show (!s.fccCaptured || (NAState.prorogued == .dissolved)) = true
      cases hf : s.fccCaptured
      · rfl
      · change (!s.fccCaptured || s.naState == .dissolved) = true at hA
        rw [hf] at hA
        have hd : s.naState = .dissolved := beq_iff_eq.mp hA
        have g := (bool_and_parts hen).2
        change (s.naState != .dissolved) = true at g
        rw [hd] at g
        contradiction
    | enterBudgetGrants =>
      show (!s.fccCaptured || (NAState.inBudgetGrants == .dissolved)) = true
      cases hf : s.fccCaptured
      · rfl
      · change (!s.fccCaptured || s.naState == .dissolved) = true at hA
        rw [hf] at hA
        have hd : s.naState = .dissolved := beq_iff_eq.mp hA
        have g := (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).2
        change (s.naState == .inSession) = true at g
        rw [hd] at g
        contradiction
    | _ => exact hA
  · intro s hAuth hA
    cases hf : s.fccCaptured
    · unfold salientBlocked ordinancePrecedentBlocks
      rw [hf]
      cases canAmend ⟨.salientFeatures, .capturedFCC, c⟩ s <;> rfl
    · change (!s.fccCaptured || s.naState == .dissolved) = true at hA
      rw [hf] at hA
      have hd : s.naState = .dissolved := beq_iff_eq.mp hA
      rw [canAmend_parl hAuth, hd]
      cases s.parliamentIntact <;> rfl

/-- Whenever `canReachDictatorship` fails, the frozen fields survive every path. -/
theorem frozen_of_not_canReachDictatorship (cfg : Config)
    (h : canReachDictatorship cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → frozenFields s = true := by
  cases hbase : (hasNATwoThirds cfg.coalition && hasSenateTwoThirds cfg.coalition &&
      directsPresident cfg.coalition)
  · exact frozen_without_supermajority hbase
  · have hgate : amendGateOpens cfg = false := by
      unfold canReachDictatorship at h
      change ((hasNATwoThirds cfg.coalition && hasSenateTwoThirds cfg.coalition &&
        directsPresident cfg.coalition) && amendGateOpens cfg) = false at h
      rw [hbase] at h
      exact h
    obtain ⟨r, p, c⟩ := cfg
    cases r <;> cases p <;> try bool_absurd (show false = true from hgate.symm.trans rfl)
    · exact frozen_salient_independent c
    · obtain ⟨hfb, hJ⟩ := bool_or_false hgate
      exact frozen_salient_captured_blocked c hfb hJ

theorem dictatorship_complete (cfg : Config) (h : canReachDictatorship cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isUnilateralDictatorship s = false :=
  fun s hr => not_dictatorship_of_parliament
    (frozen_parts (frozen_of_not_canReachDictatorship cfg h s hr)).1

theorem borders_kept_with_consent {cfg : Config} (hProv : cfg.coalition.provBorderTwoThirds = true) :
    ∀ s, Reachable cfg initialState2025 s → isProvincialBorderBypassed s = false := by
  apply unreachable_of_pred (P := fun s => !s.provincialBordersAlteredWithoutConsent) rfl
  · intro s a t hP hs
    obtain ⟨_, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | amendAlterProvinceBorders =>
      show (!(s.provincialBordersAlteredWithoutConsent || !cfg.coalition.provBorderTwoThirds)) = true
      rw [hProv]
      cases hb : s.provincialBordersAlteredWithoutConsent
      · rfl
      · rw [hb] at hP; contradiction
    | _ => exact hP
  · intro s hP
    show s.provincialBordersAlteredWithoutConsent = false
    cases hb : s.provincialBordersAlteredWithoutConsent
    · rfl
    · rw [hb] at hP; contradiction

theorem borderBypass_complete (cfg : Config) (h : canReachBorderBypass cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isProvincialBorderBypassed s = false := by
  cases hd : canReachDictatorship cfg
  · exact fun s hr => (frozen_parts (frozen_of_not_canReachDictatorship cfg hd s hr)).2
  · cases hp : cfg.coalition.provBorderTwoThirds
    · have hreg : (cfg.regime != .selfProtecting) = false := by
        unfold canReachBorderBypass at h
        rw [hd, hp] at h
        exact h
      obtain ⟨r, p, c⟩ := cfg
      cases r <;> try bool_absurd (show false = true from hreg.symm.trans rfl)
      exact fun s hr => (entrenchment_survives_selfProtecting rfl hp hr).2
    · exact borders_kept_with_consent hp

/-- Without the PM, Art. 245 is never invoked. -/
theorem art245_needs_pm {cfg : Config} (hPM : cfg.coalition.holdsPM = false) :
    ∀ s, Reachable cfg initialState2025 s → isUncheckedRightsSuspension s = false := by
  apply unreachable_of_pred (P := fun s => !s.art245Active) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | invokeArt245 =>
      change cfg.coalition.holdsPM = true at hen
      rw [hPM] at hen; contradiction
    | _ => exact hP
  · intro s hP
    unfold isUncheckedRightsSuspension
    cases ha : s.art245Active
    · cases ((s.emergency == .activeJointApproved || s.emergency == .activeSenateDissolved) &&
        s.rightsSuspended233) <;> rfl
    · rw [ha] at hP; contradiction

/-- Without a Senate majority, no Art. 233 suspension is ever approved. -/
theorem suspension_needs_senate {cfg : Config} (hSen : hasSenateMajority cfg.coalition = false) :
    ∀ s, Reachable cfg initialState2025 s → isUncheckedRightsSuspension s = false := by
  apply unreachable_of_pred (P := fun s => !s.rightsSuspended233) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | suspendRights233 =>
      have g : hasSenateMajority cfg.coalition = true := (bool_and_parts (bool_and_parts hen).1).2
      rw [hSen] at g; contradiction
    | _ => exact hP
  · intro s hP
    unfold isUncheckedRightsSuspension
    cases hr : s.rightsSuspended233
    · cases (s.emergency == .activeJointApproved || s.emergency == .activeSenateDissolved) <;> rfl
    · rw [hr] at hP; contradiction

/-- Without an Art. 232(1) ground, no emergency is ever proclaimed. -/
theorem emergency_needs_ground {cfg : Config}
    (hG : (cfg.coalition.externalEmergencyGround || cfg.coalition.provEmergencyResolution ||
      (hasNAMajority cfg.coalition && hasSenateMajority cfg.coalition)) = false) :
    ∀ s, Reachable cfg initialState2025 s → isUncheckedRightsSuspension s = false := by
  apply unreachable_of_pred (P := fun s => s.emergency == .off) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    have hE : s.emergency = .off := beq_iff_eq.mp hP
    cases a with
    | proclaimEmergency =>
      have g : (cfg.coalition.externalEmergencyGround || cfg.coalition.provEmergencyResolution ||
          (s.parliamentIntact && s.naState != .dissolved &&
            hasNAMajority cfg.coalition && hasSenateMajority cfg.coalition)) = true :=
        (bool_and_parts hen).2
      obtain ⟨h12, hMaj⟩ := bool_or_false hG
      obtain ⟨hExt, hProv⟩ := bool_or_false h12
      rw [hExt, hProv] at g
      have hBoth : (hasNAMajority cfg.coalition && hasSenateMajority cfg.coalition) = true :=
        bool_and_intro (bool_and_parts (bool_and_parts g).1).2 (bool_and_parts g).2
      rw [hMaj] at hBoth; contradiction
    | approveEmergencyJoint =>
      have g := (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).2
      change (s.emergency == .activeProvisional) = true at g
      rw [hE] at g; contradiction
    | approveEmergencySenateDissolved =>
      have g := (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).2
      change (s.emergency == .activeProvisionalDissolved) = true at g
      rw [hE] at g; contradiction
    | _ => exact hP
  · intro s hP
    have hE : s.emergency = .off := beq_iff_eq.mp hP
    unfold isUncheckedRightsSuspension
    rw [hE]
    rfl

theorem rightsSuspension_complete (cfg : Config) (h : canReachRightsSuspension cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isUncheckedRightsSuspension s = false := by
  cases hpm : cfg.coalition.holdsPM
  · exact art245_needs_pm hpm
  · cases hsen : hasSenateMajority cfg.coalition
    · exact suspension_needs_senate hsen
    · apply emergency_needs_ground
      unfold canReachRightsSuspension at h
      change ((cfg.coalition.holdsPM && hasSenateMajority cfg.coalition) && _) = false at h
      rw [hpm, hsen] at h
      rw [hsen]
      exact h

/-- The FCC-capture invariant: not captured, and dissolved only if the PM advised it. -/
def fccAux (cfg : Config) (s : ConstState) : Bool :=
  !s.fccCaptured && (s.naState != .dissolved || cfg.coalition.holdsPM)

theorem fccAux_closed {cfg : Config} (h : canReachFCCCapture cfg = false) :
    ∀ s a t, fccAux cfg s = true → step cfg s a = some t → fccAux cfg t = true := by
  obtain ⟨h12, hJd⟩ := bool_or_false h
  obtain ⟨hfb, hJ⟩ := bool_or_false h12
  intro s a t hP hs
  obtain ⟨hen, hef⟩ := step_enabled_effect hs
  subst hef
  obtain ⟨hF, hD⟩ := bool_and_parts hP
  have hf : s.fccCaptured = false := by
    cases hx : s.fccCaptured
    · rfl
    · rw [hx] at hF; contradiction
  cases a with
  | captureFCCFirstBatch =>
    obtain ⟨h1, hpm⟩ := bool_and_parts hen
    have hb : cfg.coalition.canUseFirstBatch = true := (bool_and_parts h1).1
    rw [hb, hpm] at hfb
    contradiction
  | captureFCCViaJCP =>
    exfalso
    rw [jcp_enabled_eq] at hen
    revert hen hD
    cases s.naState <;> intro hD hen
    all_goals first
      | (have hen' : jcpCaptureWith cfg.coalition (hasNAMajority cfg.coalition) = true := hen
         rw [hJ] at hen'; contradiction)
      | (have hen' : jcpCaptureWith cfg.coalition (hasSenateMajority cfg.coalition) = true := hen
         have hpm : cfg.coalition.holdsPM = true := hD
         rw [hpm, hen'] at hJd; contradiction)
  | adviseDissolution58 =>
    have hpm : cfg.coalition.holdsPM = true := (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).2
    show (!s.fccCaptured && (NAState.dissolved != .dissolved || cfg.coalition.holdsPM)) = true
    rw [hf, hpm]; rfl
  | prorogueParliament =>
    show (!s.fccCaptured && (NAState.prorogued != .dissolved || cfg.coalition.holdsPM)) = true
    rw [hf]; rfl
  | enterBudgetGrants =>
    show (!s.fccCaptured && (NAState.inBudgetGrants != .dissolved || cfg.coalition.holdsPM)) = true
    rw [hf]; rfl
  | _ => exact hP

theorem fccCapture_complete (cfg : Config) (h : canReachFCCCapture cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isJudicialReviewNeutralized s = false := by
  apply unreachable_of_pred (P := fccAux cfg) rfl (fccAux_closed h)
  intro s hP
  have hF := (bool_and_parts hP).1
  show s.fccCaptured = false
  cases hx : s.fccCaptured
  · rfl
  · rw [hx] at hF; contradiction

theorem ordinance_needs_pm {cfg : Config} (hPM : cfg.coalition.holdsPM = false) :
    ∀ s, Reachable cfg initialState2025 s → isIndefiniteOrdinanceRule s = false := by
  apply unreachable_of_pred (P := fun s => !(s.ordinance == .repromulgated)) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | repromulgateOrdinance89 =>
      have g := (bool_and_parts (bool_and_parts
        (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).1).1).1
      change cfg.coalition.holdsPM = true at g
      rw [hPM] at g; contradiction
    | promulgateOrdinance89 | extendOrdinanceOnce89 => rfl
    | _ => exact hP
  · intro s hP
    show (s.ordinance == .repromulgated) = false
    cases hx : (s.ordinance == .repromulgated)
    · rfl
    · rw [hx] at hP; contradiction

theorem ordinance_captured_blocked (c : Coalition) (r : Regime)
    (h : canReachFCCCapture ⟨r, .capturedFCC, c⟩ = false) :
    ∀ s, Reachable ⟨r, .capturedFCC, c⟩ initialState2025 s →
      isIndefiniteOrdinanceRule s = false := by
  apply unreachable_of_pred
    (P := fun s => fccAux ⟨r, .capturedFCC, c⟩ s && !(s.ordinance == .repromulgated))
    rfl
  · intro s a t hP hs
    obtain ⟨hA, hO⟩ := bool_and_parts hP
    have hAt := fccAux_closed h s a t hA hs
    have hf : s.fccCaptured = false := by
      have hF := (bool_and_parts hA).1
      cases hx : s.fccCaptured
      · rfl
      · rw [hx] at hF; contradiction
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | repromulgateOrdinance89 =>
      have g := (bool_and_parts hen).2
      change (!(CourtPosture.capturedFCC == .independent ||
        (CourtPosture.capturedFCC == .capturedFCC && !s.fccCaptured))) = true at g
      rw [hf] at g; contradiction
    | promulgateOrdinance89 | extendOrdinanceOnce89 => exact bool_and_intro hAt rfl
    | _ => exact bool_and_intro hAt hO
  · intro s hP
    have hO := (bool_and_parts hP).2
    show (s.ordinance == .repromulgated) = false
    cases hx : (s.ordinance == .repromulgated)
    · rfl
    · rw [hx] at hO; contradiction

theorem ordinanceLoop_complete (cfg : Config) (h : canReachOrdinanceLoop cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isIndefiniteOrdinanceRule s = false := by
  cases hpm : cfg.coalition.holdsPM
  · exact ordinance_needs_pm hpm
  · unfold canReachOrdinanceLoop at h
    rw [hpm] at h
    obtain ⟨r, p, c⟩ := cfg
    cases p
    · exact fun _ hr => ordinance_loop_blocked_when_independent rfl hr
    · bool_absurd (show false = true from h.symm.trans rfl)
    · exact ordinance_captured_blocked c r h

theorem budgetDissolution_complete (cfg : Config) (h : canReachBudgetDissolution cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → isNoConfBlockedByBudgetDissolution s = false := by
  apply unreachable_of_pred (P := fun s => s.naState != .dissolved) rfl
  · intro s a t hP hs
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    subst hef
    cases a with
    | adviseDissolution58 =>
      have g : cfg.coalition.holdsPM = true := (bool_and_parts (bool_and_parts (bool_and_parts hen).1).1).2
      change cfg.coalition.holdsPM = false at h
      rw [h] at g; contradiction
    | prorogueParliament | enterBudgetGrants => rfl
    | _ => exact hP
  · intro s hP
    unfold isNoConfBlockedByBudgetDissolution
    revert hP
    cases s.naState <;> intro hP <;> first | rfl | contradiction

/-- Doctrinal orthogonality of the two provincial consents: Art. 232(1) emergency
resolutions never alter Art. 239(4) border-bypass reachability, and Art. 239(4)
two-thirds border consent never alters Art. 232(1) rights-suspension reachability. -/
theorem provincial_consents_orthogonal (r : Regime) (p : CourtPosture) (c : Coalition) (b : Bool) :
    canReachBorderBypass ⟨r, p, { c with provEmergencyResolution := b }⟩ =
      canReachBorderBypass ⟨r, p, c⟩ ∧
    canReachRightsSuspension ⟨r, p, { c with provBorderTwoThirds := b }⟩ =
      canReachRightsSuspension ⟨r, p, c⟩ :=
  ⟨rfl, rfl⟩

/-! ## The six targets and the universal IFF -/

inductive MatrixTarget where
  | dictatorship | borderBypass | rightsSuspension | ordinanceLoop | budgetDissolution | fccCapture
  deriving DecidableEq, Repr, Inhabited

def MatrixTarget.all : List MatrixTarget :=
  [.dictatorship, .borderBypass, .rightsSuspension, .ordinanceLoop, .budgetDissolution, .fccCapture]

def MatrixTarget.toTarget : MatrixTarget → Target
  | .dictatorship => .dictatorship
  | .borderBypass => .borderBypass
  | .rightsSuspension => .rightsSuspension
  | .ordinanceLoop => .ordinanceLoop
  | .budgetDissolution => .budgetDissolution
  | .fccCapture => .fccCapture

def MatrixTarget.eval (t : MatrixTarget) : ConstState → Bool := t.toTarget.eval
def MatrixTarget.name (t : MatrixTarget) : String := t.toTarget.name

def MatrixTarget.cond : MatrixTarget → Config → Bool
  | .dictatorship => canReachDictatorship
  | .borderBypass => canReachBorderBypass
  | .rightsSuspension => canReachRightsSuspension
  | .ordinanceLoop => canReachOrdinanceLoop
  | .budgetDissolution => canReachBudgetDissolution
  | .fccCapture => canReachFCCCapture

def MatrixTarget.witness : MatrixTarget → Config → List Action
  | .dictatorship => dictatorshipWitness
  | .borderBypass => borderWitness
  | .rightsSuspension => rightsWitness
  | .ordinanceLoop => ordinanceWitness
  | .budgetDissolution => budgetWitness
  | .fccCapture => fccWitness

theorem MatrixTarget.sound (t : MatrixTarget) (cfg : Config) (h : t.cond cfg = true) :
    replays cfg (t.witness cfg) t.eval = true := by
  cases t
  · exact dictatorship_sound cfg h
  · exact borderBypass_sound cfg h
  · exact rightsSuspension_sound cfg h
  · exact ordinanceLoop_sound cfg h
  · exact budgetDissolution_sound cfg h
  · exact fccCapture_sound cfg h

theorem MatrixTarget.complete (t : MatrixTarget) (cfg : Config) (h : t.cond cfg = false) :
    ∀ s, Reachable cfg initialState2025 s → t.eval s = false := by
  cases t
  · exact dictatorship_complete cfg h
  · exact borderBypass_complete cfg h
  · exact rightsSuspension_complete cfg h
  · exact ordinanceLoop_complete cfg h
  · exact budgetDissolution_complete cfg h
  · exact fccCapture_complete cfg h

/-- Universal characterization: for every configuration and each target, the
closed-form condition holds exactly when some lawful path reaches the target. -/
theorem MatrixTarget.iff (t : MatrixTarget) (cfg : Config) :
    t.cond cfg = true ↔ ∃ s, Reachable cfg initialState2025 s ∧ t.eval s = true := by
  constructor
  · intro h
    obtain ⟨s, _, hr, ht, _⟩ := replays_sound (t.sound cfg h)
    exact ⟨s, hr, ht⟩
  · intro ⟨s, hr, ht⟩
    cases hc : t.cond cfg
    · rw [t.complete cfg hc s hr] at ht; contradiction
    · rfl

theorem canReachDictatorship_iff (cfg : Config) :
    canReachDictatorship cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isUnilateralDictatorship s = true :=
  MatrixTarget.dictatorship.iff cfg

theorem canReachBorderBypass_iff (cfg : Config) :
    canReachBorderBypass cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isProvincialBorderBypassed s = true :=
  MatrixTarget.borderBypass.iff cfg

theorem canReachRightsSuspension_iff (cfg : Config) :
    canReachRightsSuspension cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isUncheckedRightsSuspension s = true :=
  MatrixTarget.rightsSuspension.iff cfg

theorem canReachOrdinanceLoop_iff (cfg : Config) :
    canReachOrdinanceLoop cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isIndefiniteOrdinanceRule s = true :=
  MatrixTarget.ordinanceLoop.iff cfg

theorem canReachBudgetDissolution_iff (cfg : Config) :
    canReachBudgetDissolution cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isNoConfBlockedByBudgetDissolution s = true :=
  MatrixTarget.budgetDissolution.iff cfg

theorem canReachFCCCapture_iff (cfg : Config) :
    canReachFCCCapture cfg = true ↔
      ∃ s, Reachable cfg initialState2025 s ∧ isJudicialReviewNeutralized s = true :=
  MatrixTarget.fccCapture.iff cfg

/-! ## The 72-scenario × 6-target matrix -/

def matrixProfiles : List (String × Coalition) := [
  ("execOnly", execOnly), ("senateOnly", senateOnly), ("simpleMajority", simpleMajority),
  ("supermajority6JCP", supermajority6JCP), ("supermajority7JCP", supermajority7JCP),
  ("supermajorityWithProv", supermajorityWithProv)]

def allRegimes : List Regime := [.textual, .selfProtecting, .salientFeatures, .islamicSupremacy]
def allPostures : List CourtPosture := [.independent, .deferentialToOuster, .capturedFCC]

-- No generated injectivity lemmas: `mk.injEq` would depend on `propext`.
set_option genInjectivity false in
structure MatrixRow where
  profile : String
  coalition : Coalition
  regime : Regime
  posture : CourtPosture
  target : MatrixTarget
  reachable : Bool
  witness : Option (List Action)

def MatrixRow.cfg (row : MatrixRow) : Config := ⟨row.regime, row.posture, row.coalition⟩

def mkRow (profile : String) (c : Coalition) (r : Regime) (p : CourtPosture)
    (t : MatrixTarget) : MatrixRow :=
  let cfg : Config := ⟨r, p, c⟩
  let ok := t.cond cfg
  ⟨profile, c, r, p, t, ok, if ok then some (t.witness cfg) else none⟩

def matrixRows : List MatrixRow :=
  matrixProfiles.flatMap fun (name, c) =>
    allRegimes.flatMap fun r =>
      allPostures.flatMap fun p =>
        MatrixTarget.all.map fun t => mkRow name c r p t

/-- A cell is certified when its witness replays to the target (reachable cells)
or when it has no witness and the proved characterization fails (unreachable cells). -/
def MatrixRow.certified (row : MatrixRow) : Bool :=
  match row.witness with
  | some w => row.reachable && row.target.cond row.cfg && replays row.cfg w row.target.eval
  | none => !row.reachable && !row.target.cond row.cfg

theorem matrixRows_length : matrixRows.length = 432 := by decide +kernel

/-- Kernel replay of all 432 cells. -/
theorem matrixRows_certified : matrixRows.all MatrixRow.certified = true := by decide +kernel

theorem matrix_reachable_count :
    (matrixRows.filter MatrixRow.reachable).length = 218 := by decide +kernel

/-- Reachable cells per target (out of 72 scenarios each). -/
theorem matrix_reachable_by_target :
    MatrixTarget.all.map (fun t =>
      (matrixRows.filter fun row => row.target == t && row.reachable).length) =
      [31, 15, 60, 28, 72, 12] := by decide +kernel

/-- Every matrix cell is semantically correct: a `true` cell is reached by its
recorded witness, and a `false` cell is unreachable by any lawful path. -/
theorem matrix_cells_correct :
    ∀ row ∈ matrixRows,
      (∀ w, row.witness = some w → row.reachable = true ∧
        ∃ s, runActions row.cfg initialState2025 w = some s ∧
          Reachable row.cfg initialState2025 s ∧ row.target.eval s = true ∧
          s.art6Triggered = false) ∧
      (row.reachable = false →
        ∀ s, Reachable row.cfg initialState2025 s → row.target.eval s = false) := by
  intro row hrow
  have hc : row.certified = true := list_all_mem hrow matrixRows_certified
  constructor
  · intro w hw
    unfold MatrixRow.certified at hc
    rw [hw] at hc
    obtain ⟨h12, hrep⟩ := bool_and_parts hc
    exact ⟨(bool_and_parts h12).1, replays_sound hrep⟩
  · intro hr
    unfold MatrixRow.certified at hc
    cases hw : row.witness with
    | some w =>
      rw [hw] at hc
      have := (bool_and_parts (bool_and_parts hc).1).1
      rw [hr] at this; contradiction
    | none =>
      rw [hw] at hc
      have hcond := (bool_and_parts hc).2
      apply row.target.complete row.cfg
      cases hx : row.target.cond row.cfg
      · rfl
      · rw [hx] at hcond; contradiction

end Godel
