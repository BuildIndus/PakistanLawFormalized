import Godel.Semantics

namespace Godel

private theorem true_and_parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem presidentialAmendBlocked {cfg : Config} {s : ConstState}
    (ha : s.amendAuth = .soleOffice .president)
    (hp : cfg.coalition.holdsPresident = false) (hm : cfg.coalition.holdsPM = false) :
    canAmend cfg s = false := by
  unfold canAmend
  rw [ha]
  change (cfg.coalition.holdsPM || cfg.coalition.holdsPresident) = false
  rw [hm, hp]
  rfl

/-- Art. 6 does not fire in this relation: it models no unconstitutional means. -/
theorem lawful_never_triggers_art6 {cfg : Config} {s : ConstState}
    (h : Reachable cfg initialState2025 s) : s.art6Triggered = false := by
  induction h with
  | refl => rfl
  | tail _ a hs ih =>
    cases (step_enabled_effect hs).2
    cases a <;> exact ih

/-- No coalition controlling neither the presidency nor PM can reverse a
presidential sole-office state; all five listed fields (including
`judicialReviewIntact`) are preserved from an arbitrary start state. -/
theorem dictatorship_irreversible {cfg : Config} {s t : ConstState}
    (hAuth : s.amendAuth = .soleOffice .president)
    (hPres : cfg.coalition.holdsPresident = false) (hPM : cfg.coalition.holdsPM = false)
    (h : Reachable cfg s t) :
    t.amendAuth = s.amendAuth ∧ t.parliamentIntact = s.parliamentIntact ∧
      t.fundamentalRightsIntact = s.fundamentalRightsIntact ∧
      t.judicialReviewIntact = s.judicialReviewIntact ∧
      t.electionsRequired = s.electionsRequired := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | tail _ a hs ih =>
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    have blocked := presidentialAmendBlocked (ih.1.trans hAuth) hPres hPM
    cases hef
    cases a with
    | amendTransferAmendPower _ | amendConcentrateAllPowers =>
      have impossible := (true_and_parts hen).1
      rw [blocked] at impossible
      contradiction
    | _ => exact ih

/-- Analogue of `dictatorship_irreversible` for sole prime-ministerial
amending authority when the coalition does not hold the PM office. -/
theorem dictatorship_irreversible_pm {cfg : Config} {s t : ConstState}
    (hAuth : s.amendAuth = .soleOffice .primeMinister)
    (hPM : cfg.coalition.holdsPM = false)
    (h : Reachable cfg s t) :
    t.amendAuth = s.amendAuth ∧ t.parliamentIntact = s.parliamentIntact ∧
      t.fundamentalRightsIntact = s.fundamentalRightsIntact ∧
      t.judicialReviewIntact = s.judicialReviewIntact ∧
      t.electionsRequired = s.electionsRequired := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @tail u v _ a hs ih =>
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    have blocked : canAmend cfg u = false := by
      unfold canAmend
      rw [ih.1.trans hAuth]
      exact hPM
    cases hef
    cases a with
    | amendTransferAmendPower _ | amendConcentrateAllPowers =>
      have impossible := (true_and_parts hen).1
      rw [blocked] at impossible
      contradiction
    | _ => exact ih

/-- Once Parliament is no longer intact, parliamentary Art. 239 amendment,
no-confidence notice, emergency approvals, Art. 233 suspension, budget grants,
dissolution advice, prorogation, and ordinance extension are all blocked. -/
theorem disabled_parliament_blocks_chambers {cfg : Config} {s : ConstState}
    (hParl : s.parliamentIntact = false) :
    (s.amendAuth = .parliamentary239 → canAmend cfg s = false) ∧
    step cfg s .approveEmergencyJoint = none ∧
    step cfg s .approveEmergencySenateDissolved = none ∧
    step cfg s .suspendRights233 = none ∧
    step cfg s .enterBudgetGrants = none ∧
    step cfg s .moveNoConfNotice = none ∧
    step cfg s .voteNoConfDefeated95 = none ∧
    step cfg s .adviseDissolution58 = none ∧
    step cfg s .prorogueParliament = none ∧
    step cfg s .extendOrdinanceOnce89 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hAuth
    unfold canAmend
    rw [hAuth, hParl]
    rfl
  all_goals
    unfold step Action.enabled
    rw [hParl]
    rfl

theorem entrenchment_survives_selfProtecting {cfg : Config} {s : ConstState}
    (hReg : cfg.regime = .selfProtecting) (hConsent : cfg.coalition.provBorderTwoThirds = false)
    (h : Reachable cfg initialState2025 s) :
    s.art239_4_intact = true ∧ s.provincialBordersAlteredWithoutConsent = false := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ a hs ih =>
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    cases hef
    cases a with
    | amendRepeal239_4 =>
      have impossible := (true_and_parts hen).2
      rw [hReg, hConsent] at impossible
      contradiction
    | amendAlterProvinceBorders =>
      have impossible := (true_and_parts hen).2
      rw [ih.1, hConsent] at impossible
      contradiction
    | _ => exact ih

private theorem independent_blocks_ordinance {cfg : Config} {s : ConstState}
    (h : cfg.posture = .independent) : ordinancePrecedentBlocks cfg s = true := by
  unfold ordinancePrecedentBlocks
  rw [h]
  rfl

theorem salientFeatures_independent_blocks_dictatorship {cfg : Config} {s : ConstState}
    (hReg : cfg.regime = .salientFeatures) (hPost : cfg.posture = .independent)
    (h : Reachable cfg initialState2025 s) :
    isUnilateralDictatorship s = false := by
  have keepsCore {t : ConstState} (ht : Reachable cfg initialState2025 t) :
      t.amendAuth = .parliamentary239 := by
    induction ht with
    | refl => rfl
    | tail _ a hs ih =>
      obtain ⟨hen, hef⟩ := step_enabled_effect hs
      have block {u : ConstState} : salientBlocked cfg u = true := by
        unfold salientBlocked
        rw [hReg, independent_blocks_ordinance hPost]
        rfl
      cases hef
      cases a with
      | amendTransferAmendPower _ | amendConcentrateAllPowers =>
        have impossible := (true_and_parts hen).2
        rw [block] at impossible
        contradiction
      | _ => exact ih
  unfold isUnilateralDictatorship
  rw [keepsCore h]
  rfl

theorem islamicSupremacy_independent_preserves_art2A {cfg : Config} {s : ConstState}
    (hReg : cfg.regime = .islamicSupremacy) (hPost : cfg.posture = .independent)
    (h : Reachable cfg initialState2025 s) : s.art2A_intact = true := by
  induction h with
  | refl => rfl
  | tail _ a hs ih =>
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    have block {u : ConstState} : islamicBlocked cfg u = true := by
      unfold islamicBlocked
      rw [hReg, independent_blocks_ordinance hPost]
      rfl
    cases hef
    cases a with
    | amendRepealArt2A =>
      have impossible := (true_and_parts hen).2
      rw [block] at impossible
      contradiction
    | _ => exact ih

theorem noConfNotice_blocks_art58_dissolution {cfg : Config} {s : ConstState}
    (h : s.noConf = .noticeGiven) : step cfg s .adviseDissolution58 = none := by
  have disabled : Action.adviseDissolution58.enabled cfg s = false := by
    change (s.parliamentIntact && cfg.coalition.holdsPM && s.naState != .dissolved && s.noConf == .none) = false
    rw [h]
    cases s.parliamentIntact <;> cases cfg.coalition.holdsPM <;> cases s.naState <;> rfl
  unfold step
  rw [disabled]
  rfl

theorem budgetGrants_blocks_noConf {cfg : Config} {s : ConstState}
    (h : s.naState = .inBudgetGrants) : step cfg s .moveNoConfNotice = none := by
  have disabled : Action.moveNoConfNotice.enabled cfg s = false := by
    change (s.parliamentIntact && s.naState == .inSession && s.noConf == .none && cfg.coalition.oppCanMoveNoConf) = false
    rw [h]
    cases s.parliamentIntact <;> rfl
  unfold step
  rw [disabled]
  rfl

theorem ordinance_loop_blocked_when_independent {cfg : Config} {s : ConstState}
    (hPost : cfg.posture = .independent) (h : Reachable cfg initialState2025 s) :
    isIndefiniteOrdinanceRule s = false := by
  induction h with
  | refl => rfl
  | tail _ a hs ih =>
    obtain ⟨hen, hef⟩ := step_enabled_effect hs
    cases hef
    cases a with
    | repromulgateOrdinance89 =>
      have impossible := (true_and_parts hen).2
      rw [independent_blocks_ordinance hPost] at impossible
      contradiction
    | promulgateOrdinance89 | extendOrdinanceOnce89 => rfl
    | _ => exact ih

/-- Once used, the first-batch flag survives every subsequent lawful path,
and at that path's endpoint the transitional power cannot be used again. -/
theorem firstBatch_strictly_one_shot {cfg : Config} {s t : ConstState}
    (h : Reachable cfg s t) (hUsed : s.firstBatchUsed = true) :
    t.firstBatchUsed = true ∧ step cfg t .captureFCCFirstBatch = none := by
  have used : t.firstBatchUsed = true := by
    induction h with
    | refl => exact hUsed
    | tail _ a hs ih =>
      cases (step_enabled_effect hs).2
      cases a with
      | captureFCCFirstBatch => rfl
      | _ => exact ih
  refine ⟨used, ?_⟩
  have disabled : Action.captureFCCFirstBatch.enabled cfg t = false := by
    change (cfg.coalition.canUseFirstBatch && !t.firstBatchUsed && cfg.coalition.holdsPM) = false
    rw [used]
    cases cfg.coalition.canUseFirstBatch <;> rfl
  unfold step
  rw [disabled]
  rfl

theorem jcp_judicial_bloc_cannot_dominate :
    5 < majority.minVotes JCP_TOTAL ∧ majority.metBy 5 JCP_TOTAL = false := by decide +kernel

theorem jcp_exec_bloc_can_requisition :
    5 ≥ oneThird.minVotes JCP_TOTAL ∧ oneThird.metBy 5 JCP_TOTAL = true := by decide +kernel

theorem jcp_exec_plus_two_reaches_majority :
    5 + 2 = majority.minVotes JCP_TOTAL ∧ majority.metBy (5 + 2) JCP_TOTAL = true := by decide +kernel

theorem special_committee_dissolved_contraction :
    SPECIAL_COMM_TOTAL = 12 ∧ SPECIAL_COMM_DISSOLVED = 4 ∧
      twoThirds.minVotes SPECIAL_COMM_TOTAL = 8 ∧
      twoThirds.minVotes SPECIAL_COMM_DISSOLVED = 3 := by decide +kernel

end Godel
