import Godel.Semantics

namespace Godel

def stepAll (cfg : Config) (s : ConstState) : List (Action × ConstState) :=
  allActions.filterMap fun a => (step cfg s a).map fun t => (a, t)

private def hasState (xs : List ConstState) (t : ConstState) : Bool :=
  xs.any fun s => s == t

private theorem eq_of_state_beq {s t : ConstState} (h : (s == t) = true) : s = t := by
  have parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
    cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction
  cases s
  cases t
  iterate 18
    have hp := parts h
    clear h
    obtain ⟨h₁, h⟩ := hp
    cases beq_iff_eq.mp h₁
    clear h₁
  cases beq_iff_eq.mp h
  rfl

private theorem all_true_of_mem {xs : List α} {p : α → Bool} {x : α}
    (hx : x ∈ xs) (h : xs.all p = true) : p x = true := by
  induction hx with
  | head ys =>
    change (p x && ys.all p) = true at h
    cases hp : p x
    · rw [hp] at h
      contradiction
    · rfl
  | tail y hy ih =>
    apply ih
    change (p y && _ ) = true at h
    cases hp : p y
    · rw [hp] at h
      contradiction
    · rw [hp] at h
      exact h

private theorem mem_of_hasState {xs : List ConstState} {t : ConstState}
    (h : hasState xs t = true) : t ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change ((x == t) || hasState xs t) = true at h
    cases hd : x == t
    · rw [hd] at h
      exact .tail _ (ih h)
    · cases eq_of_state_beq hd
      exact .head _

private theorem mem_stepAll {cfg : Config} {s t : ConstState} {a : Action}
    (h : step cfg s a = some t) : (a, t) ∈ stepAll cfg s := by
  have filterMap_contains {α β : Type} {xs : List α} {x : α} {y : β} {f : α → Option β}
      (hx : x ∈ xs) (hy : f x = some y) : y ∈ xs.filterMap f := by
    induction hx with
    | head ys =>
      unfold List.filterMap
      rw [hy]
      exact .head _
    | tail z hz ih =>
      unfold List.filterMap
      cases f z
      · exact ih
      · exact .tail _ ih
  exact filterMap_contains (mem_allActions a) (f := fun act => (step cfg s act).map fun u => (act, u))
    (by change (step cfg s a).map (fun u => (a, u)) = some (a, t); rw [h]; rfl)

theorem reachable_of_runActions {cfg : Config} {s0 sf : ConstState} {path : List Action}
    (h : runActions cfg s0 path = some sf) : Reachable cfg s0 sf := by
  have extend {s t : ConstState} (as : List Action) (hr : Reachable cfg s0 s)
      (hrun : runActions cfg s as = some t) : Reachable cfg s0 t := by
    induction as generalizing s with
    | nil =>
      cases Option.some.inj hrun
      exact hr
    | cons a as ih =>
      unfold runActions at hrun
      cases hs : step cfg s a with
      | none =>
        rw [hs] at hrun
        contradiction
      | some u =>
        rw [hs] at hrun
        exact ih (.tail hr a hs) hrun
  exact extend path .refl h

/-- Use a symbolic inductive invariant when a finite certificate is too large
or when one invariant applies to a family of configurations. -/
theorem unreachable_of_pred {cfg : Config} {s0 : ConstState} {P target : ConstState → Bool}
    (h0 : P s0 = true)
    (closed : ∀ s a t, P s = true → step cfg s a = some t → P t = true)
    (avoids : ∀ s, P s = true → target s = false) :
    ∀ s, Reachable cfg s0 s → target s = false := by
  intro s hr
  apply avoids
  induction hr with
  | refl => exact h0
  | tail _ a hs ih => exact closed _ a _ ih hs

private abbrev Trace := ConstState × List Action

private def stateKey (s : ConstState) : Nat :=
  let a := match s.amendAuth with
    | .parliamentary239 => 0
    | .soleOffice actor => actor.toCtorIdx + 1
  let discrete := a + 20 * (s.naState.toCtorIdx + 4 * (s.noConf.toCtorIdx +
    3 * (s.emergency.toCtorIdx + 5 * s.ordinance.toCtorIdx)))
  let flags := [
    s.art239_4_intact, s.provincialBordersAlteredWithoutConsent, s.fundamentalRightsIntact,
    s.judicialReviewIntact, s.electionsRequired, s.parliamentIntact, s.art2A_intact,
    s.senateInSession, s.dissolvedFromBudgetGrants, s.rightsSuspended233, s.art245Active,
    s.firstBatchUsed, s.fccCaptured, s.art6Triggered]
  flags.foldl (fun n b => 2 * n + b.toNat) discrete

/-- The integer key partitions the index; exact comparison in each bucket
makes collisions harmless, even if an enum is extended. -/
private inductive StateIndex where
  | empty
  | node (key : Nat) (bucket : List ConstState) (left right : StateIndex)

private def StateIndex.insertFresh (key : Nat) (s : ConstState) :
    StateIndex → Option StateIndex
  | .empty => some (.node key [s] .empty .empty)
  | .node atKey bucket left right =>
    if key == atKey then
      if hasState bucket s then none else some (.node atKey (s :: bucket) left right)
    else if key < atKey then
      match insertFresh key s left with
      | none => none
      | some newLeft => some (.node atKey bucket newLeft right)
    else
      match insertFresh key s right with
      | none => none
      | some newRight => some (.node atKey bucket left newRight)

private def StateIndex.lookup (key : Nat) : StateIndex → List ConstState
  | .empty => []
  | .node atKey bucket left right =>
    if key == atKey then bucket
    else if key < atKey then lookup key left else lookup key right

private def StateIndex.inside (inv : List ConstState) : StateIndex → Prop
  | .empty => True
  | .node _ bucket left right =>
    (∀ s, s ∈ bucket → s ∈ inv) ∧ inside inv left ∧ inside inv right

private theorem lookup_mem_inside {inv : List ConstState} {key : Nat} {s : ConstState}
    {tree : StateIndex} (ht : tree.inside inv) (hs : s ∈ tree.lookup key) : s ∈ inv := by
  induction tree with
  | empty => cases hs
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.lookup at hs
    split at hs
    · exact ht.1 s hs
    · split at hs
      · exact ihl ht.2.1 hs
      · exact ihr ht.2.2 hs

private theorem inside_insertFresh {inv : List ConstState} {key : Nat} {s : ConstState}
    {tree newTree : StateIndex} (ht : tree.inside inv) (hm : s ∈ inv)
    (hi : tree.insertFresh key s = some newTree) : newTree.inside inv := by
  induction tree generalizing newTree with
  | empty =>
    cases Option.some.inj hi
    refine ⟨?_, True.intro, True.intro⟩
    intro t h
    cases h with
    | head => exact hm
    | tail _ h => cases h
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.insertFresh at hi
    split at hi
    · split at hi
      · contradiction
      · cases Option.some.inj hi
        refine ⟨fun t h => ?_, ht.2⟩
        cases h with
        | head => exact hm
        | tail _ rest => exact ht.1 t rest
    · split at hi
      · split at hi
        · contradiction
        · next hl =>
          cases Option.some.inj hi
          exact ⟨ht.1, ihl ht.2.1 hl, ht.2.2⟩
      · split at hi
        · contradiction
        · next hr =>
          cases Option.some.inj hi
          exact ⟨ht.1, ht.2.1, ihr ht.2.2 hr⟩

private def addToIndex (tree : StateIndex) (s : ConstState) : StateIndex :=
  (tree.insertFresh (stateKey s) s).getD tree

private theorem inside_foldl {inv xs : List ConstState} {tree : StateIndex}
    (ht : tree.inside inv) (hsub : ∀ s, s ∈ xs → s ∈ inv) :
    (xs.foldl addToIndex tree).inside inv := by
  induction xs generalizing tree with
  | nil => exact ht
  | cons x xs ih =>
    apply ih _ (fun s hm => hsub s (.tail _ hm))
    unfold addToIndex
    cases hx : tree.insertFresh (stateKey x) x
    · exact ht
    · exact inside_insertFresh ht (hsub x (.head _)) hx

def isClosed (cfg : Config) (inv : List ConstState) : Bool :=
  let index := inv.foldl addToIndex .empty
  inv.all fun s => (stepAll cfg s).all fun (_, t) => hasState (index.lookup (stateKey t)) t

theorem unreachable_of_closed {cfg : Config} {s0 : ConstState} {inv : List ConstState}
    {target : ConstState → Bool} (h0 : s0 ∈ inv) (hc : isClosed cfg inv = true)
    (ht : inv.all (fun s => !target s) = true) :
    ∀ s, Reachable cfg s0 s → target s = false := by
  intro s hr
  let index := inv.foldl addToIndex .empty
  have inside : index.inside inv := inside_foldl True.intro (fun _ h => h)
  have staysInside : s ∈ inv := by
    induction hr with
    | refl => exact h0
    | @tail u t _ a hs ih =>
      let inIndex := fun w => hasState (index.lookup (stateKey w)) w
      have row := all_true_of_mem (p := fun v => (stepAll cfg v).all fun (_, w) => inIndex w) ih hc
      exact lookup_mem_inside inside (mem_of_hasState (all_true_of_mem
        (p := fun (_, w) => inIndex w) (mem_stepAll hs : (a, t) ∈ stepAll cfg u) row))
  have h := all_true_of_mem staysInside ht
  cases he : target s
  · rfl
  · rw [he] at h
    contradiction

private structure Visited where
  index : StateIndex
  states : List ConstState

private def expand (cfg : Config) (frontier : List Trace) (seen : Visited) :
    List Trace × Visited :=
  let (next, seen) := frontier.foldl (fun (next, seen) (s, revPath) =>
    (stepAll cfg s).foldl (fun (next, seen) (a, t) =>
      match seen.index.insertFresh (stateKey t) t with
      | none => (next, seen)
      | some index => ((t, a :: revPath) :: next, ⟨index, t :: seen.states⟩))
      (next, seen)) ([], seen)
  (next.reverse, seen)

private def bfs (cfg : Config) (target : ConstState → Bool) :
    Nat → List Trace → Visited → Option (List Action) × List ConstState
  | fuel, frontier, seen =>
    match frontier.find? (fun (s, _) => target s) with
    | some (_, revPath) => (some revPath.reverse, seen.states)
    | none =>
      match fuel, frontier with
      | 0, _ | _, [] => (none, seen.states)
      | fuel + 1, _ =>
        let (next, seen) := expand cfg frontier seen
        bfs cfg target fuel next seen

/-- Search up to `fuel` transitions from `s0`. A returned witness has minimum
length in the action graph; `none` alone is not an unreachability certificate. -/
def bfsWitness (cfg : Config) (s0 : ConstState) (target : ConstState → Bool)
    (fuel : Nat) : Option (List Action) :=
  (bfs cfg target fuel [(s0, [])] ⟨.node (stateKey s0) [s0] .empty .empty, [s0]⟩).1

/-- Discover states at distance at most `fuel`. Check `isClosed` on the result
before using it as an unreachability certificate. -/
def bfsReachableSet (cfg : Config) (s0 : ConstState) (fuel : Nat) : List ConstState :=
  (bfs cfg (fun _ => false) fuel [(s0, [])]
    ⟨.node (stateKey s0) [s0] .empty .empty, [s0]⟩).2.reverse

end Godel
