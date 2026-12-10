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
  | 0, frontier, seen =>
    match frontier.find? (fun tr => target tr.1) with
    | some (_, revPath) => (some revPath.reverse, seen.states)
    | none => (none, seen.states)
  | _ + 1, [], seen => (none, seen.states)
  | fuel + 1, x :: xs, seen =>
    match (x :: xs).find? (fun tr => target tr.1) with
    | some (_, revPath) => (some revPath.reverse, seen.states)
    | none =>
      let (next, seen) := expand cfg (x :: xs) seen
      bfs cfg target fuel next seen

/-- Search up to `fuel` transitions from `s0`. `bfsWitness_sound` and
`bfsWitness_shortest` certify in the kernel that every returned witness replays
via `runActions` to a target state (proving `Reachable`) and has minimum length
among all lawful paths to `target`; `none` alone is not an unreachability
certificate. -/
def bfsWitness (cfg : Config) (s0 : ConstState) (target : ConstState → Bool)
    (fuel : Nat) : Option (List Action) :=
  (bfs cfg target fuel [(s0, [])] ⟨.node (stateKey s0) [s0] .empty .empty, [s0]⟩).1

private theorem runActions_snoc {cfg : Config} (s0 : ConstState) {s t : ConstState} {p : List Action} {a : Action}
    (hp : runActions cfg s0 p = some s) (hs : step cfg s a = some t) :
    runActions cfg s0 (p ++ [a]) = some t := by
  induction p generalizing s0 with
  | nil =>
    cases Option.some.inj hp
    change (match step cfg s a with | none => none | some u => runActions cfg u []) = some t
    rw [hs]
    rfl
  | cons b bs ih =>
    unfold runActions at hp
    cases hb : step cfg s0 b with
    | none => rw [hb] at hp; contradiction
    | some u =>
      rw [hb] at hp
      change (match step cfg s0 b with | none => none | some v => runActions cfg v (bs ++ [a])) = some t
      rw [hb]
      exact ih u hp

private theorem mem_stepAll_step {cfg : Config} {s t : ConstState} {a : Action}
    (h : (a, t) ∈ stepAll cfg s) : step cfg s a = some t := by
  have go : ∀ xs : List Action, (a, t) ∈ xs.filterMap (fun b => (step cfg s b).map (b, ·)) →
      step cfg s a = some t := by
    intro xs
    induction xs with
    | nil => intro hm; cases hm
    | cons b bs ih =>
      intro hm
      rw [List.filterMap_cons] at hm
      cases hb : step cfg s b with
      | none =>
        rw [hb] at hm
        exact ih hm
      | some u =>
        rw [hb] at hm
        cases hm with
        | head => exact hb
        | tail _ hm' => exact ih hm'
  exact go allActions h

private def FrontierValid (cfg : Config) (s0 : ConstState) (fr : List Trace) : Prop :=
  ∀ tr, tr ∈ fr → runActions cfg s0 tr.2.reverse = some tr.1

private theorem reverseAux_append {α : Type} (xs ys zs : List α) :
    xs.reverseAux (ys ++ zs) = xs.reverseAux ys ++ zs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => exact ih (x :: ys)

private theorem reverse_cons_eq {α : Type} (x : α) (xs : List α) :
    (x :: xs).reverse = xs.reverse ++ [x] :=
  reverseAux_append xs [] [x]

private theorem mem_of_mem_reverse {α : Type} {xs : List α} {x : α} (h : x ∈ xs.reverse) : x ∈ xs := by
  have aux : ∀ (l acc : List α), x ∈ l.reverseAux acc → x ∈ l ∨ x ∈ acc := by
    intro l
    induction l with
    | nil => intro acc hm; exact Or.inr hm
    | cons y ys ih =>
      intro acc hm
      match ih (y :: acc) hm with
      | Or.inl hys => exact Or.inl (.tail _ hys)
      | Or.inr hyacc =>
        cases hyacc with
        | head => exact Or.inl (.head _)
        | tail _ hacc => exact Or.inr hacc
  match aux xs [] h with
  | Or.inl hxs => exact hxs
  | Or.inr hnil => cases hnil

private theorem expand_valid {cfg : Config} {s0 : ConstState} {fr : List Trace} {seen : Visited}
    (hfr : FrontierValid cfg s0 fr) :
    FrontierValid cfg s0 (expand cfg fr seen).1 := by
  unfold expand
  have stepInner : ∀ (s : ConstState) (revPath : List Action) (outs : List (Action × ConstState))
      (acc : List Trace × Visited),
      runActions cfg s0 revPath.reverse = some s →
      (∀ p, p ∈ outs → step cfg s p.1 = some p.2) →
      FrontierValid cfg s0 acc.1 →
      FrontierValid cfg s0
        (outs.foldl (fun (next, seen) (a, t) =>
          match seen.index.insertFresh (stateKey t) t with
          | none => (next, seen)
          | some index => ((t, a :: revPath) :: next, ⟨index, t :: seen.states⟩)) acc).1 := by
    intro s revPath outs
    induction outs with
    | nil => intro acc _ _ hacc; exact hacc
    | cons p ps ih =>
      intro acc hrun houts hacc
      dsimp only [List.foldl]
      apply ih _ hrun (fun q hq => houts q (.tail _ hq))
      cases h_ins : acc.2.index.insertFresh (stateKey p.2) p.2 with
      | none => exact hacc
      | some idx =>
        intro tr htr
        cases htr with
        | head =>
          have hstep := houts p (.head _)
          rw [reverse_cons_eq]
          exact runActions_snoc s0 hrun hstep
        | tail _ hmem => exact hacc tr hmem
  have stepOuter : ∀ (xs : List Trace) (acc : List Trace × Visited),
      FrontierValid cfg s0 xs →
      FrontierValid cfg s0 acc.1 →
      FrontierValid cfg s0
        (xs.foldl (fun (next, seen) (s, revPath) =>
          (stepAll cfg s).foldl (fun (next, seen) (a, t) =>
            match seen.index.insertFresh (stateKey t) t with
            | none => (next, seen)
            | some index => ((t, a :: revPath) :: next, ⟨index, t :: seen.states⟩))
            (next, seen)) acc).1 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hxs hacc
      dsimp only [List.foldl]
      apply ih _ (fun tr htr => hxs tr (.tail _ htr))
      exact stepInner x.1 x.2 (stepAll cfg x.1) acc (hxs x (.head _))
        (fun p hp => mem_stepAll_step hp) hacc
  have hres := stepOuter fr ([], seen) hfr (fun _ hm => nomatch hm)
  intro tr htr
  exact hres tr (mem_of_mem_reverse htr)

private theorem find?_mem_and_true {xs : List α} {p : α → Bool} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.find?] at h
    cases hp : p y with
    | true =>
      rw [hp] at h
      cases Option.some.inj h
      exact ⟨.head _, hp⟩
    | false =>
      rw [hp] at h
      obtain ⟨hm, ht⟩ := ih h
      exact ⟨.tail _ hm, ht⟩

private theorem bfs_sound {cfg : Config} {s0 : ConstState} {target : ConstState → Bool} :
    ∀ (fuel : Nat) (fr : List Trace) (seen : Visited) (path : List Action),
      FrontierValid cfg s0 fr →
      (bfs cfg target fuel fr seen).1 = some path →
      ∃ t, runActions cfg s0 path = some t ∧ target t = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro fr seen path hfr hres
    change (match fr.find? (fun (tr : Trace) => target tr.1) with
      | some (_, revPath) => (some revPath.reverse, seen.states)
      | none => (none, seen.states)).1 = some path at hres
    cases hf : fr.find? (fun (tr : Trace) => target tr.1) with
    | none => rw [hf] at hres; cases hres
    | some tr =>
      rw [hf] at hres
      cases Option.some.inj hres
      obtain ⟨hm, ht⟩ := find?_mem_and_true hf
      exact ⟨tr.1, hfr tr hm, ht⟩
  | succ k ih =>
    intro fr seen path hfr hres
    cases fr with
    | nil => cases hres
    | cons x xs =>
      change (match (x :: xs).find? (fun (tr : Trace) => target tr.1) with
        | some (_, revPath) => (some revPath.reverse, seen.states)
        | none =>
          let (next, seen') := expand cfg (x :: xs) seen
          bfs cfg target k next seen').1 = some path at hres
      cases hf : (x :: xs).find? (fun (tr : Trace) => target tr.1) with
      | some tr =>
        rw [hf] at hres
        cases Option.some.inj hres
        obtain ⟨hm, ht⟩ := find?_mem_and_true hf
        exact ⟨tr.1, hfr tr hm, ht⟩
      | none =>
        rw [hf] at hres
        exact ih (expand cfg (x :: xs) seen).1 (expand cfg (x :: xs) seen).2 path
          (expand_valid hfr) hres

/-- Every witness returned by `bfsWitness` replays via `runActions` to a state
satisfying `target` (and hence certifies `Reachable cfg s0 t`). -/
theorem bfsWitness_sound {cfg : Config} {s0 : ConstState} {target : ConstState → Bool}
    {fuel : Nat} {path : List Action}
    (h : bfsWitness cfg s0 target fuel = some path) :
    ∃ t, runActions cfg s0 path = some t ∧ target t = true ∧ Reachable cfg s0 t := by
  have hfr0 : FrontierValid cfg s0 [(s0, [])] := by
    intro tr htr
    cases htr with
    | head => rfl
    | tail _ hm => cases hm
  obtain ⟨t, hrun, ht⟩ := bfs_sound fuel [(s0, [])] _ path hfr0 h
  exact ⟨t, hrun, ht, reachable_of_runActions hrun⟩

/-! ## Kernel proof of BFS shortest-path minimality (`bfsWitness_shortest`) -/

private theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  change decide (n = n) = true
  exact decide_eq_true rfl

private theorem state_beq_refl (s : ConstState) : (s == s) = true := by
  have hRefl : ∀ {α : Type} [BEq α] [LawfulBEq α] (x : α), (x == x) = true :=
    fun x => beq_iff_eq.mpr rfl
  cases s with
  | mk a1 b1 b2 b3 b4 b5 b6 b7 na b8 nc b9 em b10 b11 ord b12 b13 b14 =>
    change (a1 == a1 && (b1 == b1 && (b2 == b2 && (b3 == b3 && (b4 == b4 && (b5 == b5 &&
      (b6 == b6 && (b7 == b7 && (na == na && (b8 == b8 && (nc == nc && (b9 == b9 &&
      (em == em && (b10 == b10 && (b11 == b11 && (ord == ord && (b12 == b12 &&
      (b13 == b13 && b14 == b14)))))))))))))))))) = true
    rw [hRefl a1, hRefl b1, hRefl b2, hRefl b3, hRefl b4, hRefl b5, hRefl b6, hRefl b7,
        hRefl na, hRefl b8, hRefl nc, hRefl b9, hRefl em, hRefl b10, hRefl b11, hRefl ord,
        hRefl b12, hRefl b13, hRefl b14]
    rfl

private theorem hasState_cons_self (xs : List ConstState) (s : ConstState) :
    hasState (s :: xs) s = true := by
  change ((s == s) || hasState xs s) = true
  rw [state_beq_refl s]
  rfl

private theorem hasState_cons_tail {xs : List ConstState} {x s : ConstState}
    (h : hasState xs s = true) : hasState (x :: xs) s = true := by
  change ((x == s) || hasState xs s) = true
  rw [h]
  cases (x == s) <;> rfl

private theorem insertFresh_none_has {tree : StateIndex} {k : Nat} {t : ConstState}
    (h : tree.insertFresh k t = none) : hasState (tree.lookup k) t = true := by
  induction tree with
  | empty => cases h
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.insertFresh at h
    unfold StateIndex.lookup
    split at h
    · next heq =>
      rw [if_pos heq]
      split at h
      · next hb => exact hb
      · cases h
    · next hne =>
      rw [if_neg hne]
      split at h
      · next hlt =>
        rw [if_pos hlt]
        split at h
        · next hl => exact ihl hl
        · cases h
      · next hge =>
        rw [if_neg hge]
        split at h
        · next hr => exact ihr hr
        · cases h

private theorem insertFresh_some_self {tree tree' : StateIndex} {k : Nat} {t : ConstState}
    (h : tree.insertFresh k t = some tree') : hasState (tree'.lookup k) t = true := by
  induction tree generalizing tree' with
  | empty =>
    cases Option.some.inj h
    unfold StateIndex.lookup
    rw [if_pos (nat_beq_refl k)]
    exact hasState_cons_self [] t
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.insertFresh at h
    split at h
    · next heq =>
      split at h
      · cases h
      · cases Option.some.inj h
        unfold StateIndex.lookup
        rw [if_pos heq]
        exact hasState_cons_self bucket t
    · next hne =>
      split at h
      · next hlt =>
        split at h
        · cases h
        · next hl =>
          cases Option.some.inj h
          unfold StateIndex.lookup
          rw [if_neg hne, if_pos hlt]
          exact ihl hl
      · next hge =>
        split at h
        · cases h
        · next hr =>
          cases Option.some.inj h
          unfold StateIndex.lookup
          rw [if_neg hne, if_neg hge]
          exact ihr hr

private theorem insertFresh_some_mono {tree tree' : StateIndex} {k k' : Nat} {t u : ConstState}
    (h : tree.insertFresh k t = some tree') (hu : hasState (tree.lookup k') u = true) :
    hasState (tree'.lookup k') u = true := by
  induction tree generalizing tree' with
  | empty => cases hu
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.insertFresh at h
    unfold StateIndex.lookup at hu
    split at h
    · split at h
      · cases h
      · cases Option.some.inj h
        unfold StateIndex.lookup
        split at hu
        · next heq' => rw [if_pos heq']; exact hasState_cons_tail hu
        · next hne' => rw [if_neg hne']; exact hu
    · split at h
      · split at h
        · cases h
        · next hl =>
          cases Option.some.inj h
          unfold StateIndex.lookup
          split at hu
          · next heq' => rw [if_pos heq']; exact hu
          · next hne' =>
            rw [if_neg hne']
            split at hu
            · next hlt' => rw [if_pos hlt']; exact ihl hl hu
            · next hge' => rw [if_neg hge']; exact hu
      · split at h
        · cases h
        · next hr =>
          cases Option.some.inj h
          unfold StateIndex.lookup
          split at hu
          · next heq' => rw [if_pos heq']; exact hu
          · next hne' =>
            rw [if_neg hne']
            split at hu
            · next hlt' => rw [if_pos hlt']; exact hu
            · next hge' => rw [if_neg hge']; exact ihr hr hu

private theorem insertFresh_some_cases {tree tree' : StateIndex} {k k' : Nat} {t u : ConstState}
    (h : tree.insertFresh k t = some tree') (hu : hasState (tree'.lookup k') u = true) :
    hasState (tree.lookup k') u = true ∨ u = t := by
  induction tree generalizing tree' with
  | empty =>
    cases Option.some.inj h
    unfold StateIndex.lookup at hu
    split at hu
    · cases mem_of_hasState hu with
      | head => exact Or.inr rfl
      | tail _ hm => cases hm
    · split at hu <;> cases hu
  | node atKey bucket left right ihl ihr =>
    unfold StateIndex.insertFresh at h
    split at h
    · split at h
      · cases h
      · cases Option.some.inj h
        unfold StateIndex.lookup at hu
        unfold StateIndex.lookup
        split at hu
        · next heq' =>
          rw [if_pos heq']
          change ((t == u) || hasState bucket u) = true at hu
          cases ht : (t == u) with
          | true => exact Or.inr (eq_of_state_beq ht).symm
          | false => rw [ht] at hu; exact Or.inl hu
        · next hne' =>
          rw [if_neg hne']
          exact Or.inl hu
    · split at h
      · split at h
        · cases h
        · next hl =>
          cases Option.some.inj h
          unfold StateIndex.lookup at hu
          unfold StateIndex.lookup
          split at hu
          · next heq' => rw [if_pos heq']; exact Or.inl hu
          · next hne' =>
            rw [if_neg hne']
            split at hu
            · next hlt' => rw [if_pos hlt']; exact ihl hl hu
            · next hge' => rw [if_neg hge']; exact Or.inl hu
      · split at h
        · cases h
        · next hr =>
          cases Option.some.inj h
          unfold StateIndex.lookup at hu
          unfold StateIndex.lookup
          split at hu
          · next heq' => rw [if_pos heq']; exact Or.inl hu
          · next hne' =>
            rw [if_neg hne']
            split at hu
            · next hlt' => rw [if_pos hlt']; exact Or.inl hu
            · next hge' => rw [if_neg hge']; exact ihr hr hu

private theorem reverseAux_length {α : Type} (xs acc : List α) :
    (xs.reverseAux acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil =>
    change acc.length = 0 + acc.length
    exact (Nat.zero_add acc.length).symm
  | cons x xs ih =>
    change (xs.reverseAux (x :: acc)).length = (xs.length + 1) + acc.length
    rw [ih (x :: acc)]
    change xs.length + (acc.length + 1) = (xs.length + 1) + acc.length
    rw [Nat.add_assoc, Nat.add_comm acc.length 1, ← Nat.add_assoc]

private theorem reverse_length_eq {α : Type} (xs : List α) : xs.reverse.length = xs.length :=
  reverseAux_length xs []

private theorem mem_reverse_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) : x ∈ xs.reverse := by
  have aux : ∀ (l acc : List α), (x ∈ l ∨ x ∈ acc) → x ∈ l.reverseAux acc := by
    intro l
    induction l with
    | nil =>
      intro acc hor
      match hor with
      | Or.inl hnil => cases hnil
      | Or.inr hacc => exact hacc
    | cons y ys ih =>
      intro acc hor
      apply ih (y :: acc)
      match hor with
      | Or.inl hl =>
        cases hl with
        | head => exact Or.inr (.head _)
        | tail _ hys => exact Or.inl hys
      | Or.inr hacc => exact Or.inr (.tail _ hacc)
  exact aux xs [] (Or.inl h)

private theorem find?_none_false {xs : List α} {p : α → Bool}
    (h : xs.find? p = none) : ∀ x, x ∈ xs → p x = false := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons y ys ih =>
    rw [List.find?] at h
    cases hp : p y with
    | true => rw [hp] at h; cases h
    | false =>
      rw [hp] at h
      intro x hm
      cases hm with
      | head => exact hp
      | tail _ hys => exact ih h x hys

private theorem runActions_split_last {cfg : Config} :
    ∀ (p : List Action) (s0 t : ConstState),
      runActions cfg s0 p = some t → p ≠ [] →
      ∃ q a s, p = q ++ [a] ∧ q.length + 1 = p.length ∧
        runActions cfg s0 q = some s ∧ step cfg s a = some t := by
  intro p
  induction p with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons b bs ih =>
    intro s0 t hrun _
    unfold runActions at hrun
    cases hb : step cfg s0 b with
    | none => rw [hb] at hrun; cases hrun
    | some u =>
      rw [hb] at hrun
      cases bs with
      | nil =>
        cases Option.some.inj hrun
        exact ⟨[], b, s0, rfl, rfl, rfl, hb⟩
      | cons c cs =>
        obtain ⟨q, a, s, hp, hlen, hq, hs⟩ := ih u t hrun (fun h => List.noConfusion h)
        refine ⟨b :: q, a, s, ?_, ?_, ?_, hs⟩
        · rw [hp]; rfl
        · change (q.length + 1) + 1 = (c :: cs).length + 1
          rw [hlen]
        · unfold runActions
          rw [hb]
          exact hq

private def BFSInv (cfg : Config) (s0 : ConstState) (target : ConstState → Bool)
    (d : Nat) (fr : List Trace) (idx : StateIndex) : Prop :=
  (∀ tr, tr ∈ fr → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d) ∧
  (∀ p t, runActions cfg s0 p = some t → p.length ≤ d → hasState (idx.lookup (stateKey t)) t = true) ∧
  (∀ p t, runActions cfg s0 p = some t → p.length < d → target t = false) ∧
  (∀ u, hasState (idx.lookup (stateKey u)) u = true → target u = true → ∃ tr, tr ∈ fr ∧ tr.1 = u) ∧
  (∀ s a t, hasState (idx.lookup (stateKey s)) s = true →
    (∀ tr, tr ∈ fr → tr.1 ≠ s) → step cfg s a = some t →
    hasState (idx.lookup (stateKey t)) t = true)

private theorem expand_step_inv {cfg : Config} {s0 : ConstState} {target : ConstState → Bool}
    {d : Nat} {fr : List Trace} {seen : Visited}
    (hinv : BFSInv cfg s0 target d fr seen.index)
    (hnone : fr.find? (fun tr => target tr.1) = none) :
    BFSInv cfg s0 target (d + 1) (expand cfg fr seen).1 (expand cfg fr seen).2.index := by
  obtain ⟨hFrAt, hReach, hNoTgt, hTgtInFr, hClosed⟩ := hinv
  have hFrFalse : ∀ tr, tr ∈ fr → target tr.1 = false := find?_none_false hnone
  have hOldFalse : ∀ u, hasState (seen.index.lookup (stateKey u)) u = true → target u = false := by
    intro u hu
    cases ht : target u with
    | false => rfl
    | true =>
      obtain ⟨tr, htr, heq⟩ := hTgtInFr u hu ht
      rw [← heq] at ht
      rw [hFrFalse tr htr] at ht
      cases ht
  let innerStep := fun (revPath : List Action) (acc : List Trace × Visited) (p : Action × ConstState) =>
    match acc.2.index.insertFresh (stateKey p.2) p.2 with
    | none => acc
    | some index => ((p.2, p.1 :: revPath) :: acc.1, ⟨index, p.2 :: acc.2.states⟩)
  have foldInner : ∀ (s : ConstState) (revPath : List Action) (outs : List (Action × ConstState))
      (acc : List Trace × Visited),
      runActions cfg s0 revPath.reverse = some s →
      revPath.length = d →
      (∀ p, p ∈ outs → step cfg s p.1 = some p.2) →
      (∀ tr, tr ∈ acc.1 → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d + 1) →
      (∀ u, hasState (acc.2.index.lookup (stateKey u)) u = true →
        hasState (seen.index.lookup (stateKey u)) u = true ∨ ∃ tr, tr ∈ acc.1 ∧ tr.1 = u) →
      let res := outs.foldl (innerStep revPath) acc
      (∀ tr, tr ∈ res.1 → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d + 1) ∧
      (∀ k u, hasState (acc.2.index.lookup k) u = true → hasState (res.2.index.lookup k) u = true) ∧
      (∀ tr, tr ∈ acc.1 → tr ∈ res.1) ∧
      (∀ p, p ∈ outs → hasState (res.2.index.lookup (stateKey p.2)) p.2 = true) ∧
      (∀ u, hasState (res.2.index.lookup (stateKey u)) u = true →
        hasState (seen.index.lookup (stateKey u)) u = true ∨ ∃ tr, tr ∈ res.1 ∧ tr.1 = u) := by
    intro s revPath outs
    induction outs with
    | nil =>
      intro acc _ _ _ hA1 hA2
      exact ⟨hA1, fun _ _ hu => hu, fun _ ht => ht, (fun _ hp => by cases hp), hA2⟩
    | cons p ps ih =>
      intro acc hrun hlen houts hA1 hA2
      dsimp only [List.foldl]
      have hA1' : ∀ tr, tr ∈ (innerStep revPath acc p).1 →
          runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d + 1 := by
        dsimp only [innerStep]
        cases hins : acc.2.index.insertFresh (stateKey p.2) p.2 with
        | none => exact hA1
        | some idx' =>
          intro tr htr
          cases htr with
          | head =>
            refine ⟨?_, ?_⟩
            · rw [reverse_cons_eq]
              exact runActions_snoc s0 hrun (houts p (.head _))
            · change revPath.length + 1 = d + 1
              rw [hlen]
          | tail _ hm => exact hA1 tr hm
      have hA2' : ∀ u, hasState ((innerStep revPath acc p).2.index.lookup (stateKey u)) u = true →
          hasState (seen.index.lookup (stateKey u)) u = true ∨
            ∃ tr, tr ∈ (innerStep revPath acc p).1 ∧ tr.1 = u := by
        dsimp only [innerStep]
        cases hins : acc.2.index.insertFresh (stateKey p.2) p.2 with
        | none => exact hA2
        | some idx' =>
          intro u hu
          match insertFresh_some_cases hins hu with
          | Or.inl hold =>
            match hA2 u hold with
            | Or.inl hseen => exact Or.inl hseen
            | Or.inr ⟨tr, htr, heq⟩ => exact Or.inr ⟨tr, .tail _ htr, heq⟩
          | Or.inr heq => exact Or.inr ⟨(p.2, p.1 :: revPath), .head _, heq.symm⟩
      have hMonoStep : ∀ k u, hasState (acc.2.index.lookup k) u = true →
          hasState ((innerStep revPath acc p).2.index.lookup k) u = true := by
        intro k u hu
        dsimp only [innerStep]
        cases hins : acc.2.index.insertFresh (stateKey p.2) p.2 with
        | none => exact hu
        | some idx' => exact insertFresh_some_mono hins hu
      have hAccSub : ∀ tr, tr ∈ acc.1 → tr ∈ (innerStep revPath acc p).1 := by
        intro tr htr
        dsimp only [innerStep]
        cases acc.2.index.insertFresh (stateKey p.2) p.2 with
        | none => exact htr
        | some _ => exact .tail _ htr
      have hPIn : hasState ((innerStep revPath acc p).2.index.lookup (stateKey p.2)) p.2 = true := by
        dsimp only [innerStep]
        cases hins : acc.2.index.insertFresh (stateKey p.2) p.2 with
        | none => exact insertFresh_none_has hins
        | some idx' => exact insertFresh_some_self hins
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        ih (innerStep revPath acc p) hrun hlen (fun q hq => houts q (.tail _ hq)) hA1' hA2'
      refine ⟨r1, fun k u hu => r2 k u (hMonoStep k u hu), fun tr htr => r3 tr (hAccSub tr htr), ?_, r5⟩
      intro q hq
      cases hq with
      | head => exact r2 (stateKey p.2) p.2 hPIn
      | tail _ hps => exact r4 q hps
  let outerStep := fun (acc : List Trace × Visited) (tr : Trace) =>
    (stepAll cfg tr.1).foldl (innerStep tr.2) acc
  have foldOuter : ∀ (xs : List Trace) (acc : List Trace × Visited),
      (∀ tr, tr ∈ xs → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d) →
      (∀ tr, tr ∈ acc.1 → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d + 1) →
      (∀ u, hasState (acc.2.index.lookup (stateKey u)) u = true →
        hasState (seen.index.lookup (stateKey u)) u = true ∨ ∃ tr, tr ∈ acc.1 ∧ tr.1 = u) →
      let res := xs.foldl outerStep acc
      (∀ tr, tr ∈ res.1 → runActions cfg s0 tr.2.reverse = some tr.1 ∧ tr.2.length = d + 1) ∧
      (∀ k u, hasState (acc.2.index.lookup k) u = true → hasState (res.2.index.lookup k) u = true) ∧
      (∀ tr a t, tr ∈ xs → step cfg tr.1 a = some t → hasState (res.2.index.lookup (stateKey t)) t = true) ∧
      (∀ u, hasState (res.2.index.lookup (stateKey u)) u = true →
        hasState (seen.index.lookup (stateKey u)) u = true ∨ ∃ tr, tr ∈ res.1 ∧ tr.1 = u) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hA1 hA2
      exact ⟨hA1, fun _ _ hu => hu, (fun _ _ _ hm _ => by cases hm), hA2⟩
    | cons x xs ih =>
      intro acc hxs hA1 hA2
      dsimp only [List.foldl]
      obtain ⟨hxRun, hxLen⟩ := hxs x (.head _)
      obtain ⟨i1, i2, _, i4, i5⟩ :=
        foldInner x.1 x.2 (stepAll cfg x.1) acc hxRun hxLen (fun p hp => mem_stepAll_step hp) hA1 hA2
      obtain ⟨o1, o2, o3, o4⟩ :=
        ih (outerStep acc x) (fun tr htr => hxs tr (.tail _ htr)) i1 i5
      refine ⟨o1, fun k u hu => o2 k u (i2 k u hu), ?_, o4⟩
      intro tr a t htr hst
      cases htr with
      | head => exact o2 (stateKey t) t (i4 (a, t) (mem_stepAll hst))
      | tail _ htail => exact o3 tr a t htail hst
  have hraw := foldOuter fr ([], seen) hFrAt (fun _ hm => nomatch hm) (fun u hu => Or.inl hu)
  obtain ⟨rFrAt, rMono, rFrSucc, rCases⟩ := hraw
  have hEx1 : (expand cfg fr seen).1 = (fr.foldl outerStep ([], seen)).1.reverse := rfl
  have hEx2 : (expand cfg fr seen).2.index = (fr.foldl outerStep ([], seen)).2.index := rfl
  rw [hEx1, hEx2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tr htr
    exact rFrAt tr (mem_of_mem_reverse htr)
  · intro p t hrun hlen
    cases Nat.eq_or_lt_of_le hlen with
    | inr hlt => exact rMono (stateKey t) t (hReach p t hrun (Nat.le_of_lt_succ hlt))
    | inl heq =>
      have hne : p ≠ [] := fun hnil => by rw [hnil] at heq; cases heq
      obtain ⟨q, a, s, _, hqlen, hqrun, hst⟩ := runActions_split_last p s0 t hrun hne
      have hqd : q.length ≤ d := by
        rw [heq] at hqlen
        exact Nat.le_of_eq (Nat.succ.inj hqlen)
      have hsIn : hasState (seen.index.lookup (stateKey s)) s = true := hReach q s hqrun hqd
      cases hmem : fr.any (fun tr => tr.1 == s) with
      | true =>
        have findFr : ∀ ys : List Trace, ys.any (fun tr => tr.1 == s) = true →
            ∃ tr, tr ∈ ys ∧ tr.1 = s := by
          intro ys
          induction ys with
          | nil => intro h; cases h
          | cons y ys' ihy =>
            intro h
            change ((y.1 == s) || ys'.any (fun tr => tr.1 == s)) = true at h
            cases hy : (y.1 == s) with
            | true => exact ⟨y, .head _, eq_of_state_beq hy⟩
            | false =>
              rw [hy] at h
              obtain ⟨tr, htr, heqs⟩ := ihy h
              exact ⟨tr, .tail _ htr, heqs⟩
        obtain ⟨tr, htr, heqs⟩ := findFr fr hmem
        rw [← heqs] at hst
        exact rFrSucc tr a t htr hst
      | false =>
        have hNotFr : ∀ tr, tr ∈ fr → tr.1 ≠ s := by
          have aux : ∀ ys : List Trace, ys.any (fun tr => tr.1 == s) = false →
              ∀ tr, tr ∈ ys → tr.1 ≠ s := by
            intro ys
            induction ys with
            | nil => intro _ _ hm; cases hm
            | cons y ys' ihy =>
              intro h tr htr
              change ((y.1 == s) || ys'.any (fun tr => tr.1 == s)) = false at h
              cases hy : (y.1 == s) with
              | true => rw [hy] at h; cases h
              | false =>
                rw [hy] at h
                cases htr with
                | head =>
                  intro heqs
                  rw [heqs, state_beq_refl] at hy
                  cases hy
                | tail _ hm => exact ihy h tr hm
          exact aux fr hmem
        exact rMono (stateKey t) t (hClosed s a t hsIn hNotFr hst)
  · intro p t hrun hlt
    exact hOldFalse t (hReach p t hrun (Nat.le_of_lt_succ hlt))
  · intro u hu ht
    match rCases u hu with
    | Or.inl hold =>
      rw [hOldFalse u hold] at ht
      cases ht
    | Or.inr ⟨tr, htr, hequ⟩ => exact ⟨tr, mem_reverse_of_mem htr, hequ⟩
  · intro s a t hsIn hNotFr' hst
    match rCases s hsIn with
    | Or.inr ⟨tr, htr, heqs⟩ =>
      exact absurd heqs (hNotFr' tr (mem_reverse_of_mem htr))
    | Or.inl hsOld =>
      cases hmem : fr.any (fun tr => tr.1 == s) with
      | true =>
        have findFr : ∀ ys : List Trace, ys.any (fun tr => tr.1 == s) = true →
            ∃ tr, tr ∈ ys ∧ tr.1 = s := by
          intro ys
          induction ys with
          | nil => intro h; cases h
          | cons y ys' ihy =>
            intro h
            change ((y.1 == s) || ys'.any (fun tr => tr.1 == s)) = true at h
            cases hy : (y.1 == s) with
            | true => exact ⟨y, .head _, eq_of_state_beq hy⟩
            | false =>
              rw [hy] at h
              obtain ⟨tr, htr, heqs⟩ := ihy h
              exact ⟨tr, .tail _ htr, heqs⟩
        obtain ⟨tr, htr, heqs⟩ := findFr fr hmem
        rw [← heqs] at hst
        exact rFrSucc tr a t htr hst
      | false =>
        have hNotFr : ∀ tr, tr ∈ fr → tr.1 ≠ s := by
          have aux : ∀ ys : List Trace, ys.any (fun tr => tr.1 == s) = false →
              ∀ tr, tr ∈ ys → tr.1 ≠ s := by
            intro ys
            induction ys with
            | nil => intro _ _ hm; cases hm
            | cons y ys' ihy =>
              intro h tr htr
              change ((y.1 == s) || ys'.any (fun tr => tr.1 == s)) = false at h
              cases hy : (y.1 == s) with
              | true => rw [hy] at h; cases h
              | false =>
                rw [hy] at h
                cases htr with
                | head =>
                  intro heqs
                  rw [heqs, state_beq_refl] at hy
                  cases hy
                | tail _ hm => exact ihy h tr hm
          exact aux fr hmem
        exact rMono (stateKey t) t (hClosed s a t hsOld hNotFr hst)

private theorem bfs_shortest {cfg : Config} {s0 : ConstState} {target : ConstState → Bool} :
    ∀ (fuel d : Nat) (fr : List Trace) (seen : Visited) (path : List Action),
      BFSInv cfg s0 target d fr seen.index →
      (bfs cfg target fuel fr seen).1 = some path →
      ∀ p2 t2, runActions cfg s0 p2 = some t2 → target t2 = true → path.length ≤ p2.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro d fr seen path hinv hres p2 t2 hrun2 ht2
    change (match fr.find? (fun (tr : Trace) => target tr.1) with
      | some (_, revPath) => (some revPath.reverse, seen.states)
      | none => (none, seen.states)).1 = some path at hres
    cases hf : fr.find? (fun (tr : Trace) => target tr.1) with
    | none => rw [hf] at hres; cases hres
    | some tr =>
      rw [hf] at hres
      cases Option.some.inj hres
      obtain ⟨hm, _⟩ := find?_mem_and_true hf
      have hlen : tr.2.reverse.length = d := by
        rw [reverse_length_eq]
        exact (hinv.1 tr hm).2
      rw [hlen]
      cases Nat.lt_or_ge p2.length d with
      | inr hge => exact hge
      | inl hlt =>
        rw [hinv.2.2.1 p2 t2 hrun2 hlt] at ht2
        cases ht2
  | succ k ih =>
    intro d fr seen path hinv hres p2 t2 hrun2 ht2
    cases fr with
    | nil => cases hres
    | cons x xs =>
      change (match (x :: xs).find? (fun (tr : Trace) => target tr.1) with
        | some (_, revPath) => (some revPath.reverse, seen.states)
        | none =>
          let (next, seen') := expand cfg (x :: xs) seen
          bfs cfg target k next seen').1 = some path at hres
      cases hf : (x :: xs).find? (fun (tr : Trace) => target tr.1) with
      | some tr =>
        rw [hf] at hres
        cases Option.some.inj hres
        obtain ⟨hm, _⟩ := find?_mem_and_true hf
        have hlen : tr.2.reverse.length = d := by
          rw [reverse_length_eq]
          exact (hinv.1 tr hm).2
        rw [hlen]
        cases Nat.lt_or_ge p2.length d with
        | inr hge => exact hge
        | inl hlt =>
          rw [hinv.2.2.1 p2 t2 hrun2 hlt] at ht2
          cases ht2
      | none =>
        rw [hf] at hres
        exact ih (d + 1) (expand cfg (x :: xs) seen).1 (expand cfg (x :: xs) seen).2 path
          (expand_step_inv hinv hf) hres p2 t2 hrun2 ht2

/-- Every witness returned by `bfsWitness` has minimum length among all lawful
action sequences from `s0` that reach a state satisfying `target`. -/
theorem bfsWitness_shortest {cfg : Config} {s0 : ConstState} {target : ConstState → Bool}
    {fuel : Nat} {path : List Action}
    (h : bfsWitness cfg s0 target fuel = some path) :
    ∀ p2 t2, runActions cfg s0 p2 = some t2 → target t2 = true → path.length ≤ p2.length := by
  have hinv0 : BFSInv cfg s0 target 0 [(s0, [])]
      (.node (stateKey s0) [s0] .empty .empty) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro tr htr
      cases htr with
      | head => exact ⟨rfl, rfl⟩
      | tail _ hm => cases hm
    · intro p t hrun hle
      cases p with
      | nil =>
        cases Option.some.inj hrun
        unfold StateIndex.lookup
        rw [if_pos (nat_beq_refl (stateKey s0))]
        exact hasState_cons_self [] s0
      | cons _ _ => cases hle
    · intro _ _ _ hlt
      cases hlt
    · intro u hu _
      unfold StateIndex.lookup at hu
      split at hu
      · cases mem_of_hasState hu with
        | head => exact ⟨(s0, []), .head _, rfl⟩
        | tail _ hm => cases hm
      · split at hu <;> cases hu
    · intro s _ _ hsIn hNotFr _
      unfold StateIndex.lookup at hsIn
      split at hsIn
      · cases mem_of_hasState hsIn with
        | head => exact absurd rfl (hNotFr (s0, []) (.head _))
        | tail _ hm => cases hm
      · split at hsIn <;> cases hsIn
  exact bfs_shortest fuel 0 [(s0, [])] _ path hinv0 h

/-- Discover states at distance at most `fuel`. Check `isClosed` on the result
before using it as an unreachability certificate. -/
def bfsReachableSet (cfg : Config) (s0 : ConstState) (fuel : Nat) : List ConstState :=
  (bfs cfg (fun _ => false) fuel [(s0, [])]
    ⟨.node (stateKey s0) [s0] .empty .empty, [s0]⟩).2.reverse

end Godel
