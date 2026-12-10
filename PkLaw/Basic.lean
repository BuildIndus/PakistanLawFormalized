import PkLaw.Trees

/-! Structural data and checks for the encoded text of federal law.
Fault lists certify consistency with the encoded text, not legal interpretation. -/

namespace PkLaw

inductive Status where
  | inForce
  | omitted
  | repealed
  deriving DecidableEq, Repr, Inhabited

def Status.isLive : Status → Bool
  | .inForce => true
  | _ => false

structure SubEntry where
  path : String
  status : Status
  deriving DecidableEq, Repr, Inhabited

/-- Section keys are `(ctx, label)`: numbering can restart in each schedule. -/
structure Section where
  ctx : String
  label : String
  status : Status
  subs : List SubEntry
  deriving DecidableEq, Repr, Inhabited

/-- Positions are zero-based performance hints only; soundness bridges are
hint-independent. `targetCtx` scopes matching to a structural namespace
(e.g. `"body"` or `"sch1"`); `""` matches any context. An empty `targetSub`
denotes the whole section. -/
structure InternalRef where
  site : String
  targetLabel : String
  targetSub : String
  secPos : Nat
  subPos : Nat
  targetCtx : String := ""
  deriving DecidableEq, Repr, Inhabited

structure Instr where
  code : String
  title : String
  year : Nat
  sections : List Section
  defs : List String
  internalRefs : List InternalRef
  externalRefs : List (String × String × Nat)
  defRefs : List (String × String × Nat)
  deriving DecidableEq, Repr, Inhabited

def lookupAt : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookupAt xs n

theorem lookupAt_mem {xs : List α} {n : Nat} {x : α} (h : lookupAt xs n = some x) :
    x ∈ xs := by
  induction xs generalizing n with
  | nil => exact Option.noConfusion h
  | cons y ys ih =>
    cases n with
    | zero => cases Option.some.inj h; exact .head _
    | succ n => exact .tail _ (ih h)

theorem filterMap_append (f : α → Option β) (xs ys : List α) :
    (xs ++ ys).filterMap f = xs.filterMap f ++ ys.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x :: (xs ++ ys)).filterMap f = (x :: xs).filterMap f ++ ys.filterMap f
    rw [List.filterMap_cons, List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some y => exact congrArg (y :: ·) ih

def labels (i : Instr) : List String := i.sections.map (·.label)

def sectionKeys (i : Instr) : List String :=
  i.sections.map fun s => s.ctx ++ ":" ++ s.label

def sectionMatches (ctx lab : String) (s : Section) : Bool :=
  (ctx == "" || s.ctx == ctx) && s.label == lab

def sectionExistsIn (xs : List Section) (ctx lab : String) : Bool :=
  xs.any (fun s => sectionMatches ctx lab s)

def activeSectionExistsIn (xs : List Section) (ctx lab : String) : Bool :=
  xs.any (fun s => sectionMatches ctx lab s && s.status.isLive)

def sectionExists (i : Instr) (lab : String) : Bool :=
  sectionExistsIn i.sections "" lab

def activeSectionExists (i : Instr) (lab : String) : Bool :=
  activeSectionExistsIn i.sections "" lab

def subExists (s : Section) (p : String) : Bool :=
  p == "" || s.subs.any (fun u => u.path == p)

def activeSubExists (s : Section) (p : String) : Bool :=
  p == "" || s.subs.any (fun u => u.path == p && u.status.isLive)

def subExistsIn (xs : List Section) (ctx lab p : String) : Bool :=
  xs.any (fun s => sectionMatches ctx lab s && s.status.isLive && subExists s p)

def activeSubExistsIn (xs : List Section) (ctx lab p : String) : Bool :=
  xs.any (fun s => sectionMatches ctx lab s && s.status.isLive && activeSubExists s p)

private def matchesAt (xs : List α) (pos : Nat) (p : α → Bool) : Bool :=
  match lookupAt xs pos with
  | some x => p x
  | none => false

private def existsAtOrAnywhere (xs : List α) (pos : Nat) (p : α → Bool) : Bool :=
  matchesAt xs pos p || xs.any p

private def nestedExistsAtOrAnywhere (xs : List Section) (secPos subPos : Nat)
    (p : Section → Bool) (q : SubEntry → Bool) : Bool :=
  matchesAt xs secPos (fun s => p s && existsAtOrAnywhere s.subs subPos q) ||
  xs.any (fun s => p s && s.subs.any q)

private def isMissingSection (xs : List Section) (r : InternalRef) : Bool :=
  !existsAtOrAnywhere xs r.secPos (fun s => sectionMatches r.targetCtx r.targetLabel s)

private def isOmittedSection (xs : List Section) (r : InternalRef) : Bool :=
  !existsAtOrAnywhere xs r.secPos (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive) &&
  existsAtOrAnywhere xs r.secPos (fun s => sectionMatches r.targetCtx r.targetLabel s)

private def isMissingSub (xs : List Section) (r : InternalRef) : Bool :=
  if r.targetSub == "" then false
  else
    existsAtOrAnywhere xs r.secPos (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive) &&
    !nestedExistsAtOrAnywhere xs r.secPos r.subPos
      (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive)
      (fun u => u.path == r.targetSub)

private def isOmittedSub (xs : List Section) (r : InternalRef) : Bool :=
  if r.targetSub == "" then false
  else
    !nestedExistsAtOrAnywhere xs r.secPos r.subPos
      (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive)
      (fun u => u.path == r.targetSub && u.status.isLive) &&
    nestedExistsAtOrAnywhere xs r.secPos r.subPos
      (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive)
      (fun u => u.path == r.targetSub)

def internalMissingSectionFaults (i : Instr) : List (String × String) :=
  i.internalRefs.filterMap fun r =>
    if isMissingSection i.sections r then some (r.site, r.targetLabel) else none

def internalOmittedSectionFaults (i : Instr) : List (String × String) :=
  i.internalRefs.filterMap fun r =>
    if isOmittedSection i.sections r then some (r.site, r.targetLabel) else none

def internalMissingSubFaults (i : Instr) : List (String × String × String) :=
  i.internalRefs.filterMap fun r =>
    if isMissingSub i.sections r then some (r.site, r.targetLabel, r.targetSub) else none

def internalOmittedSubFaults (i : Instr) : List (String × String × String) :=
  i.internalRefs.filterMap fun r =>
    if isOmittedSub i.sections r then some (r.site, r.targetLabel, r.targetSub) else none

open Trees (StrTree)

private def externalResolves (index : List String) (indexTree : StrTree) (size pos : Nat)
    (lab : String) : Bool :=
  (decide (pos < size) && lookupAt index pos == some lab) || indexTree.contains lab

/-- An invalid position is not evidence of absence; consult the verified
index tree for misses. The usual out-of-range sentinel skips list lookup. -/
def externalFaults (index : List String) (indexTree : StrTree) (i : Instr) :
    List (String × String) :=
  let size := index.length
  i.externalRefs.filterMap fun r =>
    if !externalResolves index indexTree size r.2.2 r.2.1 then some (r.1, r.2.1) else none

def defRefFaults (i : Instr) : List (String × String) :=
  i.defRefs.filterMap fun r =>
    if !existsAtOrAnywhere i.defs r.2.2 (fun d => d == r.2.1) then some (r.1, r.2.1) else none

def duplicateSectionKeys (i : Instr) : List String := Trees.findDuplicates (sectionKeys i)

private def terminalRev (acc : List Char) : List Char → List Char
  | [] => acc
  | '/' :: tail => terminalRev [] tail
  | c :: tail => terminalRev (c :: acc) tail

def isNumberedSubPath (p : String) : Bool :=
  match (terminalRev [] p.toList).reverse with
  | [] | ['p', 'r', 'o', 'v'] | ['e', 'x', 'p', 'l'] | 'd' :: 'e' :: 'f' :: ':' :: _ => false
  | _ => true

def duplicateSubPaths (i : Instr) : List (String × String) :=
  i.sections.flatMap fun s =>
    let numbered := s.subs.filterMap (fun u => if isNumberedSubPath u.path then some u.path else none)
    (Trees.findDuplicates numbered).map fun p => (s.ctx ++ ":" ++ s.label, p)

private def parseDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    let n := c.toNat
    if 48 ≤ n && n ≤ 57 then parseDigits (acc * 10 + (n - 48)) cs else none

/-- Parse a nonempty string of ASCII decimal digits. -/
def parseNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs => parseDigits 0 cs

private def bitSetContains (bits weight : Nat) : Bool := bits / weight % 2 == 1

private def scanBodyLabels : List Section → Nat → Nat → Nat → List Nat
  | [], count, hi, bits =>
    if count < 2 then [] else
      (List.range' 2 (hi - 2)).filter (fun n => !bitSetContains bits (2 ^ n))
  | s :: ss, count, hi, bits =>
    if s.ctx == "body" then
      match parseNat? s.label with
      | none => scanBodyLabels ss count hi bits
      | some n =>
        if n > 700 then [] else
          let w := 2 ^ n
          scanBodyLabels ss (count + 1) (max hi n)
            (if bitSetContains bits w then bits else bits + w)
    else scanBodyLabels ss count hi bits

/-- List missing whole-number body labels strictly between 1 and the
maximum. A bounded bitset records printed numbers in one pass; instruments
with fewer than 2 numeric body labels or any numeric body label `> 700`
return `[]`. -/
def bodySectionGaps (i : Instr) : List Nat :=
  scanBodyLabels i.sections 0 0 0

structure CrossRef where
  sourceCode : String
  site : String
  targetCode : String
  targetLabel : String
  targetSub : String
  secPos : Nat
  subPos : Nat
  targetCtx : String := ""
  deriving DecidableEq, Repr, Inhabited

structure TargetDoc where
  code : String
  sections : List Section
  deriving DecidableEq, Repr, Inhabited

private def CrossRef.asInternal (r : CrossRef) : InternalRef :=
  ⟨r.site, r.targetLabel, r.targetSub, r.secPos, r.subPos, r.targetCtx⟩

private def crossSectionFaults (check : List Section → InternalRef → Bool)
    (target : TargetDoc) (refs : List CrossRef) : List (String × String × String) :=
  refs.filterMap fun r =>
    if r.targetCode == target.code && check target.sections r.asInternal then
      some (r.sourceCode, r.site, r.targetLabel)
    else none

private def crossSubFaults (check : List Section → InternalRef → Bool)
    (target : TargetDoc) (refs : List CrossRef) : List (String × String × String × String) :=
  refs.filterMap fun r =>
    if r.targetCode == target.code && check target.sections r.asInternal then
      some (r.sourceCode, r.site, r.targetLabel, r.targetSub)
    else none

def crossMissingSectionFaults := crossSectionFaults isMissingSection
def crossOmittedSectionFaults := crossSectionFaults isOmittedSection
def crossMissingSubFaults := crossSubFaults isMissingSub
def crossOmittedSubFaults := crossSubFaults isOmittedSub

private theorem any_of_mem {xs : List α} {x : α} {p : α → Bool}
    (hm : x ∈ xs) (hp : p x = true) : xs.any p = true := by
  induction hm with
  | head => rw [List.any, hp]; rfl
  | tail y _ ih =>
    rw [List.any, ih]
    cases p y <;> rfl

private theorem existsAtOrAnywhere_eq_any (xs : List α) (pos : Nat) (p : α → Bool) :
    existsAtOrAnywhere xs pos p = xs.any p := by
  unfold existsAtOrAnywhere matchesAt
  cases he : lookupAt xs pos with
  | none => rfl
  | some a =>
    change (p a || xs.any p) = xs.any p
    cases hp : p a with
    | false => rfl
    | true =>
      exact (any_of_mem (lookupAt_mem he) hp).symm

private theorem nestedExistsAtOrAnywhere_eq_any (xs : List Section) (secPos subPos : Nat)
    (p : Section → Bool) (q : SubEntry → Bool) :
    nestedExistsAtOrAnywhere xs secPos subPos p q = xs.any (fun s => p s && s.subs.any q) := by
  unfold nestedExistsAtOrAnywhere matchesAt
  cases he : lookupAt xs secPos with
  | none => rfl
  | some a =>
    change ((p a && existsAtOrAnywhere a.subs subPos q) || xs.any (fun s => p s && s.subs.any q)) =
      xs.any (fun s => p s && s.subs.any q)
    rw [existsAtOrAnywhere_eq_any]
    cases hp : p a && a.subs.any q with
    | false => rfl
    | true => exact (any_of_mem (lookupAt_mem he) hp).symm

private theorem not_true_iff {b : Bool} : (!b) = true ↔ b = false := by
  cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private theorem bool_false_iff_not {b : Bool} {p : Prop} (h : b = true ↔ p) :
    b = false ↔ ¬ p := by
  cases b
  · exact ⟨fun _ hp => Bool.noConfusion (h.mpr hp), fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun hn => False.elim (hn (h.mp rfl))⟩

private theorem and_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor
  all_goals first
    | exact fun _ => ⟨rfl, rfl⟩
    | exact fun _ => rfl
    | exact fun h => Bool.noConfusion h
    | exact fun h => Bool.noConfusion h.1
    | exact fun h => Bool.noConfusion h.2

private theorem bool_once_iff_ne {p : String} : (p == "") = false ↔ p ≠ "" := by
  cases h : p == "" with
  | false =>
    exact ⟨fun _ hp => Bool.noConfusion (h.symm.trans (beq_iff_eq.mpr hp)), fun _ => rfl⟩
  | true =>
    exact ⟨fun h => Bool.noConfusion h, fun hp => False.elim (hp (beq_iff_eq.mp h))⟩

private theorem mem_filterMap_iff_zero {xs : List α} {f : α → Option β} {b : β} :
    b ∈ xs.filterMap f ↔ ∃ a, a ∈ xs ∧ f a = some b := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact nomatch h
    · rintro ⟨_, hm, _⟩; exact nomatch hm
  | cons x xs ih =>
    rw [List.filterMap_cons]
    cases he : f x with
    | none =>
      constructor
      · intro h
        obtain ⟨a, ha, hb⟩ := ih.mp h
        exact ⟨a, .tail _ ha, hb⟩
      · rintro ⟨a, ha, hb⟩
        cases ha with
        | head => exact Option.noConfusion (he.symm.trans hb)
        | tail _ hm => exact ih.mpr ⟨a, hm, hb⟩
    | some y =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨x, .head _, he⟩
        | tail _ h =>
          obtain ⟨a, ha, hb⟩ := ih.mp h
          exact ⟨a, .tail _ ha, hb⟩
      · rintro ⟨a, ha, hb⟩
        cases ha with
        | head =>
          cases Option.some.inj (he.symm.trans hb)
          exact .head _
        | tail _ hm => exact .tail _ (ih.mpr ⟨a, hm, hb⟩)

private theorem mem_faults_iff (rs : List α) (check : α → Bool) (emit : α → β) (fault : β) :
    fault ∈ rs.filterMap (fun r => if check r then some (emit r) else none) ↔
      ∃ r, r ∈ rs ∧ emit r = fault ∧ check r = true := by
  refine mem_filterMap_iff_zero.trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he⟩
    split at he
    next hc => exact ⟨r, hm, Option.some.inj he, hc⟩
    · exact Option.noConfusion he
  · rintro ⟨r, hm, he, hc⟩
    exact ⟨r, hm, by rw [if_pos hc, he]⟩

private theorem list_any_ext {xs : List α} {p q : α → Bool} (h : ∀ x, p x = q x) :
    xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [List.any, List.any, h y, ih]

private theorem missingSection_spec (xs : List Section) (r : InternalRef) :
    isMissingSection xs r = true ↔ sectionExistsIn xs r.targetCtx r.targetLabel = false := by
  unfold isMissingSection sectionExistsIn
  rw [existsAtOrAnywhere_eq_any]
  exact not_true_iff

private theorem omittedSection_spec (xs : List Section) (r : InternalRef) :
    isOmittedSection xs r = true ↔
      sectionExistsIn xs r.targetCtx r.targetLabel = true ∧
      activeSectionExistsIn xs r.targetCtx r.targetLabel = false := by
  unfold isOmittedSection sectionExistsIn activeSectionExistsIn
  rw [existsAtOrAnywhere_eq_any, existsAtOrAnywhere_eq_any]
  exact ⟨fun h =>
    let h := and_true_iff.mp h
    ⟨h.2, not_true_iff.mp h.1⟩, fun ⟨he, ha⟩ =>
      and_true_iff.mpr ⟨not_true_iff.mpr ha, he⟩⟩

private theorem missingSub_spec (xs : List Section) (r : InternalRef) :
    isMissingSub xs r = true ↔
      r.targetSub ≠ "" ∧
      activeSectionExistsIn xs r.targetCtx r.targetLabel = true ∧
      subExistsIn xs r.targetCtx r.targetLabel r.targetSub = false := by
  unfold isMissingSub activeSectionExistsIn subExistsIn
  cases he : r.targetSub == "" with
  | true =>
    rw [if_pos rfl]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => False.elim (h (beq_iff_eq.mp he))⟩
  | false =>
    rw [if_neg Bool.false_ne_true, existsAtOrAnywhere_eq_any, nestedExistsAtOrAnywhere_eq_any]
    have hsub : xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
        s.subs.any (fun u => u.path == r.targetSub)) =
        xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
          subExists s r.targetSub) := by
      apply list_any_ext
      intro s
      unfold subExists
      rw [he]
      rfl
    rw [hsub]
    constructor
    · intro h
      have hp := and_true_iff.mp h
      exact ⟨bool_once_iff_ne.mp he, hp.1, not_true_iff.mp hp.2⟩
    · rintro ⟨_, ha, hm⟩
      exact and_true_iff.mpr ⟨ha, not_true_iff.mpr hm⟩

private theorem omittedSub_spec (xs : List Section) (r : InternalRef) :
    isOmittedSub xs r = true ↔
      r.targetSub ≠ "" ∧
      subExistsIn xs r.targetCtx r.targetLabel r.targetSub = true ∧
      activeSubExistsIn xs r.targetCtx r.targetLabel r.targetSub = false := by
  unfold isOmittedSub subExistsIn activeSubExistsIn
  cases he : r.targetSub == "" with
  | true =>
    rw [if_pos rfl]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨h, _⟩ => False.elim (h (beq_iff_eq.mp he))⟩
  | false =>
    rw [if_neg Bool.false_ne_true, nestedExistsAtOrAnywhere_eq_any, nestedExistsAtOrAnywhere_eq_any]
    have hsub : xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
        s.subs.any (fun u => u.path == r.targetSub)) =
        xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
          subExists s r.targetSub) := by
      apply list_any_ext
      intro s
      unfold subExists
      rw [he]
      rfl
    have hact : xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
        s.subs.any (fun u => u.path == r.targetSub && u.status.isLive)) =
        xs.any (fun s => sectionMatches r.targetCtx r.targetLabel s && s.status.isLive &&
          activeSubExists s r.targetSub) := by
      apply list_any_ext
      intro s
      unfold activeSubExists
      rw [he]
      rfl
    rw [hsub, hact]
    constructor
    · intro h
      have hp := and_true_iff.mp h
      exact ⟨bool_once_iff_ne.mp he, hp.2, not_true_iff.mp hp.1⟩
    · rintro ⟨_, h, ha⟩
      exact and_true_iff.mpr ⟨not_true_iff.mpr ha, h⟩

/-- An entry in the fault list comes from a reference to an absent label in its
target context, and every such reference contributes its site and label; witness
positions cannot alter the verdict. -/
theorem internalMissingSectionFaults_sound (i : Instr) (fault : String × String) :
    fault ∈ internalMissingSectionFaults i ↔ ∃ r, r ∈ i.internalRefs ∧
      (r.site, r.targetLabel) = fault ∧ sectionExistsIn i.sections r.targetCtx r.targetLabel = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (missingSection_spec i.sections r).mp hc⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (missingSection_spec i.sections r).mpr hc⟩

theorem internalOmittedSectionFaults_sound (i : Instr) (fault : String × String) :
    fault ∈ internalOmittedSectionFaults i ↔ ∃ r, r ∈ i.internalRefs ∧
      (r.site, r.targetLabel) = fault ∧ sectionExistsIn i.sections r.targetCtx r.targetLabel = true ∧
      activeSectionExistsIn i.sections r.targetCtx r.targetLabel = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (omittedSection_spec i.sections r).mp hc⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (omittedSection_spec i.sections r).mpr hc⟩

theorem internalMissingSubFaults_sound (i : Instr) (fault : String × String × String) :
    fault ∈ internalMissingSubFaults i ↔ ∃ r, r ∈ i.internalRefs ∧
      (r.site, r.targetLabel, r.targetSub) = fault ∧ r.targetSub ≠ "" ∧
      activeSectionExistsIn i.sections r.targetCtx r.targetLabel = true ∧
      subExistsIn i.sections r.targetCtx r.targetLabel r.targetSub = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (missingSub_spec i.sections r).mp hc⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (missingSub_spec i.sections r).mpr hc⟩

theorem internalOmittedSubFaults_sound (i : Instr) (fault : String × String × String) :
    fault ∈ internalOmittedSubFaults i ↔ ∃ r, r ∈ i.internalRefs ∧
      (r.site, r.targetLabel, r.targetSub) = fault ∧ r.targetSub ≠ "" ∧
      subExistsIn i.sections r.targetCtx r.targetLabel r.targetSub = true ∧
      activeSubExistsIn i.sections r.targetCtx r.targetLabel r.targetSub = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (omittedSub_spec i.sections r).mp hc⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (omittedSub_spec i.sections r).mpr hc⟩

theorem crossMissingSectionFaults_sound (target : TargetDoc) (refs : List CrossRef)
    (fault : String × String × String) :
    fault ∈ crossMissingSectionFaults target refs ↔ ∃ r, r ∈ refs ∧
      r.targetCode = target.code ∧ (r.sourceCode, r.site, r.targetLabel) = fault ∧
      sectionExistsIn target.sections r.targetCtx r.targetLabel = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩
    have hp := and_true_iff.mp hc
    exact ⟨r, hm, beq_iff_eq.mp hp.1, he, (missingSection_spec target.sections r.asInternal).mp hp.2⟩
  · rintro ⟨r, hm, hcode, he, hc⟩
    exact ⟨r, hm, he, and_true_iff.mpr ⟨beq_iff_eq.mpr hcode,
      (missingSection_spec target.sections r.asInternal).mpr hc⟩⟩

theorem crossOmittedSectionFaults_sound (target : TargetDoc) (refs : List CrossRef)
    (fault : String × String × String) :
    fault ∈ crossOmittedSectionFaults target refs ↔ ∃ r, r ∈ refs ∧
      r.targetCode = target.code ∧ (r.sourceCode, r.site, r.targetLabel) = fault ∧
      sectionExistsIn target.sections r.targetCtx r.targetLabel = true ∧
      activeSectionExistsIn target.sections r.targetCtx r.targetLabel = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩
    have hp := and_true_iff.mp hc
    exact ⟨r, hm, beq_iff_eq.mp hp.1, he, (omittedSection_spec target.sections r.asInternal).mp hp.2⟩
  · rintro ⟨r, hm, hcode, he, hc⟩
    exact ⟨r, hm, he, and_true_iff.mpr ⟨beq_iff_eq.mpr hcode,
      (omittedSection_spec target.sections r.asInternal).mpr hc⟩⟩

theorem crossMissingSubFaults_sound (target : TargetDoc) (refs : List CrossRef)
    (fault : String × String × String × String) :
    fault ∈ crossMissingSubFaults target refs ↔ ∃ r, r ∈ refs ∧
      r.targetCode = target.code ∧ (r.sourceCode, r.site, r.targetLabel, r.targetSub) = fault ∧
      r.targetSub ≠ "" ∧
      activeSectionExistsIn target.sections r.targetCtx r.targetLabel = true ∧
      subExistsIn target.sections r.targetCtx r.targetLabel r.targetSub = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩
    have hp := and_true_iff.mp hc
    exact ⟨r, hm, beq_iff_eq.mp hp.1, he, (missingSub_spec target.sections r.asInternal).mp hp.2⟩
  · rintro ⟨r, hm, hcode, he, hc⟩
    exact ⟨r, hm, he, and_true_iff.mpr ⟨beq_iff_eq.mpr hcode,
      (missingSub_spec target.sections r.asInternal).mpr hc⟩⟩

theorem crossOmittedSubFaults_sound (target : TargetDoc) (refs : List CrossRef)
    (fault : String × String × String × String) :
    fault ∈ crossOmittedSubFaults target refs ↔ ∃ r, r ∈ refs ∧
      r.targetCode = target.code ∧ (r.sourceCode, r.site, r.targetLabel, r.targetSub) = fault ∧
      r.targetSub ≠ "" ∧
      subExistsIn target.sections r.targetCtx r.targetLabel r.targetSub = true ∧
      activeSubExistsIn target.sections r.targetCtx r.targetLabel r.targetSub = false := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩
    have hp := and_true_iff.mp hc
    exact ⟨r, hm, beq_iff_eq.mp hp.1, he, (omittedSub_spec target.sections r.asInternal).mp hp.2⟩
  · rintro ⟨r, hm, hcode, he, hc⟩
    exact ⟨r, hm, he, and_true_iff.mpr ⟨beq_iff_eq.mpr hcode,
      (omittedSub_spec target.sections r.asInternal).mpr hc⟩⟩

private theorem externalResolves_spec (index : List String) (indexTree : StrTree)
    (hs : indexTree.isBST = true) (he : ∀ k, k ∈ indexTree.toList ↔ k ∈ index) (pos : Nat) (lab : String) :
    externalResolves index indexTree index.length pos lab = true ↔ lab ∈ index := by
  have htree : indexTree.contains lab = true ↔ lab ∈ index :=
    (indexTree.contains_iff_mem_toList hs lab).trans (he lab)
  unfold externalResolves
  cases hw : (decide (pos < index.length) && lookupAt index pos == some lab)
  · exact htree
  · exact ⟨fun _ => lookupAt_mem (beq_iff_eq.mp (and_true_iff.mp hw).2), fun _ => rfl⟩

/-- With a certified index tree whose key set equals `index`, the witness
position cannot hide or manufacture an external-reference fault. -/
theorem externalFaults_sound (index : List String) (indexTree : StrTree)
    (hs : indexTree.isBST = true) (he : ∀ k, k ∈ indexTree.toList ↔ k ∈ index)
    (i : Instr) (fault : String × String) :
    fault ∈ externalFaults index indexTree i ↔ ∃ r, r ∈ i.externalRefs ∧
      (r.1, r.2.1) = fault ∧ r.2.1 ∉ index := by
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, eq, hc⟩
    exact ⟨r, hm, eq,
      (bool_false_iff_not (externalResolves_spec index indexTree hs he r.2.2 r.2.1)).mp
        (not_true_iff.mp hc)⟩
  · rintro ⟨r, hm, eq, hc⟩
    exact ⟨r, hm, eq, not_true_iff.mpr
      ((bool_false_iff_not (externalResolves_spec index indexTree hs he r.2.2 r.2.1)).mpr hc)⟩

private theorem any_label_spec (xs : List String) (lab : String) :
    xs.any (fun x => x == lab) = true ↔ lab ∈ xs := by
  refine ⟨?_, fun hm => any_of_mem hm (beq_iff_eq.mpr rfl)⟩
  induction xs with
  | nil => intro h; exact Bool.noConfusion h
  | cons x xs ih =>
    rw [List.any]
    cases hb : x == lab
    · exact fun h => .tail _ (ih h)
    · cases beq_iff_eq.mp hb
      exact fun _ => .head _

/-- A definition fault is precisely a reference to a term not defined locally. -/
theorem defRefFaults_sound (i : Instr) (fault : String × String) :
    fault ∈ defRefFaults i ↔ ∃ r, r ∈ i.defRefs ∧
      (r.1, r.2.1) = fault ∧ r.2.1 ∉ i.defs := by
  have spec (r : String × String × Nat) :
      (!existsAtOrAnywhere i.defs r.2.2 (fun d => d == r.2.1)) = true ↔ r.2.1 ∉ i.defs := by
    rw [existsAtOrAnywhere_eq_any]
    exact not_true_iff.trans (bool_false_iff_not (any_label_spec i.defs r.2.1))
  refine (mem_faults_iff ..).trans ⟨?_, ?_⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (spec r).mp hc⟩
  · rintro ⟨r, hm, he, hc⟩; exact ⟨r, hm, he, (spec r).mpr hc⟩

end PkLaw
