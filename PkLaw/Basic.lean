/-!
# PkLaw.Basic: structural data for Pakistani federal law

Statutes and the Constitution are plain Lean values. Checks return
faults as data, so even a non-empty result can be proved in the
kernel. They verify the encoding against its own data, not against
the Gazette and not as a matter of legal interpretation.
-/

namespace PkLaw

/-- A subdivision within a section or article: `"ss:(1)"` for a
subsection or clause, `"cl:(a)"` for a clause or paragraph,
`"scl:(i)"` for a subclause or subparagraph, `"prov"` for a proviso,
`"expl"` for an explanation, and `"def:term"` for a defined term. -/
abbrev Sub := String

/-- A section or article. Schedules can restart numbering, so the
identity is `(ctx, label)`, not the label alone. -/
structure Section where
  /-- `"body"` for the main text, or `"schN"` for the Nth schedule. -/
  ctx : String
  /-- The printed label, for example `"10A"` or `"295C"`. -/
  label : String
  /-- The consolidated text marks this provision as omitted or repealed. -/
  omitted : Bool
  subs : List Sub
  deriving DecidableEq, Repr

/-- A federal instrument. Each reference is `(site, target, pos)`,
with a zero-based index into the relevant target list. The generator
uses the length of that list for an absent target. A site identifies
the citing section as `"ctx:label"`, or is `"frontmatter"` for text
before the first section. -/
structure Instr where
  /-- Canonical identifier, e.g. `"ACT-XLV-1860"`, `"ORD-XLIX-2001"`
  or `"CONST-1973"`. -/
  code : String
  /-- The official short title. -/
  title : String
  /-- The enactment year, or `0` if unknown. -/
  year : Nat
  sections : List Section
  /-- Terms extracted from the instrument's definition provisions. -/
  defs : List String
  /-- Target section label and its position in `sections`. -/
  internalRefs : List (String × String × Nat)
  /-- Target instrument code and its position in the federal index. -/
  externalRefs : List (String × String × Nat)
  /-- Target term and its position in `defs`. -/
  defRefs : List (String × String × Nat)
  deriving DecidableEq, Repr

/-- A zero-based list lookup, defined by recursion so the kernel can
reduce it when checking concrete instruments with `decide`. -/
def lookupAt : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookupAt xs n

/-- Section labels in source order, including omitted sections. -/
def labels (i : Instr) : List String :=
  i.sections.map (·.label)

/-- Context-qualified keys in source order, e.g. `"body:1"` and
`"sch1:1"`. Use these rather than `labels` to check section identity. -/
def sectionKeys (i : Instr) : List String :=
  i.sections.map fun s => s.ctx ++ ":" ++ s.label

private def internalTarget (i : Instr) (r : String × String × Nat) : Option Section :=
  match lookupAt i.sections r.2.2 with
  | some s => if s.label == r.2.1 then some s else none
  | none => none

/-- Internal references whose supplied position does not hold the
named label. A matching label in another position does not pass.
The position selects an occurrence when labels recur across contexts;
this check does not establish that the citation meant that context. -/
def internalFaults (i : Instr) : List (String × String) :=
  i.internalRefs.filterMap fun r =>
    match internalTarget i r with
    | some _ => none
    | none => some (r.1, r.2.1)

/-- Internal references that resolve by label but point to a section
marked omitted or repealed. These are distinct from missing targets. -/
def omittedRefFaults (i : Instr) : List (String × String) :=
  i.internalRefs.filterMap fun r =>
    match internalTarget i r with
    | some s => if s.omitted then some (r.1, r.2.1) else none
    | none => none

/-- External references whose supplied index position does not hold
the named instrument code. -/
def externalFaults (index : List String) (i : Instr) : List (String × String) :=
  i.externalRefs.filterMap fun r =>
    if lookupAt index r.2.2 == some r.2.1 then none else some (r.1, r.2.1)

/-- Definition references whose position does not hold the named
term. This check is local to the instrument; a definition supplied
by another instrument does not count. -/
def defRefFaults (i : Instr) : List (String × String) :=
  i.defRefs.filterMap fun r =>
    if lookupAt i.defs r.2.2 == some r.2.1 then none else some (r.1, r.2.1)

end PkLaw
