/-!
# PkLaw.Rules: typed statutory rules and override edges

A rule records a provision, its norm, and the words from which it
was encoded. An override records a relationship without deleting
either rule. These functions check the integrity of an encoding;
they do not prove that a quote matches the source, that the
encoding captures the provision's meaning, or that a rule applies
to a particular case.
-/

namespace PkLaw.Rules

/-- The kind of norm recorded for a provision. -/
inductive RuleKind where
  | duty
  | prohibition
  | permission
  | power
  | definition
  | penalty
  | exemption
  | saving
  deriving DecidableEq, Repr

/-- How a provision qualifies, preserves, or displaces another.
`deeming` encodes an instruction to treat something as if it were
something else for a specified legal purpose. -/
inductive OverrideKind where
  | subjectTo
  | notwithstanding
  | saving
  | proviso
  | exception
  | deeming
  deriving DecidableEq, Repr

/-- A relationship from a rule to another provision or class of
provisions. If `targetEncoded` is `true`, `target` must be an encoded
provision designation (e.g. `"10A(2)"`). Otherwise it can name a
target outside the slice (e.g. `"any other law for the time being in
force"`). `words` quotes the source; `note` records context. -/
structure OverrideEdge where
  kind : OverrideKind
  target : String
  targetEncoded : Bool
  words : String
  note : String
  deriving DecidableEq, Repr

/-- A hand-encoded rule. `provision` identifies the exact provision
within the section or article whose `sectionLabel` appears in the
structural layer. `statement` paraphrases the norm; `quote` holds the
source words. The integrity checks work within one instrument and
one numbering context at a time. -/
structure Rule where
  id : String
  provision : String
  sectionLabel : String
  kind : RuleKind
  actor : String
  statement : String
  conditions : List String
  overrides : List OverrideEdge
  quote : String
  deriving DecidableEq, Repr

/-- All rule IDs in the slice are distinct. -/
def idsUnique (rules : List Rule) : Bool :=
  (rules.map (·.id)).eraseDups.length == rules.length

/-- Each rule's section or article label occurs in the given
structural label list. Supply labels for the slice's context. -/
def sectionsExist (labels : List String) (rules : List Rule) : Bool :=
  rules.all fun r => labels.contains r.sectionLabel

/-- Kernel-reducible prefix check on character lists. Unlike
`String.startsWith`, it works under `decide` in Lean 4.23. -/
def charsPrefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && charsPrefixOf as bs

/-- A designation equals its own section label or starts with that
label and an opening parenthesis. This checks the section boundary,
not the grammar or existence of the subdivision. -/
def provisionsMatchSections (rules : List Rule) : Bool :=
  rules.all fun r =>
    r.provision == r.sectionLabel ||
      charsPrefixOf (r.sectionLabel ++ "(").toList r.provision.toList

/-- Each rule carries a non-empty source quote. -/
def quotesPresent (rules : List Rule) : Bool :=
  rules.all fun r => !r.quote.isEmpty

/-- Each edge marked `targetEncoded` reaches at least one provision
in the same list. Edges recorded as external are not checked here. -/
def overridesResolve (rules : List Rule) : Bool :=
  rules.all fun r => r.overrides.all fun o =>
    !o.targetEncoded || rules.any (fun r' => r'.provision == o.target)

/-- The rule with the given ID carries an override edge of the
given kind aimed at the given target. -/
def edgeExists (rules : List Rule) (id target : String) (kind : OverrideKind) : Bool :=
  rules.any fun r => r.id == id && r.overrides.any fun o =>
    o.target == target && o.kind == kind

end PkLaw.Rules
