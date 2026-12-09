-- shard-weight: 16828 heavy=false
-- Generated shard pk-acts-22 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XVII-1933, ACT-XXI-2017, ORD-XXIX-1985, ORD-XI-1972, ORD-XXXVI-1971, ACT-VIII-1923, ACT-VII-1903, ACT-XV-2020, ORD-XVIII-1980
import PkLaw.Basic
import PkLaw.Index

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

namespace PkLaw.Gen

open PkLaw

private theorem filterMapAppend {α β : Type} (f : α → Option β) :
    ∀ (a b : List α), (a ++ b).filterMap f = a.filterMap f ++ b.filterMap f
  | [], _ => rfl
  | x :: xs, b => by
    show (match f x with
          | none => List.filterMap f (xs ++ b)
          | some y => y :: List.filterMap f (xs ++ b)) =
        (match f x with
          | none => List.filterMap f xs
          | some y => y :: List.filterMap f xs) ++ List.filterMap f b
    cases f x with
    | none => exact filterMapAppend f xs b
    | some y => exact congrArg (y :: ·) (filterMapAppend f xs b)

private theorem appEq {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

private theorem splitInternal (i : Instr) (S : List Section) (a b : List (String × String × Nat))
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalFaults i = internalFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitOmitted (i : Instr) (S : List Section) (a b : List (String × String × Nat))
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    omittedRefFaults i = omittedRefFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      omittedRefFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold omittedRefFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitExternal (idx : List String) (i : Instr) (a b : List (String × String × Nat))
    (h : i.externalRefs = a ++ b) :
    externalFaults idx i = externalFaults idx ⟨"", "", 0, [], [], [], a, []⟩ ++
      externalFaults idx ⟨"", "", 0, [], [], [], b, []⟩ := by
  unfold externalFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitDefRefs (i : Instr) (D : List String) (a b : List (String × String × Nat))
    (hd : i.defs = D) (h : i.defRefs = a ++ b) :
    defRefFaults i = defRefFaults ⟨"", "", 0, [], D, [], [], a⟩ ++
      defRefFaults ⟨"", "", 0, [], D, [], [], b⟩ := by
  subst hd; unfold defRefFaults; rw [h]; exact filterMapAppend _ a b

-- ACT-XVII-1933: Wireless Telegraphy Act, 1933
def instr_954_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "def:wireless communication", "def:wireless telegraphy apparatus", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_954_defs : List String :=
  ["wireless communication", "wireless telegraphy apparatus", "prescribed"]
def instr_954_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:2", "10", 9), ("body:2", "10", 9), ("body:3", "4", 3), ("body:6", "3", 2), ("body:7", "6", 5), ("body:7", "6", 5), ("body:8", "6", 5), ("body:10", "4", 3)]
def instr_954_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XIII-1885", 856), ("body:11", "Saving of Telegraph Act, 1885", 962), ("body:11", "Telegraph Act, 1885", 962), ("body:11", "Telegraph Act, 1885", 962)]
def instr_954_defRefs : List (String × String × Nat) :=
  []
def instr_954 : Instr :=
  { code := "ACT-XVII-1933",
    title := "Wireless Telegraphy Act, 1933",
    year := 1933,
    sections := instr_954_sections,
    defs := instr_954_defs,
    internalRefs := instr_954_internalRefs,
    externalRefs := instr_954_externalRefs,
    defRefs := instr_954_defRefs }
theorem instr_954_internal : internalFaults instr_954 = [] := by decide +kernel
theorem instr_954_omitted : omittedRefFaults instr_954 = [] := by decide +kernel
theorem instr_954_external : externalFaults statuteIndex instr_954 = [("body:11", "Saving of Telegraph Act, 1885"), ("body:11", "Telegraph Act, 1885"), ("body:11", "Telegraph Act, 1885")] := by decide +kernel
theorem instr_954_defrefs : defRefFaults instr_954 = [] := by decide +kernel

-- ACT-XXI-2017: Witness Protection, Security and Benefit Act, 2017
def instr_955_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "def:Board", "def:criminal proceedings", "def:Government", "def:law enforcement agency", "def:prescribed", "def:programme", "def:protected person", "def:related person", "def:rules", "def:Schedule", "def:serious offence", "def:unit", "def:witness"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_955_defs : List String :=
  ["Board", "criminal proceedings", "Government", "law enforcement agency", "prescribed", "programme", "protected person", "related person", "rules", "Schedule", "serious offence", "unit", "witness"]
def instr_955_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4)]
def instr_955_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("sch1:11", "ACT-XXVII-1997", 25)]
def instr_955_defRefs : List (String × String × Nat) :=
  []
def instr_955 : Instr :=
  { code := "ACT-XXI-2017",
    title := "Witness Protection, Security and Benefit Act, 2017",
    year := 2017,
    sections := instr_955_sections,
    defs := instr_955_defs,
    internalRefs := instr_955_internalRefs,
    externalRefs := instr_955_externalRefs,
    defRefs := instr_955_defRefs }
theorem instr_955_internal : internalFaults instr_955 = [] := by decide +kernel
theorem instr_955_omitted : omittedRefFaults instr_955 = [] := by decide +kernel
theorem instr_955_external : externalFaults statuteIndex instr_955 = [] := by decide +kernel
theorem instr_955_defrefs : defRefFaults instr_955 = [] := by decide +kernel

-- ORD-XXIX-1985: Women's University Ordinance, 1985
def instr_956_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Academic Council", "def:Affiliated College", "def:Authority", "def:Chancellor", "def:Dean of University College", "def:Director", "def:Institute", "def:Officer", "def:Prescribed", "def:Principal", "def:Pro-Chancellor", "def:Syndicate", "def:Teachers", "def:Teaching Unit", "def:University", "def:University College", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["scl:(i)", "scl:(ii)", "expl"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] }]
def instr_956_defs : List String :=
  ["Academic Council", "Affiliated College", "Authority", "Chancellor", "Dean of University College", "Director", "Institute", "Officer", "Prescribed", "Principal", "Pro-Chancellor", "Syndicate", "Teachers", "Teaching Unit", "University", "University College", "Vice-Chancellor"]
def instr_956_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 16), ("body:2", "8", 7), ("body:28", "26", 26)]
def instr_956_externalRefs : List (String × String × Nat) :=
  [("body:18", "Trusts Act, 1982", 962), ("body:38", "ACT-XIX-1925", 734)]
def instr_956_defRefs : List (String × String × Nat) :=
  []
def instr_956 : Instr :=
  { code := "ORD-XXIX-1985",
    title := "Women's University Ordinance, 1985",
    year := 1985,
    sections := instr_956_sections,
    defs := instr_956_defs,
    internalRefs := instr_956_internalRefs,
    externalRefs := instr_956_externalRefs,
    defRefs := instr_956_defRefs }
theorem instr_956_internal : internalFaults instr_956 = [] := by decide +kernel
theorem instr_956_omitted : omittedRefFaults instr_956 = [] := by decide +kernel
theorem instr_956_external : externalFaults statuteIndex instr_956 = [("body:18", "Trusts Act, 1982")] := by decide +kernel
theorem instr_956_defrefs : defRefFaults instr_956 = [] := by decide +kernel

-- ORD-XI-1972: Workers' Children (Education) Ordinance, 1972
def instr_957_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "def:establishment", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_957_defs : List String :=
  ["establishment", "worker"]
def instr_957_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5A", "3", 2)]
def instr_957_externalRefs : List (String × String × Nat) :=
  [("body:3", "Workers' Children (Amendment) Act, 1973", 962)]
def instr_957_defRefs : List (String × String × Nat) :=
  []
def instr_957 : Instr :=
  { code := "ORD-XI-1972",
    title := "Workers' Children (Education) Ordinance, 1972",
    year := 1972,
    sections := instr_957_sections,
    defs := instr_957_defs,
    internalRefs := instr_957_internalRefs,
    externalRefs := instr_957_externalRefs,
    defRefs := instr_957_defRefs }
theorem instr_957_internal : internalFaults instr_957 = [] := by decide +kernel
theorem instr_957_omitted : omittedRefFaults instr_957 = [] := by decide +kernel
theorem instr_957_external : externalFaults statuteIndex instr_957 = [("body:3", "Workers' Children (Amendment) Act, 1973")] := by decide +kernel
theorem instr_957_defrefs : defRefFaults instr_957 = [] := by decide +kernel

-- ORD-XXXVI-1971: Workers' Welfare Fund Ordinance, 1971
def instr_958_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(ff)", "cl:(g)", "cl:(h)", "cl:(ha)", "cl:(j)", "def:Fund", "def:Governing Body", "def:industrial establishment", "def:Ordinance", "def:prescribed", "def:Secretary", "def:Taxation Officer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(a)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "11C", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "11D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "11F", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_958_defs : List String :=
  ["Fund", "Governing Body", "industrial establishment", "Ordinance", "prescribed", "Secretary", "Taxation Officer"]
def instr_958_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 8), ("body:4", "4A", 5), ("body:4A", "4", 3), ("body:4A", "4", 3), ("body:4A", "4", 3), ("body:10", "9", 10), ("body:10", "6", 7), ("body:10A", "10", 11), ("body:11A", "10", 11), ("body:11B", "11C", 16), ("body:11C", "11D", 17), ("body:11C", "11E", 18), ("body:11D", "11E", 18), ("body:11F", "11D", 17), ("body:11F", "1", 0), ("body:12", "10", 11), ("body:13", "4", 3)]
def instr_958_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Shops and Establishment Ordinance, 1969", 962), ("body:4", "ACT-XII-1968", 114), ("body:8", "ACT-XLV-1860", 652), ("body:11", "Chartered Accountants Ordinance, 1961", 962), ("body:11D", "ACT-IV-1936", 678), ("body:11E", "West Pakistan Urban Rent Restriction Ordinance, 1959", 962), ("body:11E", "ACT-VIII-1953", 403)]
def instr_958_defRefs : List (String × String × Nat) :=
  []
def instr_958 : Instr :=
  { code := "ORD-XXXVI-1971",
    title := "Workers' Welfare Fund Ordinance, 1971",
    year := 1971,
    sections := instr_958_sections,
    defs := instr_958_defs,
    internalRefs := instr_958_internalRefs,
    externalRefs := instr_958_externalRefs,
    defRefs := instr_958_defRefs }
theorem instr_958_internal : internalFaults instr_958 = [] := by decide +kernel
theorem instr_958_omitted : omittedRefFaults instr_958 = [] := by decide +kernel
theorem instr_958_external : externalFaults statuteIndex instr_958 = [("body:2", "West Pakistan Shops and Establishment Ordinance, 1969"), ("body:11", "Chartered Accountants Ordinance, 1961"), ("body:11E", "West Pakistan Urban Rent Restriction Ordinance, 1959")] := by decide +kernel
theorem instr_958_defrefs : defRefFaults instr_958 = [] := by decide +kernel

-- ACT-VIII-1923: Workmen's Compensation Act, 1923
def instr_959_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "cl:(k)", "cl:(l)", "cl:(ll)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "def:minor", "def:Commissioner", "def:compensation", "def:dependent", "def:employer", "def:managing agent", "def:partial disablement", "def:prescribed", "def:qualified medical practitioner", "def:seaman", "def:total disablement", "def:wages", "def:workman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "expl", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10B", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10C", omitted := false, subs := [] },
   { ctx := "body", label := "10D", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "18A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "22A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "ss:(4)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := [] },
   { ctx := "sch2", label := "29", omitted := false, subs := [] },
   { ctx := "sch2", label := "30", omitted := false, subs := [] },
   { ctx := "sch2", label := "31", omitted := false, subs := [] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := [] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "36", omitted := false, subs := [] },
   { ctx := "sch2", label := "37", omitted := false, subs := [] },
   { ctx := "sch2", label := "38", omitted := false, subs := [] },
   { ctx := "sch2", label := "39", omitted := false, subs := [] },
   { ctx := "sch2", label := "40", omitted := false, subs := [] },
   { ctx := "sch2", label := "41", omitted := false, subs := [] },
   { ctx := "sch2", label := "42", omitted := false, subs := [] },
   { ctx := "sch2", label := "43", omitted := false, subs := [] },
   { ctx := "sch2", label := "44", omitted := false, subs := [] },
   { ctx := "sch2", label := "45", omitted := false, subs := [] },
   { ctx := "sch2", label := "46", omitted := false, subs := [] },
   { ctx := "sch2", label := "47", omitted := false, subs := [] },
   { ctx := "sch2", label := "48", omitted := false, subs := [] }]
def instr_959_defs : List String :=
  ["minor", "Commissioner", "compensation", "dependent", "employer", "managing agent", "partial disablement", "prescribed", "qualified medical practitioner", "seaman", "total disablement", "wages", "workman"]
def instr_959_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 24), ("body:8", "31", 37), ("body:10", "3", 2), ("body:11", "4", 3), ("body:13", "12", 15), ("body:18A", "10", 9), ("body:18A", "10A", 10), ("body:18A", "10B", 11), ("body:18A", "16", 19), ("body:18A", "10D", 13), ("body:29", "28", 33), ("body:29", "4", 3), ("body:30", "12", 15), ("body:30A", "30", 35), ("body:32", "6", 5), ("body:32", "11", 14), ("body:32", "8", 7), ("body:32", "10", 9), ("body:32", "10A", 10), ("body:32", "10B", 11), ("body:34", "32", 38), ("body:35", "8", 7)]
def instr_959_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:2", "ACT-IX-1890", 762), ("body:14", "ACT-V-1920", 737), ("body:14", "Companies Act, 1913", 962), ("body:15", "Pensions (Navy, Army, Air Force and Mercantile Marine) Act, 1939", 962), ("body:18", "ACT-XXV-1934", 240), ("body:20", "ACT-XLV-1860", 652), ("body:23", "ACT-V-1908", 108), ("body:23", "ACT-V-1898", 109), ("body:28", "ACT-IX-1872", 122), ("body:30", "ACT-IX-1908", 431), ("body:30", "Labour Laws (Amendment) Act, 1975", 962), ("body:31", "ACT-I-1890", 781), ("body:34", "ACT-X-1897", 287)]
def instr_959_defRefs : List (String × String × Nat) :=
  []
def instr_959 : Instr :=
  { code := "ACT-VIII-1923",
    title := "Workmen's Compensation Act, 1923",
    year := 1923,
    sections := instr_959_sections,
    defs := instr_959_defs,
    internalRefs := instr_959_internalRefs,
    externalRefs := instr_959_externalRefs,
    defRefs := instr_959_defRefs }
theorem instr_959_internal : internalFaults instr_959 = [] := by decide +kernel
theorem instr_959_omitted : omittedRefFaults instr_959 = [] := by decide +kernel
theorem instr_959_external : externalFaults statuteIndex instr_959 = [("body:2", "Industrial Relations Ordinance, 1969"), ("body:14", "Companies Act, 1913"), ("body:15", "Pensions (Navy, Army, Air Force and Mercantile Marine) Act, 1939"), ("body:30", "Labour Laws (Amendment) Act, 1975")] := by decide +kernel
theorem instr_959_defrefs : defRefFaults instr_959 = [] := by decide +kernel

-- ACT-VII-1903: Works of Defence Act, 1903
def instr_960_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(j)", "cl:(k)", "scl:(v)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:land", "def:person interested", "def:Division", "def:General Officer Commanding the Division", "def:Commanding Officer", "def:Collector", "def:Court", "def:work of defence", "def:Clearance Area", "def:Funnel Area", "def:Area of Restricted Height", "def:Inner Horizontal Surface", "def:Inner Conical Surface", "def:Outer Horizontal Surface", "def:Transition Surface"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(1)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_960_defs : List String :=
  ["land", "person interested", "Division", "General Officer Commanding the Division", "Commanding Officer", "Collector", "Court", "work of defence", "Clearance Area", "Funnel Area", "Area of Restricted Height", "Inner Horizontal Surface", "Inner Conical Surface", "Outer Horizontal Surface", "Transition Surface"]
def instr_960_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 12), ("body:2", "6", 5), ("body:2", "3", 2), ("body:3", "7", 6), ("body:4", "3", 2), ("body:4", "3", 2), ("body:6", "3", 2), ("body:6", "3", 2), ("body:6", "12", 12), ("body:6", "3", 2), ("body:7", "3", 2), ("body:7", "39", 39), ("body:7A", "3", 2), ("body:9", "3", 2), ("body:9", "6", 5), ("body:9", "6", 5), ("body:9", "7", 6), ("body:9", "8", 8), ("body:11", "9", 9), ("body:11", "10", 10), ("body:12", "9", 9), ("body:12", "8", 8), ("body:12", "6", 5), ("body:12", "7", 6), ("body:13", "6", 5), ("body:13", "7", 6), ("body:16", "23", 23), ("body:16", "24", 24), ("body:17", "6", 5), ("body:17", "9", 9), ("body:17", "12", 12), ("body:17", "9", 9), ("body:17", "10", 10), ("body:17", "16", 16), ("body:18", "13", 13), ("body:19", "6", 5), ("body:19", "7", 6), ("body:19", "12", 12), ("body:23", "3", 2), ("body:23", "6", 5), ("body:23", "6", 5), ("body:23", "6", 5), ("body:23", "7", 6), ("body:24", "3", 2), ("body:25", "9", 9), ("body:25", "12", 12), ("body:26", "23", 23), ("body:30", "12", 12), ("body:31", "12", 12), ("body:31", "18", 18), ("body:31", "18", 18), ("body:32", "31", 31), ("body:33", "32", 32), ("body:35", "3", 2), ("body:36", "4", 3), ("body:36", "6", 5), ("body:36", "8", 8), ("body:36", "6", 5), ("body:36", "7", 6), ("body:36", "7A", 7), ("body:37", "6", 5), ("body:38", "6", 5), ("body:39", "12", 12), ("body:39", "23", 23), ("body:39", "3", 2), ("body:39", "10", 10), ("body:39", "12", 12), ("body:39", "7", 6)]
def instr_960_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:11", "ACT-XLV-1860", 652), ("body:11", "ACT-XLV-1860", 652), ("body:15", "ACT-V-1908", 108), ("body:42", "ACT-V-1908", 108), ("body:42", "ACT-V-1908", 108), ("body:43", "ACT-V-1908", 108)]
def instr_960_defRefs : List (String × String × Nat) :=
  []
def instr_960 : Instr :=
  { code := "ACT-VII-1903",
    title := "Works of Defence Act, 1903",
    year := 1903,
    sections := instr_960_sections,
    defs := instr_960_defs,
    internalRefs := instr_960_internalRefs,
    externalRefs := instr_960_externalRefs,
    defRefs := instr_960_defRefs }
theorem instr_960_internal : internalFaults instr_960 = [] := by decide +kernel
theorem instr_960_omitted : omittedRefFaults instr_960 = [] := by decide +kernel
theorem instr_960_external : externalFaults statuteIndex instr_960 = [] := by decide +kernel
theorem instr_960_defrefs : defRefFaults instr_960 = [] := by decide +kernel

-- ACT-XV-2020: Zainab Alert, Response and Recovery Act, 2020
def instr_961_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Act", "def:Alert", "def:Alert system", "def:Abduction", "def:Abductor", "def:Board", "def:Child", "def:Code", "def:Government", "def:missing child", "def:organization", "def:rape", "def:recovery", "def:response", "def:ZARRA"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(b)", "scl:(ix)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(x)", "cl:(h)"] }]
def instr_961_defs : List String :=
  ["Act", "Alert", "Alert system", "Abduction", "Abductor", "Board", "Child", "Code", "Government", "missing child", "organization", "rape", "recovery", "response", "ZARRA"]
def instr_961_internalRefs : List (String × String × Nat) :=
  [("body:9", "8", 7), ("body:16", "15", 14), ("body:17", "7", 6)]
def instr_961_externalRefs : List (String × String × Nat) :=
  [("body:2", "Response and Recovery Act 2020", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XXI-2018", 366), ("body:2", "ACT-V-1898", 109), ("body:8", "ACT-V-1898", 109), ("body:8", "ACT-V-1898", 109), ("body:13", "ACT-XLV-1860", 652), ("body:14", "ACT-XXII-2018", 395), ("body:15", "ACT-XLV-1860", 652)]
def instr_961_defRefs : List (String × String × Nat) :=
  []
def instr_961 : Instr :=
  { code := "ACT-XV-2020",
    title := "Zainab Alert, Response and Recovery Act, 2020",
    year := 2020,
    sections := instr_961_sections,
    defs := instr_961_defs,
    internalRefs := instr_961_internalRefs,
    externalRefs := instr_961_externalRefs,
    defRefs := instr_961_defRefs }
theorem instr_961_internal : internalFaults instr_961 = [] := by decide +kernel
theorem instr_961_omitted : omittedRefFaults instr_961 = [] := by decide +kernel
theorem instr_961_external : externalFaults statuteIndex instr_961 = [("body:2", "Response and Recovery Act 2020")] := by decide +kernel
theorem instr_961_defrefs : defRefFaults instr_961 = [] := by decide +kernel

-- ORD-XVIII-1980: Zakat and Ushr Ordinance, 1980
def instr_962_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "expl", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xa)", "cl:(xi)", "cl:(xia)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xva)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "prov", "def:Administrator-General", "def:annuity", "def:assets", "def:atiyyat", "def:Central Council", "def:Chief Administrator", "def:company", "def:Deducting Agency", "def:Deduction Date", "def:District Committee", "def:Division concerned", "def:insurer", "def:Local Committee", "def:locality", "def:maturity value", "def:prescribed", "def:produce", "def:Provincial Council", "def:recognised Provident Fund", "def:return", "def:rules", "def:sahib-e-nisab", "def:security", "def:share", "def:sub-division", "def:surrender value", "def:survival benefit", "def:Tehsil Committee", "def:Valuation Date", "def:Zakat Fund", "def:Zakat year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "expl", "cl:(d)", "cl:(e)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "ss:(3A)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1A", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := ["cl:(c)"] }]
def instr_962_defs : List String :=
  ["Administrator-General", "annuity", "assets", "atiyyat", "Central Council", "Chief Administrator", "company", "Deducting Agency", "Deduction Date", "District Committee", "Division concerned", "insurer", "Local Committee", "locality", "maturity value", "prescribed", "produce", "Provincial Council", "recognised Provident Fund", "return", "rules", "sahib-e-nisab", "security", "share", "sub-division", "surrender value", "survival benefit", "Tehsil Committee", "Valuation Date", "Zakat Fund", "Zakat year"]
def instr_962_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 12), ("body:2", "12", 11), ("body:2", "15", 14), ("body:2", "16", 15), ("body:2", "18", 17), ("body:2", "14", 13), ("body:2", "17", 16), ("body:2", "17", 16), ("body:2", "7", 6), ("body:3", "2", 1), ("body:3", "1", 0), ("body:3", "1", 0), ("body:5", "6", 5), ("body:5", "6", 5), ("body:19A", "18", 17), ("body:29A", "16", 15), ("body:29A", "17", 16), ("body:29A", "18", 17)]
def instr_962_externalRefs : List (String × String × Nat) :=
  [("body:1", "Zakat and Ushr (Third Amendment) Ordinance, 1983", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-X-1920", 799), ("body:2", "ACT-XIX-1925", 734), ("body:2", "Income Tax Ordinance, 1979", 962), ("body:2", "ACT-XXI-1860", 819), ("body:2", "Companies Act, 1913", 962), ("body:2", "Income Tax Ordinance, 1979", 962), ("body:2", "ACT-XII-1968", 114), ("body:6", "Finance Act, 1990", 962), ("body:21", "ACT-V-1898", 109), ("body:23", "ACT-XLV-1860", 652), ("body:25", "Income-tax Ordinance, 1979", 962), ("body:25", "Wealth-tax Act, 1963", 962), ("body:29A", "Zakat and Ushr (Amendment) Ordinance, 2000", 962), ("body:30", "Zakat and Ushr (Organisation) Ordinance, 1979", 962), ("sch1:3", "ACT-XXVI-1881", 548)]
def instr_962_defRefs : List (String × String × Nat) :=
  []
def instr_962 : Instr :=
  { code := "ORD-XVIII-1980",
    title := "Zakat and Ushr Ordinance, 1980",
    year := 1980,
    sections := instr_962_sections,
    defs := instr_962_defs,
    internalRefs := instr_962_internalRefs,
    externalRefs := instr_962_externalRefs,
    defRefs := instr_962_defRefs }
theorem instr_962_internal : internalFaults instr_962 = [] := by decide +kernel
theorem instr_962_omitted : omittedRefFaults instr_962 = [] := by decide +kernel
theorem instr_962_external : externalFaults statuteIndex instr_962 = [("body:1", "Zakat and Ushr (Third Amendment) Ordinance, 1983"), ("body:2", "Companies Act, 1913"), ("body:2", "Income Tax Ordinance, 1979"), ("body:2", "Companies Act, 1913"), ("body:2", "Income Tax Ordinance, 1979"), ("body:6", "Finance Act, 1990"), ("body:25", "Income-tax Ordinance, 1979"), ("body:25", "Wealth-tax Act, 1963"), ("body:29A", "Zakat and Ushr (Amendment) Ordinance, 2000"), ("body:30", "Zakat and Ushr (Organisation) Ordinance, 1979")] := by decide +kernel
theorem instr_962_defrefs : defRefFaults instr_962 = [] := by decide +kernel

end PkLaw.Gen
