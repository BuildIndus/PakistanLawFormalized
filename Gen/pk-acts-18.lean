-- shard-weight: 72009 heavy=false
-- Generated shard pk-acts-18 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VIII-1897, ORD-LVI-2001, ORD-XLV-2000, ORD-XLIX-2000, ACT-XVI-1908, ACT-XVI-1939, ACT-XL-1997, ACT-XXIV-1948, ACT-I-1880, ACT-ILL-2010, ACT-LXIII-1973, ACT-XL-1976, ORD-II-1969, ORD-XXXIII-1977, ORD-XXI-1965, ACT-I-1890, ACT-VIII-1992, ORD-XXX-1977, ACT-XXXIV-2017, ACT-XXIV-2012, ORD-III-1947, ORD-LXXVI-2002, ORD-XXVIII-1961, ACT-XXIV-1950-2, PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972, ACT-XXIV-1937, PK-UNDATED-RULES-OF-BUSINESS, ACT-XXII-2010, ORD-XXXI-2002, ACT-III-1930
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

-- ACT-VIII-1897: Reformatory Schools Act, 1897
def instr_767_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(3)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(b)", "def:youthful offender", "def:Inspector General"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] }]
def instr_767_defs : List String :=
  ["youthful offender", "Inspector General"]
def instr_767_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5), ("body:9", "8", 7), ("body:10", "8", 7), ("body:11", "8", 7), ("body:11", "9", 8), ("body:11", "10", 9), ("body:11", "8", 7), ("body:11", "9", 8), ("body:22", "18", 17), ("body:23", "17", 16), ("body:23", "6", 5), ("body:24", "17", 16), ("body:24", "18", 17), ("body:24", "22", 21), ("body:24", "18", 17), ("body:25", "5", 4), ("body:27", "26", 25), ("body:31", "8", 7)]
def instr_767_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-V-1898", 109), ("body:32", "ACT-V-1898", 109)]
def instr_767_defRefs : List (String × String × Nat) :=
  []
def instr_767 : Instr :=
  { code := "ACT-VIII-1897",
    title := "Reformatory Schools Act, 1897",
    year := 1897,
    sections := instr_767_sections,
    defs := instr_767_defs,
    internalRefs := instr_767_internalRefs,
    externalRefs := instr_767_externalRefs,
    defRefs := instr_767_defRefs }
theorem instr_767_internal : internalFaults instr_767 = [] := by decide +kernel
theorem instr_767_omitted : omittedRefFaults instr_767 = [] := by decide +kernel
theorem instr_767_external : externalFaults statuteIndex instr_767 = [] := by decide +kernel
theorem instr_767_defrefs : defRefFaults instr_767 = [] := by decide +kernel

-- ORD-LVI-2001: Regional Development Finance Corporation and Small Business Finance Corporation (Amalgamation and Conversion) Ordinance, 2001
def instr_768_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "def:assets", "def:company", "def:contracts", "def:effective date", "def:liabilities", "def:order", "def:proceedings", "def:R.D.F.C.", "def:S.B.F.C.", "def:transfer", "def:undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_768_defs : List String :=
  ["assets", "company", "contracts", "effective date", "liabilities", "order", "proceedings", "R.D.F.C.", "S.B.F.C.", "transfer", "undertaking"]
def instr_768_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "5", 4), ("body:4", "3", 2), ("body:5", "3", 2)]
def instr_768_externalRefs : List (String × String × Nat) :=
  [("body:2", "Finance Corporation Ordinance, 1985", 962), ("body:2", "Small Business Finance Corporation Act, 1972", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:14", "Regional Development Finance Corporation Ordinance, 1985", 962), ("body:14", "Business Finance Corporation Act, 1972", 962)]
def instr_768_defRefs : List (String × String × Nat) :=
  []
def instr_768 : Instr :=
  { code := "ORD-LVI-2001",
    title := "Regional Development Finance Corporation and Small Business Finance Corporation (Amalgamation and Conversion) Ordinance, 2001",
    year := 2001,
    sections := instr_768_sections,
    defs := instr_768_defs,
    internalRefs := instr_768_internalRefs,
    externalRefs := instr_768_externalRefs,
    defRefs := instr_768_defRefs }
theorem instr_768_internal : internalFaults instr_768 = [] := by decide +kernel
theorem instr_768_omitted : omittedRefFaults instr_768 = [] := by decide +kernel
theorem instr_768_external : externalFaults statuteIndex instr_768 = [("body:2", "Finance Corporation Ordinance, 1985"), ("body:2", "Small Business Finance Corporation Act, 1972"), ("body:2", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:14", "Regional Development Finance Corporation Ordinance, 1985"), ("body:14", "Business Finance Corporation Act, 1972")] := by decide +kernel
theorem instr_768_defrefs : defRefFaults instr_768 = [] := by decide +kernel

-- ORD-XLV-2000: Registered Designs Ordinance, 2000
def instr_769_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(j)", "cl:(k)", "cl:(m)", "def:article", "def:assignee", "def:Convention country", "def:registration of design", "def:design", "def:Patent Office", "def:prescribed", "def:register", "def:registrar", "def:rules", "def:set of articles"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_769_defs : List String :=
  ["article", "assignee", "Convention country", "registration of design", "design", "Patent Office", "prescribed", "register", "registrar", "rules", "set of articles"]
def instr_769_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "4", 3), ("body:2", "13", 12), ("body:27", "7", 6)]
def instr_769_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXI-2000", 676), ("body:26", "ORD-LXI-2000", 676), ("body:36", "Patents and Designs Act, 1911", 962)]
def instr_769_defRefs : List (String × String × Nat) :=
  []
def instr_769 : Instr :=
  { code := "ORD-XLV-2000",
    title := "Registered Designs Ordinance, 2000",
    year := 2000,
    sections := instr_769_sections,
    defs := instr_769_defs,
    internalRefs := instr_769_internalRefs,
    externalRefs := instr_769_externalRefs,
    defRefs := instr_769_defRefs }
theorem instr_769_internal : internalFaults instr_769 = [] := by decide +kernel
theorem instr_769_omitted : omittedRefFaults instr_769 = [] := by decide +kernel
theorem instr_769_external : externalFaults statuteIndex instr_769 = [("body:36", "Patents and Designs Act, 1911")] := by decide +kernel
theorem instr_769_defrefs : defRefFaults instr_769 = [] := by decide +kernel

-- ORD-XLIX-2000: Registered Layout-Designs of Integrated Circuits Ordinance, 2000
def instr_770_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Controller", "def:integrated circuit", "def:layout-design", "def:Patent Office", "def:prescribed", "def:protection", "def:registration", "def:right-holder", "def:regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "scl:(iv)", "scl:(v)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "scl:(iii)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_770_defs : List String :=
  ["Controller", "integrated circuit", "layout-design", "Patent Office", "prescribed", "protection", "registration", "right-holder", "regulations"]
def instr_770_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "8", 7), ("body:2", "4", 3), ("body:4", "3", 2), ("body:5", "17", 16), ("body:5", "3", 2), ("body:5", "3", 2), ("body:7", "4", 3), ("body:8", "7", 6), ("body:13", "3", 2), ("body:13", "4", 3), ("body:13", "4", 3), ("body:15", "5", 4), ("body:15", "8", 7), ("body:16", "5", 4), ("body:19", "17", 16)]
def instr_770_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXI-2000", 676), ("body:2", "ACT-V-1908", 108), ("body:2", "ORD-LXI-2000", 676)]
def instr_770_defRefs : List (String × String × Nat) :=
  []
def instr_770 : Instr :=
  { code := "ORD-XLIX-2000",
    title := "Registered Layout-Designs of Integrated Circuits Ordinance, 2000",
    year := 2000,
    sections := instr_770_sections,
    defs := instr_770_defs,
    internalRefs := instr_770_internalRefs,
    externalRefs := instr_770_externalRefs,
    defRefs := instr_770_defRefs }
theorem instr_770_internal : internalFaults instr_770 = [] := by decide +kernel
theorem instr_770_omitted : omittedRefFaults instr_770 = [] := by decide +kernel
theorem instr_770_external : externalFaults statuteIndex instr_770 = [] := by decide +kernel
theorem instr_770_defrefs : defRefFaults instr_770 = [] := by decide +kernel

-- ACT-XVI-1908: Registration Act, 1908
def instr_771_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2a)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "def:addition", "def:book", "def:co-operative society", "def:District Court", "def:endorsed", "def:immoveable property", "def:lease", "def:minor", "def:moveable property", "def:representative"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "cl:(ba)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "prov", "cl:(b)", "ss:(2)", "expl"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "56", omitted := true, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "70A", omitted := false, subs := [] },
   { ctx := "body", label := "70B", omitted := false, subs := ["def:Photo Registrar"] },
   { ctx := "body", label := "70C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "70D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "70E", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "70F", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "expl"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := true, subs := [] },
   { ctx := "body", label := "93", omitted := true, subs := [] }]
def instr_771_defs : List String :=
  ["addition", "book", "co-operative society", "District Court", "endorsed", "immoveable property", "lease", "minor", "moveable property", "representative", "Photo Registrar"]
def instr_771_internalRefs : List (String × String × Nat) :=
  [("body:11", "68", 69), ("body:11", "72", 79), ("body:13", "10", 9), ("body:13", "11", 10), ("body:13", "12", 11), ("body:13", "10", 9), ("body:13", "11", 10), ("body:13", "12", 11), ("body:18", "17", 16), ("body:22", "21", 20), ("body:22", "21", 20), ("body:23", "24", 24), ("body:23", "25", 25), ("body:23", "26", 26), ("body:28", "17", 16), ("body:28", "17", 16), ("body:28", "18", 17), ("body:29", "28", 28), ("body:30", "28", 28), ("body:32", "89", 96), ("body:33", "32", 32), ("body:33", "32", 32), ("body:34", "41", 41), ("body:34", "43", 43), ("body:34", "45", 45), ("body:34", "69", 70), ("body:34", "75", 82), ("body:34", "77", 84), ("body:34", "88", 95), ("body:34", "89", 96), ("body:34", "23", 22), ("body:34", "24", 24), ("body:34", "25", 25), ("body:34", "26", 26), ("body:34", "25", 25), ("body:35", "58", 59), ("body:35", "61", 62), ("body:41", "40", 40), ("body:44", "42", 42), ("body:45", "42", 42), ("body:45", "44", 44), ("body:50", "17", 16), ("body:50", "18", 17), ("body:50", "17", 16), ("body:51", "17", 16), ("body:51", "18", 17), ("body:51", "89", 96), ("body:51", "18", 17), ("body:52", "62", 63), ("body:55", "21", 20), ("body:57", "62", 63), ("body:58", "89", 96), ("body:59", "52", 53), ("body:59", "58", 59), ("body:60", "34", 34), ("body:60", "35", 35), ("body:60", "58", 59), ("body:60", "59", 60), ("body:60", "59", 60), ("body:61", "59", 60), ("body:61", "60", 61), ("body:61", "21", 20), ("body:61", "52", 53), ("body:62", "19", 18), ("body:62", "19", 18), ("body:62", "59", 60), ("body:62", "60", 61), ("body:62", "57", 58), ("body:62", "64", 65), ("body:62", "65", 66), ("body:62", "66", 67), ("body:65", "21", 20), ("body:66", "21", 20), ("body:67", "30", 30), ("body:67", "30", 30), ("body:67", "66", 67), ("body:69", "21", 20), ("body:69", "25", 25), ("body:69", "34", 34), ("body:69", "63", 64), ("body:69", "51", 52), ("body:70", "25", 25), ("body:70", "34", 34), ("body:70A", "70D", 75), ("body:70E", "70D", 75), ("body:70E", "70D", 75), ("body:70E", "35", 35), ("body:70E", "41", 41), ("body:70E", "52", 53), ("body:70E", "19", 18), ("body:70E", "62", 63), ("body:70E", "16", 15), ("body:70E", "19", 18), ("body:70E", "21", 20), ("body:70E", "52", 53), ("body:70E", "53", 54), ("body:70E", "60", 61), ("body:70E", "61", 62), ("body:70E", "62", 63), ("body:70E", "19", 18), ("body:72", "58", 59), ("body:72", "59", 60), ("body:72", "60", 61), ("body:73", "71", 78), ("body:75", "58", 59), ("body:75", "59", 60), ("body:75", "60", 61), ("body:75", "74", 81), ("body:76", "72", 79), ("body:76", "75", 82), ("body:76", "72", 79), ("body:77", "72", 79), ("body:77", "76", 83), ("body:77", "75", 82), ("body:78", "30", 30), ("body:82", "19", 18), ("body:82", "21", 20), ("body:88", "58", 59), ("body:89", "17", 16), ("body:91", "90", 97)]
def instr_771_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 105), ("body:9", "Repealing and Amending Act, 1927", 962), ("body:17", "Indian Registration Act, 1866", 962), ("body:17", "Indian Registration Act, 1871", 962), ("body:17", "Indian Registration Act, 1877", 962), ("body:17", "ACT-XIX-1883", 411), ("body:17", "West Pakistan Agriculturist's Act, 1958", 962), ("body:17", "Agricultural Development Bank Ordinance, 1961", 962), ("body:46", "ACT-XXXIX-1925", 838), ("body:46A", "Registration (Amendment) Ordinance, 1962", 962), ("body:46A", "Registration (Amendment) Ordinance, 1962", 962), ("body:46A", "Records Act, 1917", 962), ("body:48", "ACT-IV-1882", 875), ("body:50", "ACT-IV-1882", 875), ("body:50", "ACT-I-1877", 826), ("body:50", "Indian Registration Act, 1866", 962), ("body:50", "Indian Registration Act, 1871", 962), ("body:50", "Indian Registration Act, 1877", 962), ("body:51", "Act and of the Evidence Act, 1872", 962), ("body:55", "Act and of the Evidence Act, 1872", 962), ("body:75", "ACT-V-1908", 108), ("body:78", "Banking Tribunals Ordinance, 1984", 962), ("body:81", "ACT-XLV-1860", 652), ("body:84", "ACT-XLV-1860", 652), ("body:84", "ACT-XLV-1860", 652), ("body:89", "ACT-XIX-1883", 411), ("body:89", "ACT-V-1908", 108), ("body:90", "Act or in the Indian Registration Act, 1877", 962), ("body:90", "Indian Registration Act, 1871", 962), ("body:90", "Sind Land Revenue Code, 1879", 962)]
def instr_771_defRefs : List (String × String × Nat) :=
  []
def instr_771 : Instr :=
  { code := "ACT-XVI-1908",
    title := "Registration Act, 1908",
    year := 1908,
    sections := instr_771_sections,
    defs := instr_771_defs,
    internalRefs := instr_771_internalRefs,
    externalRefs := instr_771_externalRefs,
    defRefs := instr_771_defRefs }
theorem instr_771_internal : internalFaults instr_771 = [] := by decide +kernel
theorem instr_771_omitted : omittedRefFaults instr_771 = [] := by decide +kernel
theorem instr_771_external : externalFaults statuteIndex instr_771 = [("body:9", "Repealing and Amending Act, 1927"), ("body:17", "Indian Registration Act, 1866"), ("body:17", "Indian Registration Act, 1871"), ("body:17", "Indian Registration Act, 1877"), ("body:17", "West Pakistan Agriculturist's Act, 1958"), ("body:17", "Agricultural Development Bank Ordinance, 1961"), ("body:46A", "Registration (Amendment) Ordinance, 1962"), ("body:46A", "Registration (Amendment) Ordinance, 1962"), ("body:46A", "Records Act, 1917"), ("body:50", "Indian Registration Act, 1866"), ("body:50", "Indian Registration Act, 1871"), ("body:50", "Indian Registration Act, 1877"), ("body:51", "Act and of the Evidence Act, 1872"), ("body:55", "Act and of the Evidence Act, 1872"), ("body:78", "Banking Tribunals Ordinance, 1984"), ("body:90", "Act or in the Indian Registration Act, 1877"), ("body:90", "Indian Registration Act, 1871"), ("body:90", "Sind Land Revenue Code, 1879")] := by decide +kernel
theorem instr_771_defrefs : defRefFaults instr_771 = [] := by decide +kernel

-- ACT-XVI-1939: Registration of Foreigners Act, 1939
def instr_772_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:foreigner", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_772_defs : List String :=
  ["foreigner", "prescribed"]
def instr_772_internalRefs : List (String × String × Nat) :=
  []
def instr_772_externalRefs : List (String × String × Nat) :=
  [("body:4", "Evidence Act, 1872", 962)]
def instr_772_defRefs : List (String × String × Nat) :=
  []
def instr_772 : Instr :=
  { code := "ACT-XVI-1939",
    title := "Registration of Foreigners Act, 1939",
    year := 1939,
    sections := instr_772_sections,
    defs := instr_772_defs,
    internalRefs := instr_772_internalRefs,
    externalRefs := instr_772_externalRefs,
    defRefs := instr_772_defRefs }
theorem instr_772_internal : internalFaults instr_772 = [] := by decide +kernel
theorem instr_772_omitted : omittedRefFaults instr_772 = [] := by decide +kernel
theorem instr_772_external : externalFaults statuteIndex instr_772 = [("body:4", "Evidence Act, 1872")] := by decide +kernel
theorem instr_772_defrefs : defRefFaults instr_772 = [] := by decide +kernel

-- ACT-XL-1997: Regulation of Generation Transmission and Distribution of Electric Power Act, 1997
def instr_773_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "cl:(iiia)", "scl:(iv)", "cl:(iva)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xa)", "cl:(xb)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "cl:(xixa)", "cl:(xixb)", "scl:(xx)", "cl:(xxa)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(a)", "cl:(b)", "cl:(xxv)", "cl:(xxva)", "cl:(xxvb)", "cl:(xxvi)", "def:Authority", "def:bulk-power consumer", "def:captive generating plant", "def:Chairman", "def:consolidated accounts", "def:consumer", "def:consumer category", "def:distribution", "def:distribution company", "def:distribution facilities", "def:distribution voltage", "def:electric power", "def:electric power service", "def:electric power supplier", "def:electric power trader", "def:generation", "def:generation company", "def:generation facility", "def:inter-connection service", "def:KESC", "def:licence", "def:licensee", "def:market operator", "def:member", "def:minimum transmission voltage", "def:national electricity policy", "def:national electricity plan", "def:national grid company", "def:PEDO", "def:person", "def:prescribed", "def:provincial grid company", "def:public sector project", "def:regulations", "def:renewable electricity", "def:service territory", "def:specified", "def:system operator", "def:transmission", "def:transmission facilities", "def:uniform tariff applicant", "def:uniform tariff application", "def:WAPDA"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(aa)", "cl:(ab)", "cl:(ac)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "8B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12D", omitted := false, subs := [] },
   { ctx := "body", label := "12E", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "12F", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12G", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12H", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12I", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12J", omitted := false, subs := [] },
   { ctx := "body", label := "12K", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "14C", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(1A)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18A", omitted := false, subs := ["cl:(l)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(1A)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "23A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23B", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "23C", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "23D", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "23E", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "23F", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "prov", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "23G", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23H", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "27A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "27B", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "27C", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "prov", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(8)", "expl"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(ab)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "35A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_773_defs : List String :=
  ["Authority", "bulk-power consumer", "captive generating plant", "Chairman", "consolidated accounts", "consumer", "consumer category", "distribution", "distribution company", "distribution facilities", "distribution voltage", "electric power", "electric power service", "electric power supplier", "electric power trader", "generation", "generation company", "generation facility", "inter-connection service", "KESC", "licence", "licensee", "market operator", "member", "minimum transmission voltage", "national electricity policy", "national electricity plan", "national grid company", "PEDO", "person", "prescribed", "provincial grid company", "public sector project", "regulations", "renewable electricity", "service territory", "specified", "system operator", "transmission", "transmission facilities", "uniform tariff applicant", "uniform tariff application", "WAPDA"]
def instr_773_internalRefs : List (String × String × Nat) :=
  [("body:1", "23A", 42), ("body:1", "23B", 43), ("body:1", "23G", 48), ("body:1", "23H", 49), ("body:2", "3", 2), ("body:2", "14A", 28), ("body:2", "14A", 28), ("body:2", "17", 33), ("body:2", "18A", 35), ("body:2", "20", 38), ("body:8A", "42", 73), ("body:12", "11", 13), ("body:12G", "11", 13), ("body:14D", "23E", 46), ("body:19", "17", 33), ("body:22", "21", 39), ("body:23F", "44", 75), ("body:27A", "27B", 56), ("body:27A", "28", 58), ("body:27A", "27B", 56), ("body:28", "27B", 56), ("body:35A", "38", 69), ("body:35A", "39", 70), ("body:35A", "27B", 56), ("body:35A", "27B", 56), ("body:40", "11", 13), ("body:51", "31", 61)]
def instr_773_externalRefs : List (String × String × Nat) :=
  [("body:1", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Pakhtunkhwa Energy Development Organization Act, 1993", 962), ("body:2", "ACT-XXXI-1958", 671), ("body:9", "ACT-XLV-1860", 652), ("body:10", "ACT-LXXI-1973", 102), ("body:12I", "ACT-V-1908", 108), ("body:14B", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23A", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23E", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:23G", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:24", "Companies Ordinance, 1984", 962), ("body:38", "ACT-IX-1910", 198), ("body:40", "ACT-V-1908", 108), ("body:49", "ACT-V-1898", 109), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018", 962), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2021", 962)]
def instr_773_defRefs : List (String × String × Nat) :=
  []
def instr_773 : Instr :=
  { code := "ACT-XL-1997",
    title := "Regulation of Generation Transmission and Distribution of Electric Power Act, 1997",
    year := 1997,
    sections := instr_773_sections,
    defs := instr_773_defs,
    internalRefs := instr_773_internalRefs,
    externalRefs := instr_773_externalRefs,
    defRefs := instr_773_defRefs }
theorem instr_773_internal : internalFaults instr_773 = [] := by decide +kernel
theorem instr_773_omitted : omittedRefFaults instr_773 = [] := by decide +kernel
theorem instr_773_external : externalFaults statuteIndex instr_773 = [("body:1", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:2", "Companies Act, 1913"), ("body:2", "Pakhtunkhwa Energy Development Organization Act, 1993"), ("body:14B", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23A", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23E", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:23G", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:24", "Companies Ordinance, 1984"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:50", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2018"), ("body:51", "Transmission and Distribution of Electric Power (Amendment) Act, 2021")] := by decide +kernel
theorem instr_773_defrefs : defRefFaults instr_773 = [] := by decide +kernel

-- ACT-XXIV-1948: Regulation of Mines and Oil Fields and Mineral Development (Federal Control) Act, 1948
def instr_774_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "3B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["def:appropriate Government"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["ss:(7)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] }]
def instr_774_defs : List String :=
  ["appropriate Government"]
def instr_774_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3B", "3A", 3), ("sch1:1", "2", 9)]
def instr_774_externalRefs : List (String × String × Nat) :=
  [("sch1:1", "Income-tax Ordinance, 1979", 962), ("sch1:2", "Income Tax Ordinance, 1979", 962), ("sch1:3", "Income Tax Ordinance, 1979", 962), ("sch1:15", "Income Tax Ordinance 1979", 962)]
def instr_774_defRefs : List (String × String × Nat) :=
  []
def instr_774 : Instr :=
  { code := "ACT-XXIV-1948",
    title := "Regulation of Mines and Oil Fields and Mineral Development (Federal Control) Act, 1948",
    year := 1948,
    sections := instr_774_sections,
    defs := instr_774_defs,
    internalRefs := instr_774_internalRefs,
    externalRefs := instr_774_externalRefs,
    defRefs := instr_774_defRefs }
theorem instr_774_internal : internalFaults instr_774 = [] := by decide +kernel
theorem instr_774_omitted : omittedRefFaults instr_774 = [] := by decide +kernel
theorem instr_774_external : externalFaults statuteIndex instr_774 = [("sch1:1", "Income-tax Ordinance, 1979"), ("sch1:2", "Income Tax Ordinance, 1979"), ("sch1:3", "Income Tax Ordinance, 1979"), ("sch1:15", "Income Tax Ordinance 1979")] := by decide +kernel
theorem instr_774_defrefs : defRefFaults instr_774 = [] := by decide +kernel

-- ACT-I-1880: Religious Societies Act, 1880
def instr_775_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_775_defs : List String :=
  []
def instr_775_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3", "2", 1), ("body:8", "6", 5), ("body:8", "7", 6)]
def instr_775_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XVI-1908", 770)]
def instr_775_defRefs : List (String × String × Nat) :=
  []
def instr_775 : Instr :=
  { code := "ACT-I-1880",
    title := "Religious Societies Act, 1880",
    year := 1880,
    sections := instr_775_sections,
    defs := instr_775_defs,
    internalRefs := instr_775_internalRefs,
    externalRefs := instr_775_externalRefs,
    defRefs := instr_775_defRefs }
theorem instr_775_internal : internalFaults instr_775 = [] := by decide +kernel
theorem instr_775_omitted : omittedRefFaults instr_775 = [] := by decide +kernel
theorem instr_775_external : externalFaults statuteIndex instr_775 = [] := by decide +kernel
theorem instr_775_defrefs : defRefFaults instr_775 = [] := by decide +kernel

-- ACT-ILL-2010: Removal from Service (Special Powers) (Repeal) Act, 2010
def instr_776_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_776_defs : List String :=
  []
def instr_776_internalRefs : List (String × String × Nat) :=
  []
def instr_776_externalRefs : List (String × String × Nat) :=
  [("body:2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("body:2", "ACT-LXXI-1973", 102)]
def instr_776_defRefs : List (String × String × Nat) :=
  []
def instr_776 : Instr :=
  { code := "ACT-ILL-2010",
    title := "Removal from Service (Special Powers) (Repeal) Act, 2010",
    year := 2010,
    sections := instr_776_sections,
    defs := instr_776_defs,
    internalRefs := instr_776_internalRefs,
    externalRefs := instr_776_externalRefs,
    defRefs := instr_776_defRefs }
theorem instr_776_internal : internalFaults instr_776 = [] := by decide +kernel
theorem instr_776_omitted : omittedRefFaults instr_776 = [] := by decide +kernel
theorem instr_776_external : externalFaults statuteIndex instr_776 = [("body:2", "Removal from Service (Special Powers) Ordinance, 2000")] := by decide +kernel
theorem instr_776_defrefs : defRefFaults instr_776 = [] := by decide +kernel

-- ACT-LXIII-1973: Removal of Accused Persons Act, 1973
def instr_777_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_777_defs : List String :=
  []
def instr_777_internalRefs : List (String × String × Nat) :=
  []
def instr_777_externalRefs : List (String × String × Nat) :=
  []
def instr_777_defRefs : List (String × String × Nat) :=
  []
def instr_777 : Instr :=
  { code := "ACT-LXIII-1973",
    title := "Removal of Accused Persons Act, 1973",
    year := 1973,
    sections := instr_777_sections,
    defs := instr_777_defs,
    internalRefs := instr_777_internalRefs,
    externalRefs := instr_777_externalRefs,
    defRefs := instr_777_defRefs }
theorem instr_777_internal : internalFaults instr_777 = [] := by decide +kernel
theorem instr_777_omitted : omittedRefFaults instr_777 = [] := by decide +kernel
theorem instr_777_external : externalFaults statuteIndex instr_777 = [] := by decide +kernel
theorem instr_777_defrefs : defRefFaults instr_777 = [] := by decide +kernel

-- ACT-XL-1976: Representation Of People Act, 1976
def instr_778_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Sardar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_778_defs : List String :=
  ["Sardar"]
def instr_778_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_778_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 109), ("body:6", "(Abolition) Ordinance, 1976", 962)]
def instr_778_defRefs : List (String × String × Nat) :=
  []
def instr_778 : Instr :=
  { code := "ACT-XL-1976",
    title := "Representation Of People Act, 1976",
    year := 1976,
    sections := instr_778_sections,
    defs := instr_778_defs,
    internalRefs := instr_778_internalRefs,
    externalRefs := instr_778_externalRefs,
    defRefs := instr_778_defRefs }
theorem instr_778_internal : internalFaults instr_778 = [] := by decide +kernel
theorem instr_778_omitted : omittedRefFaults instr_778 = [] := by decide +kernel
theorem instr_778_external : externalFaults statuteIndex instr_778 = [("body:6", "(Abolition) Ordinance, 1976")] := by decide +kernel
theorem instr_778_defrefs : defRefFaults instr_778 = [] := by decide +kernel

-- ORD-II-1969: Requisitioned Land (Continuance of Powers) Ordinance, 1969
def instr_779_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:appropriate Government", "def:requisitioned land"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_779_defs : List String :=
  ["appropriate Government", "requisitioned land"]
def instr_779_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "5", 4), ("body:7", "3", 2), ("body:7", "6", 5)]
def instr_779_externalRefs : List (String × String × Nat) :=
  [("body:1", "Defence of Pakistan Ordinance, 1965", 962), ("body:1", "the Constitution", 962), ("body:2", "Defence of Pakistan Ordinance, 1965", 962), ("body:3", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "ACT-I-1894", 409), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "ACT-I-1894", 409), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:7", "ACT-XLV-1860", 652), ("body:10", "Defence of Pakistan Ordinance, 1965", 962)]
def instr_779_defRefs : List (String × String × Nat) :=
  []
def instr_779 : Instr :=
  { code := "ORD-II-1969",
    title := "Requisitioned Land (Continuance of Powers) Ordinance, 1969",
    year := 1969,
    sections := instr_779_sections,
    defs := instr_779_defs,
    internalRefs := instr_779_internalRefs,
    externalRefs := instr_779_externalRefs,
    defRefs := instr_779_defRefs }
theorem instr_779_internal : internalFaults instr_779 = [] := by decide +kernel
theorem instr_779_omitted : omittedRefFaults instr_779 = [] := by decide +kernel
theorem instr_779_external : externalFaults statuteIndex instr_779 = [("body:1", "Defence of Pakistan Ordinance, 1965"), ("body:1", "the Constitution"), ("body:2", "Defence of Pakistan Ordinance, 1965"), ("body:3", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:10", "Defence of Pakistan Ordinance, 1965")] := by decide +kernel
theorem instr_779_defrefs : defRefFaults instr_779 = [] := by decide +kernel

-- ORD-XXXIII-1977: Requisitioned Land (Continuanceof Powers) Ordinance, 1977
def instr_780_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:requisitioned land"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_780_defs : List String :=
  ["requisitioned land"]
def instr_780_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:6", "5", 4)]
def instr_780_externalRefs : List (String × String × Nat) :=
  [("body:2", "Defence of Pakistan Ordinance, 1971", 962), ("body:3", "Defence of Pakistan Ordinance, 1971", 962), ("body:6", "ACT-XLV-1860", 652), ("body:9", "Defence of Pakistan Ordinance, 1971", 962)]
def instr_780_defRefs : List (String × String × Nat) :=
  []
def instr_780 : Instr :=
  { code := "ORD-XXXIII-1977",
    title := "Requisitioned Land (Continuanceof Powers) Ordinance, 1977",
    year := 1977,
    sections := instr_780_sections,
    defs := instr_780_defs,
    internalRefs := instr_780_internalRefs,
    externalRefs := instr_780_externalRefs,
    defRefs := instr_780_defRefs }
theorem instr_780_internal : internalFaults instr_780 = [] := by decide +kernel
theorem instr_780_omitted : omittedRefFaults instr_780 = [] := by decide +kernel
theorem instr_780_external : externalFaults statuteIndex instr_780 = [("body:2", "Defence of Pakistan Ordinance, 1971"), ("body:3", "Defence of Pakistan Ordinance, 1971"), ("body:9", "Defence of Pakistan Ordinance, 1971")] := by decide +kernel
theorem instr_780_defrefs : defRefFaults instr_780 = [] := by decide +kernel

-- ORD-XXI-1965: Reservists (Reinstatement in Civil Employment) Ordinance, 1965
def instr_781_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:employer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(4A)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_781_defs : List String :=
  ["employer"]
def instr_781_internalRefs : List (String × String × Nat) :=
  []
def instr_781_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLVII-1950", 573), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "ORD-XXXV-1961", 646), ("body:3", "ACT-V-1898", 109)]
def instr_781_defRefs : List (String × String × Nat) :=
  []
def instr_781 : Instr :=
  { code := "ORD-XXI-1965",
    title := "Reservists (Reinstatement in Civil Employment) Ordinance, 1965",
    year := 1965,
    sections := instr_781_sections,
    defs := instr_781_defs,
    internalRefs := instr_781_internalRefs,
    externalRefs := instr_781_externalRefs,
    defRefs := instr_781_defRefs }
theorem instr_781_internal : internalFaults instr_781 = [] := by decide +kernel
theorem instr_781_omitted : omittedRefFaults instr_781 = [] := by decide +kernel
theorem instr_781_external : externalFaults statuteIndex instr_781 = [] := by decide +kernel
theorem instr_781_defrefs : defRefFaults instr_781 = [] := by decide +kernel

-- ACT-I-1890: Revenue Recovery Act, 1890
def instr_782_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)", "ss:(3)", "def:Collector", "def:defaulter"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] }]
def instr_782_defs : List String :=
  ["Collector", "defaulter"]
def instr_782_internalRefs : List (String × String × Nat) :=
  []
def instr_782_externalRefs : List (String × String × Nat) :=
  []
def instr_782_defRefs : List (String × String × Nat) :=
  []
def instr_782 : Instr :=
  { code := "ACT-I-1890",
    title := "Revenue Recovery Act, 1890",
    year := 1890,
    sections := instr_782_sections,
    defs := instr_782_defs,
    internalRefs := instr_782_internalRefs,
    externalRefs := instr_782_externalRefs,
    defRefs := instr_782_defRefs }
theorem instr_782_internal : internalFaults instr_782 = [] := by decide +kernel
theorem instr_782_omitted : omittedRefFaults instr_782 = [] := by decide +kernel
theorem instr_782_external : externalFaults statuteIndex instr_782 = [] := by decide +kernel
theorem instr_782_defrefs : defRefFaults instr_782 = [] := by decide +kernel

-- ACT-VIII-1992: Revocation of Privileges Act, 1992
def instr_783_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_783_defs : List String :=
  []
def instr_783_internalRefs : List (String × String × Nat) :=
  []
def instr_783_externalRefs : List (String × String × Nat) :=
  []
def instr_783_defRefs : List (String × String × Nat) :=
  []
def instr_783 : Instr :=
  { code := "ACT-VIII-1992",
    title := "Revocation of Privileges Act, 1992",
    year := 1992,
    sections := instr_783_sections,
    defs := instr_783_defs,
    internalRefs := instr_783_internalRefs,
    externalRefs := instr_783_externalRefs,
    defRefs := instr_783_defRefs }
theorem instr_783_internal : internalFaults instr_783 = [] := by decide +kernel
theorem instr_783_omitted : omittedRefFaults instr_783 = [] := by decide +kernel
theorem instr_783_external : externalFaults statuteIndex instr_783 = [] := by decide +kernel
theorem instr_783_defrefs : defRefFaults instr_783 = [] := by decide +kernel

-- ORD-XXX-1977: Rice Milling Control and Development (Repeal) Ordinance, 1977
def instr_784_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:repealed Act"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_784_defs : List String :=
  ["repealed Act"]
def instr_784_internalRefs : List (String × String × Nat) :=
  [("body:6", "8", 7), ("body:9", "3", 2), ("body:12", "5", 4)]
def instr_784_externalRefs : List (String × String × Nat) :=
  [("body:2", "Rice Milling Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 431), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:15", "Rice Milling Control and Development Act, 1976", 962)]
def instr_784_defRefs : List (String × String × Nat) :=
  []
def instr_784 : Instr :=
  { code := "ORD-XXX-1977",
    title := "Rice Milling Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_784_sections,
    defs := instr_784_defs,
    internalRefs := instr_784_internalRefs,
    externalRefs := instr_784_externalRefs,
    defRefs := instr_784_defRefs }
theorem instr_784_internal : internalFaults instr_784 = [] := by decide +kernel
theorem instr_784_omitted : omittedRefFaults instr_784 = [] := by decide +kernel
theorem instr_784_external : externalFaults statuteIndex instr_784 = [("body:2", "Rice Milling Control and Development Act, 1976"), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:15", "Rice Milling Control and Development Act, 1976")] := by decide +kernel
theorem instr_784_defrefs : defRefFaults instr_784 = [] := by decide +kernel

-- ACT-XXXIV-2017: Right of Access to Information Act, 2017
def instr_785_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "scl:(ix)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(x)", "cl:(xi)", "cl:(xii)", "def:appeal", "def:applicant", "def:designated official", "def:Information Commission", "def:information", "def:national security", "def:prescribed", "def:principal officer", "def:public body", "def:record", "def:request", "def:right of access to information"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "expl", "cl:(b)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(vi)", "cl:(k)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_785_defs : List String :=
  ["appeal", "applicant", "designated official", "Information Commission", "information", "national security", "prescribed", "principal officer", "public body", "record", "request", "right of access to information"]
def instr_785_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:2", "9", 8), ("body:2", "6", 5), ("body:6", "7", 6), ("body:7", "6", 5), ("body:8", "5", 4), ("body:13", "10", 9), ("body:13", "7", 6), ("body:13", "16", 15), ("body:16", "16", 15), ("body:17", "18", 17), ("body:19", "5", 4), ("body:20", "6", 5), ("body:27", "26", 25)]
def instr_785_externalRefs : List (String × String × Nat) :=
  [("body:24", "ORD-XLV-1977", 257), ("body:29", "Freedom of Information Ordinance, 2002", 962)]
def instr_785_defRefs : List (String × String × Nat) :=
  []
def instr_785 : Instr :=
  { code := "ACT-XXXIV-2017",
    title := "Right of Access to Information Act, 2017",
    year := 2017,
    sections := instr_785_sections,
    defs := instr_785_defs,
    internalRefs := instr_785_internalRefs,
    externalRefs := instr_785_externalRefs,
    defRefs := instr_785_defRefs }
theorem instr_785_internal : internalFaults instr_785 = [] := by decide +kernel
theorem instr_785_omitted : omittedRefFaults instr_785 = [] := by decide +kernel
theorem instr_785_external : externalFaults statuteIndex instr_785 = [("body:29", "Freedom of Information Ordinance, 2002")] := by decide +kernel
theorem instr_785_defrefs : defRefFaults instr_785 = [] := by decide +kernel

-- ACT-XXIV-2012: Right to Free and Compulsory Education Act, 2012
def instr_786_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "scl:(iii)", "cl:(l)", "cl:(m)", "def:Appropriate Government", "def:capitation fee", "def:child", "def:disadvantaged child", "def:education", "def:Education Advisory Council", "def:free education", "def:notification", "def:parent", "def:prescribed", "def:School", "def:screening procedure", "def:special education"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] }]
def instr_786_defs : List String :=
  ["Appropriate Government", "capitation fee", "child", "disadvantaged child", "education", "Education Advisory Council", "free education", "notification", "parent", "prescribed", "School", "screening procedure", "special education"]
def instr_786_internalRefs : List (String × String × Nat) :=
  [("body:10", "2", 1), ("body:10", "2", 1), ("body:16", "2", 1)]
def instr_786_externalRefs : List (String × String × Nat) :=
  [("body:28", "Islamabad Capital Territory Compulsory Primary Education Ordinance, 2002", 962)]
def instr_786_defRefs : List (String × String × Nat) :=
  []
def instr_786 : Instr :=
  { code := "ACT-XXIV-2012",
    title := "Right to Free and Compulsory Education Act, 2012",
    year := 2012,
    sections := instr_786_sections,
    defs := instr_786_defs,
    internalRefs := instr_786_internalRefs,
    externalRefs := instr_786_externalRefs,
    defRefs := instr_786_defRefs }
theorem instr_786_internal : internalFaults instr_786 = [] := by decide +kernel
theorem instr_786_omitted : omittedRefFaults instr_786 = [] := by decide +kernel
theorem instr_786_external : externalFaults statuteIndex instr_786 = [("body:28", "Islamabad Capital Territory Compulsory Primary Education Ordinance, 2002")] := by decide +kernel
theorem instr_786_defrefs : defRefFaults instr_786 = [] := by decide +kernel

-- ORD-III-1947: Riot and Civil Commotion Risks Insurance Ordinance, 1947
def instr_787_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(5)", "def:factory", "def:factory buildings", "def:the Fund", "def:Riot and Civil Commotion Risks", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] }]
def instr_787_defs : List String :=
  ["factory", "factory buildings", "the Fund", "Riot and Civil Commotion Risks", "prescribed"]
def instr_787_internalRefs : List (String × String × Nat) :=
  [("body:11", "15", 14), ("body:13", "3", 2), ("body:13", "7", 6), ("body:15", "8", 7), ("body:17", "6", 5), ("body:17", "7", 6), ("body:17", "9", 8), ("body:17", "11", 10)]
def instr_787_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240), ("body:11", "ACT-V-1898", 109)]
def instr_787_defRefs : List (String × String × Nat) :=
  []
def instr_787 : Instr :=
  { code := "ORD-III-1947",
    title := "Riot and Civil Commotion Risks Insurance Ordinance, 1947",
    year := 1947,
    sections := instr_787_sections,
    defs := instr_787_defs,
    internalRefs := instr_787_internalRefs,
    externalRefs := instr_787_externalRefs,
    defRefs := instr_787_defRefs }
theorem instr_787_internal : internalFaults instr_787 = [] := by decide +kernel
theorem instr_787_omitted : omittedRefFaults instr_787 = [("body:15", "8"), ("body:17", "6")] := by decide +kernel
theorem instr_787_external : externalFaults statuteIndex instr_787 = [] := by decide +kernel
theorem instr_787_defrefs : defRefFaults instr_787 = [] := by decide +kernel

-- ORD-LXXVI-2002: Riphah International University Ordinance, 2002
def instr_788_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:Academic Council", "def:Authority", "def:Board", "def:Chairman", "def:Chancellor", "def:Dean", "def:Faculty", "def:Head", "def:Patron", "def:Prescribed", "def:Registrar", "def:Rules", "def:teacher", "def:teaching department", "def:Trust", "def:University", "def:Vice Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_788_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chairman", "Chancellor", "Dean", "Faculty", "Head", "Patron", "Prescribed", "Registrar", "Rules", "teacher", "teaching department", "Trust", "University", "Vice Chancellor"]
def instr_788_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:26", "23", 22)]
def instr_788_externalRefs : List (String × String × Nat) :=
  []
def instr_788_defRefs : List (String × String × Nat) :=
  []
def instr_788 : Instr :=
  { code := "ORD-LXXVI-2002",
    title := "Riphah International University Ordinance, 2002",
    year := 2002,
    sections := instr_788_sections,
    defs := instr_788_defs,
    internalRefs := instr_788_internalRefs,
    externalRefs := instr_788_externalRefs,
    defRefs := instr_788_defRefs }
theorem instr_788_internal : internalFaults instr_788 = [] := by decide +kernel
theorem instr_788_omitted : omittedRefFaults instr_788 = [] := by decide +kernel
theorem instr_788_external : externalFaults statuteIndex instr_788 = [] := by decide +kernel
theorem instr_788_defrefs : defRefFaults instr_788 = [] := by decide +kernel

-- ORD-XXVIII-1961: Road Transport Workers Ordinance, 1961
def instr_789_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "def:day", "def:employer", "def:Government", "def:hours of work", "def:prescribed", "def:public place", "def:road transport service", "def:vehicle", "def:week", "def:worker", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_789_defs : List String :=
  ["day", "employer", "Government", "hours of work", "prescribed", "public place", "road transport service", "vehicle", "week", "worker", "year"]
def instr_789_internalRefs : List (String × String × Nat) :=
  [("body:4", "10", 12), ("body:4", "10", 12), ("body:11", "8", 10), ("body:11", "8", 10)]
def instr_789_externalRefs : List (String × String × Nat) :=
  [("body:3A", "Road Transport Workers (Amendment) Act, 1975", 962), ("body:6A", "Road Transport Workers (Amendment) Act, 1975", 962), ("body:7", "ORD-VI-1968", 336), ("body:7", "Road Transport Worwers (Amendment) Act, 1975", 962)]
def instr_789_defRefs : List (String × String × Nat) :=
  []
def instr_789 : Instr :=
  { code := "ORD-XXVIII-1961",
    title := "Road Transport Workers Ordinance, 1961",
    year := 1961,
    sections := instr_789_sections,
    defs := instr_789_defs,
    internalRefs := instr_789_internalRefs,
    externalRefs := instr_789_externalRefs,
    defRefs := instr_789_defRefs }
theorem instr_789_internal : internalFaults instr_789 = [] := by decide +kernel
theorem instr_789_omitted : omittedRefFaults instr_789 = [] := by decide +kernel
theorem instr_789_external : externalFaults statuteIndex instr_789 = [("body:3A", "Road Transport Workers (Amendment) Act, 1975"), ("body:6A", "Road Transport Workers (Amendment) Act, 1975"), ("body:7", "Road Transport Worwers (Amendment) Act, 1975")] := by decide +kernel
theorem instr_789_defrefs : defRefFaults instr_789 = [] := by decide +kernel

-- ACT-XXIV-1950-2: Royal Pakistan Navy (Extension of Service) Act, 1950
def instr_790_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov"] }]
def instr_790_defs : List String :=
  []
def instr_790_internalRefs : List (String × String × Nat) :=
  []
def instr_790_externalRefs : List (String × String × Nat) :=
  []
def instr_790_defRefs : List (String × String × Nat) :=
  []
def instr_790 : Instr :=
  { code := "ACT-XXIV-1950-2",
    title := "Royal Pakistan Navy (Extension of Service) Act, 1950",
    year := 1950,
    sections := instr_790_sections,
    defs := instr_790_defs,
    internalRefs := instr_790_internalRefs,
    externalRefs := instr_790_externalRefs,
    defRefs := instr_790_defRefs }
theorem instr_790_internal : internalFaults instr_790 = [] := by decide +kernel
theorem instr_790_omitted : omittedRefFaults instr_790 = [] := by decide +kernel
theorem instr_790_external : externalFaults statuteIndex instr_790 = [] := by decide +kernel
theorem instr_790_defrefs : defRefFaults instr_790 = [] := by decide +kernel

-- PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972: Rulers of Acceding States (Abolition of Privy Purses and Privileges) Order, 1972
def instr_791_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Acceding State", "def:Privy purse", "def:Ruler"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] }]
def instr_791_defs : List String :=
  ["Acceding State", "Privy purse", "Ruler"]
def instr_791_internalRefs : List (String × String × Nat) :=
  []
def instr_791_externalRefs : List (String × String × Nat) :=
  [("body:3", "Rulers (Recognition of Successors) Order, 1960", 962)]
def instr_791_defRefs : List (String × String × Nat) :=
  []
def instr_791 : Instr :=
  { code := "PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972",
    title := "Rulers of Acceding States (Abolition of Privy Purses and Privileges) Order, 1972",
    year := 1972,
    sections := instr_791_sections,
    defs := instr_791_defs,
    internalRefs := instr_791_internalRefs,
    externalRefs := instr_791_externalRefs,
    defRefs := instr_791_defRefs }
theorem instr_791_internal : internalFaults instr_791 = [] := by decide +kernel
theorem instr_791_omitted : omittedRefFaults instr_791 = [] := by decide +kernel
theorem instr_791_external : externalFaults statuteIndex instr_791 = [("body:3", "Rulers (Recognition of Successors) Order, 1960")] := by decide +kernel
theorem instr_791_defrefs : defRefFaults instr_791 = [] := by decide +kernel

-- ACT-XXIV-1937: Rules and Regulations Continuance Act, 1937
def instr_792_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_792_defs : List String :=
  []
def instr_792_internalRefs : List (String × String × Nat) :=
  []
def instr_792_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1910", 198), ("body:2", "Boilers Act, 1923", 962), ("body:2", "Governor General in Council by the Indian Electricity (Amendment) Act, 1937", 962), ("body:2", "Indian Boilers (Amendment) Act, 1937", 962)]
def instr_792_defRefs : List (String × String × Nat) :=
  []
def instr_792 : Instr :=
  { code := "ACT-XXIV-1937",
    title := "Rules and Regulations Continuance Act, 1937",
    year := 1937,
    sections := instr_792_sections,
    defs := instr_792_defs,
    internalRefs := instr_792_internalRefs,
    externalRefs := instr_792_externalRefs,
    defRefs := instr_792_defRefs }
theorem instr_792_internal : internalFaults instr_792 = [] := by decide +kernel
theorem instr_792_omitted : omittedRefFaults instr_792 = [] := by decide +kernel
theorem instr_792_external : externalFaults statuteIndex instr_792 = [("body:2", "Boilers Act, 1923"), ("body:2", "Governor General in Council by the Indian Electricity (Amendment) Act, 1937"), ("body:2", "Indian Boilers (Amendment) Act, 1937")] := by decide +kernel
theorem instr_792_defrefs : defRefFaults instr_792 = [] := by decide +kernel

-- PK-UNDATED-RULES-OF-BUSINESS: Rules of Business
def instr_793_sections_0 : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "ss:(2)", "def:Assembly", "def:Attached Department", "def:business", "def:Cabinet", "def:case", "def:Division", "def:Federal Secretariat", "def:Gazette", "def:Government", "def:Leader of the House", "def:Local administration", "def:Member", "def:Minister", "def:Ministry", "def:Provincial Government", "def:Schedule", "def:Secretary", "def:Section", "def:Subordinate Office"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "ss:(2)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(10)", "ss:(11)", "ss:(11A)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1A)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15A", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "scl:(ii)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(5A)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42A", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "50A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "6A", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "19A", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] },
   { ctx := "sch1", label := "25A", omitted := false, subs := [] },
   { ctx := "sch1", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "28", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "32", omitted := false, subs := [] },
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "48", omitted := false, subs := [] },
   { ctx := "sch2", label := "49", omitted := false, subs := [] },
   { ctx := "sch2", label := "50", omitted := false, subs := [] },
   { ctx := "sch2", label := "51", omitted := false, subs := [] },
   { ctx := "sch2", label := "52", omitted := false, subs := [] },
   { ctx := "sch2", label := "53", omitted := false, subs := [] },
   { ctx := "sch2", label := "54", omitted := false, subs := [] },
   { ctx := "sch2", label := "55", omitted := false, subs := [] },
   { ctx := "sch2", label := "56", omitted := false, subs := [] },
   { ctx := "sch2", label := "57", omitted := false, subs := [] },
   { ctx := "sch2", label := "58", omitted := false, subs := [] },
   { ctx := "sch2", label := "59", omitted := false, subs := [] },
   { ctx := "sch2", label := "60", omitted := false, subs := [] },
   { ctx := "sch2", label := "61", omitted := false, subs := [] },
   { ctx := "sch2", label := "62", omitted := false, subs := [] },
   { ctx := "sch2", label := "63", omitted := false, subs := [] },
   { ctx := "sch2", label := "64", omitted := false, subs := [] },
   { ctx := "sch2", label := "65", omitted := false, subs := [] },
   { ctx := "sch2", label := "66", omitted := false, subs := [] },
   { ctx := "sch2", label := "67", omitted := false, subs := [] },
   { ctx := "sch2", label := "68", omitted := false, subs := [] },
   { ctx := "sch2", label := "69", omitted := false, subs := [] },
   { ctx := "sch2", label := "70", omitted := false, subs := [] },
   { ctx := "sch2", label := "71", omitted := false, subs := [] },
   { ctx := "sch2", label := "72", omitted := false, subs := [] },
   { ctx := "sch2", label := "73", omitted := false, subs := [] },
   { ctx := "sch2", label := "74", omitted := false, subs := [] },
   { ctx := "sch2", label := "75", omitted := false, subs := [] },
   { ctx := "sch2", label := "76", omitted := false, subs := [] },
   { ctx := "sch2", label := "77", omitted := false, subs := [] },
   { ctx := "sch2", label := "78", omitted := false, subs := [] },
   { ctx := "sch2", label := "79", omitted := false, subs := [] },
   { ctx := "sch2", label := "80", omitted := false, subs := [] },
   { ctx := "sch2", label := "81", omitted := false, subs := [] },
   { ctx := "sch2", label := "82", omitted := false, subs := [] },
   { ctx := "sch2", label := "83", omitted := false, subs := [] },
   { ctx := "sch2", label := "84", omitted := false, subs := [] },
   { ctx := "sch2", label := "85", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch2", label := "86", omitted := false, subs := [] },
   { ctx := "sch2", label := "87", omitted := false, subs := [] },
   { ctx := "sch2", label := "88", omitted := false, subs := [] },
   { ctx := "sch2", label := "89", omitted := false, subs := [] },
   { ctx := "sch2", label := "90", omitted := false, subs := [] },
   { ctx := "sch2", label := "91", omitted := false, subs := [] },
   { ctx := "sch2", label := "92", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "93", omitted := false, subs := [] },
   { ctx := "sch2", label := "94", omitted := false, subs := [] },
   { ctx := "sch2", label := "95", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "25", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "29", omitted := false, subs := [] },
   { ctx := "sch2", label := "30", omitted := false, subs := [] },
   { ctx := "sch2", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := [] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "36", omitted := false, subs := [] },
   { ctx := "sch2", label := "37", omitted := false, subs := [] },
   { ctx := "sch2", label := "38", omitted := false, subs := [] },
   { ctx := "sch2", label := "39", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["scl:(i)", "cl:(ia)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch2", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "9", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "31", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "8A", omitted := false, subs := [] },
   { ctx := "sch2", label := "8B", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := [] },
   { ctx := "sch2", label := "29", omitted := false, subs := [] },
   { ctx := "sch2", label := "30", omitted := false, subs := [] },
   { ctx := "sch2", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "14A", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)"] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "31", omitted := false, subs := [] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "17A", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch2", label := "44", omitted := false, subs := [] },
   { ctx := "sch2", label := "45", omitted := false, subs := [] },
   { ctx := "sch2", label := "46", omitted := false, subs := [] },
   { ctx := "sch2", label := "47", omitted := false, subs := [] },
   { ctx := "sch2", label := "48", omitted := false, subs := [] },
   { ctx := "sch2", label := "49", omitted := false, subs := [] },
   { ctx := "sch2", label := "50", omitted := false, subs := [] },
   { ctx := "sch2", label := "51", omitted := false, subs := [] },
   { ctx := "sch2", label := "52", omitted := false, subs := [] },
   { ctx := "sch2", label := "53", omitted := false, subs := [] },
   { ctx := "sch2", label := "54", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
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
   { ctx := "sch2", label := "48", omitted := false, subs := [] },
   { ctx := "sch2", label := "49", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "21A", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "17", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "18", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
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
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch2", label := "29", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "30", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "31", omitted := false, subs := [] },
   { ctx := "sch2", label := "31AA", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "31B", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "36", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] }]
def instr_793_sections_1 : List Section :=
  [{ ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "40", omitted := false, subs := [] },
   { ctx := "sch2", label := "41", omitted := false, subs := [] },
   { ctx := "sch2", label := "42", omitted := false, subs := [] },
   { ctx := "sch2", label := "36A", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "37", omitted := false, subs := [] },
   { ctx := "sch2", label := "38", omitted := false, subs := [] },
   { ctx := "sch2", label := "39", omitted := false, subs := [] },
   { ctx := "sch2", label := "40", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := [] },
   { ctx := "sch4", label := "2", omitted := false, subs := [] },
   { ctx := "sch4", label := "3", omitted := false, subs := [] },
   { ctx := "sch4", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch4", label := "5", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := [] },
   { ctx := "sch4", label := "1A", omitted := false, subs := [] },
   { ctx := "sch4", label := "1B", omitted := false, subs := [] },
   { ctx := "sch4", label := "1C", omitted := false, subs := [] },
   { ctx := "sch4", label := "2", omitted := false, subs := [] },
   { ctx := "sch4", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "sch4", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "sch4", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "6", omitted := false, subs := [] },
   { ctx := "sch4", label := "7", omitted := false, subs := [] },
   { ctx := "sch4", label := "8", omitted := false, subs := [] },
   { ctx := "sch4", label := "9", omitted := false, subs := [] },
   { ctx := "sch4", label := "10", omitted := false, subs := [] },
   { ctx := "sch4", label := "10A", omitted := false, subs := [] },
   { ctx := "sch4", label := "11", omitted := false, subs := [] },
   { ctx := "sch4", label := "12", omitted := false, subs := [] },
   { ctx := "sch4", label := "13", omitted := false, subs := [] },
   { ctx := "sch4", label := "13A", omitted := false, subs := [] },
   { ctx := "sch4", label := "13B", omitted := false, subs := [] },
   { ctx := "sch4", label := "14", omitted := false, subs := [] },
   { ctx := "sch4", label := "15", omitted := false, subs := [] },
   { ctx := "sch4", label := "16", omitted := false, subs := [] },
   { ctx := "sch4", label := "17", omitted := false, subs := [] },
   { ctx := "sch4", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch4", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "20", omitted := false, subs := [] },
   { ctx := "sch4", label := "21", omitted := false, subs := [] },
   { ctx := "sch4", label := "22", omitted := false, subs := [] },
   { ctx := "sch4", label := "23", omitted := false, subs := [] },
   { ctx := "sch4", label := "24", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := [] },
   { ctx := "sch4", label := "2", omitted := false, subs := [] },
   { ctx := "sch4", label := "2A", omitted := false, subs := [] },
   { ctx := "sch4", label := "2B", omitted := false, subs := [] },
   { ctx := "sch4", label := "2C", omitted := false, subs := [] },
   { ctx := "sch4", label := "2D", omitted := false, subs := [] },
   { ctx := "sch4", label := "2E", omitted := false, subs := [] },
   { ctx := "sch4", label := "3", omitted := false, subs := [] },
   { ctx := "sch4", label := "4", omitted := false, subs := [] },
   { ctx := "sch4", label := "5", omitted := false, subs := [] },
   { ctx := "sch4", label := "6", omitted := false, subs := [] },
   { ctx := "sch4", label := "7", omitted := false, subs := [] },
   { ctx := "sch4", label := "8", omitted := false, subs := [] },
   { ctx := "sch4", label := "9", omitted := false, subs := [] },
   { ctx := "sch4", label := "10", omitted := false, subs := [] },
   { ctx := "sch4", label := "11", omitted := false, subs := [] },
   { ctx := "sch4", label := "11A", omitted := false, subs := [] },
   { ctx := "sch4", label := "12", omitted := false, subs := [] },
   { ctx := "sch4", label := "12A", omitted := false, subs := [] },
   { ctx := "sch4", label := "13", omitted := false, subs := [] },
   { ctx := "sch4", label := "14", omitted := false, subs := [] },
   { ctx := "sch4", label := "15", omitted := false, subs := [] },
   { ctx := "sch4", label := "15A", omitted := false, subs := [] },
   { ctx := "sch4", label := "15B", omitted := false, subs := [] },
   { ctx := "sch4", label := "15C", omitted := false, subs := [] },
   { ctx := "sch4", label := "16", omitted := false, subs := [] },
   { ctx := "sch4", label := "17", omitted := false, subs := [] },
   { ctx := "sch4", label := "18", omitted := false, subs := [] },
   { ctx := "sch4", label := "19", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch4", label := "20", omitted := false, subs := [] },
   { ctx := "sch4", label := "21", omitted := false, subs := [] },
   { ctx := "sch4", label := "22", omitted := false, subs := [] },
   { ctx := "sch4", label := "22A", omitted := false, subs := [] },
   { ctx := "sch4", label := "23", omitted := false, subs := [] },
   { ctx := "sch4", label := "24", omitted := false, subs := [] },
   { ctx := "sch4", label := "25", omitted := false, subs := [] },
   { ctx := "sch4", label := "26", omitted := false, subs := [] },
   { ctx := "sch4", label := "27", omitted := false, subs := [] },
   { ctx := "sch4", label := "27A", omitted := false, subs := [] },
   { ctx := "sch4", label := "28", omitted := false, subs := [] },
   { ctx := "sch4", label := "29", omitted := false, subs := [] },
   { ctx := "sch4", label := "30", omitted := false, subs := [] },
   { ctx := "sch4", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "32", omitted := false, subs := [] },
   { ctx := "sch4", label := "33", omitted := false, subs := [] },
   { ctx := "sch4", label := "34", omitted := false, subs := [] },
   { ctx := "sch4", label := "35", omitted := false, subs := [] },
   { ctx := "sch4", label := "36", omitted := false, subs := [] },
   { ctx := "sch4", label := "36A", omitted := false, subs := [] },
   { ctx := "sch4", label := "36B", omitted := false, subs := [] },
   { ctx := "sch4", label := "36C", omitted := false, subs := [] },
   { ctx := "sch4", label := "36D", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch4", label := "36E", omitted := false, subs := [] },
   { ctx := "sch4", label := "36F", omitted := false, subs := [] },
   { ctx := "sch4", label := "37", omitted := false, subs := [] },
   { ctx := "sch4", label := "38", omitted := false, subs := [] },
   { ctx := "sch4", label := "39", omitted := false, subs := [] },
   { ctx := "sch4", label := "40", omitted := false, subs := [] },
   { ctx := "sch4", label := "41", omitted := false, subs := [] },
   { ctx := "sch4", label := "42", omitted := false, subs := [] },
   { ctx := "sch4", label := "43", omitted := false, subs := [] },
   { ctx := "sch4", label := "44", omitted := false, subs := [] },
   { ctx := "sch4", label := "45", omitted := false, subs := [] },
   { ctx := "sch4", label := "46", omitted := false, subs := [] },
   { ctx := "sch4", label := "47", omitted := false, subs := [] },
   { ctx := "sch4", label := "48", omitted := false, subs := [] },
   { ctx := "sch4", label := "48A", omitted := false, subs := [] },
   { ctx := "sch4", label := "48B", omitted := false, subs := [] },
   { ctx := "sch4", label := "49", omitted := false, subs := [] },
   { ctx := "sch4", label := "50", omitted := false, subs := [] },
   { ctx := "sch4", label := "50A", omitted := false, subs := [] },
   { ctx := "sch4", label := "51", omitted := false, subs := [] },
   { ctx := "sch4", label := "52", omitted := false, subs := [] },
   { ctx := "sch4", label := "53", omitted := false, subs := [] },
   { ctx := "sch4", label := "54", omitted := false, subs := [] },
   { ctx := "sch4", label := "55", omitted := false, subs := [] },
   { ctx := "sch4", label := "56", omitted := false, subs := [] },
   { ctx := "sch4", label := "57", omitted := false, subs := [] },
   { ctx := "sch4", label := "58", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "58", omitted := false, subs := [] },
   { ctx := "sch7", label := "1", omitted := false, subs := [] },
   { ctx := "sch7", label := "2", omitted := false, subs := [] },
   { ctx := "sch7", label := "3", omitted := false, subs := [] },
   { ctx := "sch7", label := "4", omitted := false, subs := [] },
   { ctx := "sch7", label := "5", omitted := false, subs := [] },
   { ctx := "sch7", label := "6", omitted := false, subs := [] },
   { ctx := "sch7", label := "7", omitted := false, subs := [] },
   { ctx := "sch7", label := "8", omitted := false, subs := [] },
   { ctx := "sch7", label := "9", omitted := false, subs := [] },
   { ctx := "sch7", label := "10", omitted := false, subs := [] },
   { ctx := "sch7", label := "11", omitted := false, subs := [] },
   { ctx := "sch7", label := "12", omitted := false, subs := [] },
   { ctx := "sch7", label := "13", omitted := false, subs := [] },
   { ctx := "sch7", label := "14", omitted := false, subs := [] },
   { ctx := "sch7", label := "15", omitted := false, subs := [] },
   { ctx := "sch7", label := "16", omitted := false, subs := [] },
   { ctx := "sch7", label := "17", omitted := false, subs := [] },
   { ctx := "sch7", label := "17A", omitted := false, subs := [] },
   { ctx := "sch7", label := "17B", omitted := false, subs := [] },
   { ctx := "sch7", label := "18", omitted := false, subs := [] },
   { ctx := "sch7", label := "19", omitted := false, subs := [] },
   { ctx := "sch7", label := "20", omitted := false, subs := [] },
   { ctx := "sch7", label := "21", omitted := false, subs := [] }]
def instr_793_sections : List Section :=
  instr_793_sections_0 ++ (instr_793_sections_1)
def instr_793_defs : List String :=
  ["Assembly", "Attached Department", "business", "Cabinet", "case", "Division", "Federal Secretariat", "Gazette", "Government", "Leader of the House", "Local administration", "Member", "Minister", "Ministry", "Provincial Government", "Schedule", "Secretary", "Section", "Subordinate Office"]
def instr_793_internalRefs : List (String × String × Nat) :=
  []
def instr_793_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:5", "ACT-V-2019-2", 743), ("body:15A", "the Constitution", 962), ("body:15A", "the Constitution", 962), ("body:28", "the Constitution", 962), ("body:42A", "the Constitution", 962), ("body:55", "Freedom of Information Ordinance, 2002", 962), ("sch2:81", "ACT-IX-2017", 598), ("sch2:92", "ACT-LIII-2023", 487), ("sch2:92", "ACT-XXX-2022", 350), ("sch2:27", "ACT-LVI-2023", 865), ("sch2:5", "ACT-LXI-1973", 511), ("sch2:31", "ACT-XV-2023", 538), ("sch2:31", "ACT-XLV-2023", 580), ("sch2:31", "ACT-XLIX-2023", 592), ("sch2:31", "ACT-L-2023", 579), ("sch2:31", "ACT-LII-2023", 524), ("sch2:10", "ACT-II-1969", 247), ("sch2:11", "ACT-LXX-1973", 805), ("sch2:13", "ACT-LXXI-1973", 102), ("sch2:34", "Arts and Technology Act, 2022", 962), ("sch2:34", "ACT-XV-2022", 527), ("sch2:34", "ACT-XXIV-2022", 193), ("sch2:34", "ACT-XXXIV-2022", 818), ("sch2:34", "ACT-XI-2023", 612), ("sch2:34", "ACT-XIII-2023", 349), ("sch2:34", "ACT-XXII-2023", 624), ("sch2:34", "Miranshah Act, 2023", 962), ("sch2:34", "ACT-XXVII-2023", 396), ("sch2:34", "ACT-XXX-2023", 869), ("sch2:34", "ACT-XXXI-2023", 451), ("sch2:13", "(Continuance of Control) Act, 1947", 962), ("sch2:26", "Administration of Economic Reforms Order, 1978", 962), ("sch2:31", "ACT-XXII-2022", 237), ("sch2:31", "ACT-XXXV-2022", 277), ("sch2:31", "ACT-VII-2023", 836), ("sch2:31", "ACT-XLVIII-2023", 661), ("sch2:16", "Delivery System Act, 2004", 962), ("sch2:6", "ORD-LIV-1965", 250), ("sch2:14", "Women Act, 2012", 962), ("sch2:15", "ACT-XVI-2012", 497), ("sch2:8", "ACT-VI-1908", 232), ("sch2:8", "ACT-XXX-1934", 682), ("sch2:14", "ORD-XXVI-1979", 170), ("sch2:15", "Economic Reforms (Protection of Industries) Regulation, 1972", 962), ("sch2:19", "ACT-XLIII-2023", 610), ("sch2:1", "Telegraph Act, 1885", 962), ("sch2:7", "ORD-XI-1971", 552), ("sch2:13", "ACT-XXXII-1973", 590), ("sch2:13", "Associated Press of Pakistan (Taking Over) Ordinance, 1961", 962), ("sch2:18", "Administration of the Newspapers Employees (Conditions of Service) Act, 1973", 962), ("sch2:34", "ACT-XXIII-2021", 731), ("sch2:34", "ACT-XL-2022", 4), ("sch2:12", "ACT-XVII-2022", 514), ("sch2:32", "ACT-VIII-1975", 251), ("sch2:34", "ORD-XVIII-1999", 484), ("sch2:43", "ACT-X-2015", 370), ("sch2:43", "ACT-XXV-2022", 367), ("sch2:43", "ACT-XXVIII-2022", 862), ("sch2:43", "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023", 962), ("sch2:43", "ACT-XXVIII-2023", 157), ("sch2:43", "ACT-LXV-2023", 255)]
def instr_793_externalRefs_1 : List (String × String × Nat) :=
  [("sch2:43", "ACT-XL-2016", 708), ("sch2:43", "ACT-XXXVII-2024", 509), ("sch2:36", "ORD-XVI-1962", 827), ("sch2:48", "ACT-LI-2023", 302), ("sch2:6", "the Constitution", 962), ("sch2:19", "ACT-XXXV-1973", 423), ("sch2:21", "Law and Justice Commission Ordinance, 1979", 962), ("sch2:22", "ACT-XXVIII-1997", 252), ("sch2:24", "ORD-XVIII-1999", 484), ("sch2:29", "ACT-XVI-2020", 421), ("sch2:29", "ACT-XII-2023", 420), ("sch2:29", "ACT-XVII-2023", 845), ("sch2:29", "Supreme Court (Review of Judgements and Orders) Act, 2023", 962), ("sch2:18", "ACT-XVIII-2023", 634), ("sch2:34", "ACT-IX-2022", 20), ("sch2:34", "ACT-IV-2023", 635), ("sch2:34", "ACT-I-2023", 623), ("sch2:10", "ORD-XVIII-1979", 202), ("sch2:10", "ORD-XXXII-1965", 123), ("sch2:10", "ORD-XXXVI-1971", 957), ("sch2:10", "ACT-XII-1968", 114), ("sch2:10", "ACT-XIV-1976", 204), ("sch2:13", "ACT-X-2012", 338), ("sch2:13", "ACT-XXVII-1974", 459), ("sch2:13", "ACT-LXXXII-1975", 83), ("sch2:13", "ACT-LXXXIII-1975", 168), ("sch2:13", "ACT-XX-2023", 458), ("sch2:4", "Administration of Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("sch2:5", "Petroleum Products (Development Surcharges) Ordinance, 1961", 962), ("sch2:5", "Natural Gas (Development Surcharges) Ordinance, 1967", 962), ("sch2:5", "Esso Undertakings (Vesting) Ordinance, 1976", 962), ("sch2:5", "ACT-I-2006", 322), ("sch2:34", "ACT-XIX-1942", 339), ("sch2:34", "General Statistics (Reorganization) Act, 2011", 962), ("sch2:42", "ACT-LII-2023", 524), ("sch2:2", "Transfer of Managed Establishments Order, 1978", 962), ("sch2:3", "ORD-LII-2000", 721), ("sch2:42", "ACT-XIX-2022", 525), ("sch4:5", "ACT-XXXIX-1950", 332), ("sch4:2", "the Constitution", 962), ("sch4:5", "ACT-LXXI-1973", 102), ("sch4:11", "ACT-II-1947", 706), ("sch4:13A", "PO-I-1983", 221), ("sch4:13B", "ORD-XXXV-2000", 220), ("sch4:21", "ACT-LXXI-1973", 102), ("sch4:15C", "Commission Ordinance, 1977", 962), ("sch4:36A", "PO-I-1983", 221), ("sch4:36B", "ORD-XXXV-2000", 220), ("sch4:48", "the Constitution", 962)]
def instr_793_externalRefs : List (String × String × Nat) :=
  instr_793_externalRefs_0 ++ (instr_793_externalRefs_1)
def instr_793_defRefs : List (String × String × Nat) :=
  []
def instr_793 : Instr :=
  { code := "PK-UNDATED-RULES-OF-BUSINESS",
    title := "Rules of Business",
    year := 0,
    sections := instr_793_sections,
    defs := instr_793_defs,
    internalRefs := instr_793_internalRefs,
    externalRefs := instr_793_externalRefs,
    defRefs := instr_793_defRefs }
theorem instr_793_internal : internalFaults instr_793 = [] := by decide +kernel
theorem instr_793_omitted : omittedRefFaults instr_793 = [] := by decide +kernel
def instr_793_external_expected_0 : List (String × String) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:15A", "the Constitution"), ("body:15A", "the Constitution"), ("body:28", "the Constitution"), ("body:42A", "the Constitution"), ("body:55", "Freedom of Information Ordinance, 2002"), ("sch2:34", "Arts and Technology Act, 2022"), ("sch2:34", "Miranshah Act, 2023"), ("sch2:13", "(Continuance of Control) Act, 1947"), ("sch2:26", "Administration of Economic Reforms Order, 1978"), ("sch2:16", "Delivery System Act, 2004"), ("sch2:14", "Women Act, 2012"), ("sch2:15", "Economic Reforms (Protection of Industries) Regulation, 1972"), ("sch2:1", "Telegraph Act, 1885"), ("sch2:13", "Associated Press of Pakistan (Taking Over) Ordinance, 1961"), ("sch2:18", "Administration of the Newspapers Employees (Conditions of Service) Act, 1973"), ("sch2:43", "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023")]
theorem instr_793_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_793_externalRefs_0, []⟩ = instr_793_external_expected_0 := by decide +kernel
def instr_793_external_expected_1 : List (String × String) :=
  [("sch2:6", "the Constitution"), ("sch2:21", "Law and Justice Commission Ordinance, 1979"), ("sch2:29", "Supreme Court (Review of Judgements and Orders) Act, 2023"), ("sch2:4", "Administration of Marketing of Petroleum Products (Federal Control) Act, 1974"), ("sch2:5", "Petroleum Products (Development Surcharges) Ordinance, 1961"), ("sch2:5", "Natural Gas (Development Surcharges) Ordinance, 1967"), ("sch2:5", "Esso Undertakings (Vesting) Ordinance, 1976"), ("sch2:34", "General Statistics (Reorganization) Act, 2011"), ("sch2:2", "Transfer of Managed Establishments Order, 1978"), ("sch4:2", "the Constitution"), ("sch4:15C", "Commission Ordinance, 1977"), ("sch4:48", "the Constitution")]
theorem instr_793_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_793_externalRefs_1, []⟩ = instr_793_external_expected_1 := by decide +kernel
theorem instr_793_external : externalFaults statuteIndex instr_793 = instr_793_external_expected_0 ++ (instr_793_external_expected_1) :=
  ((splitExternal statuteIndex instr_793 instr_793_externalRefs_0 (instr_793_externalRefs_1) rfl).trans
    (appEq instr_793_external_0 instr_793_external_1))
theorem instr_793_defrefs : defRefFaults instr_793 = [] := by decide +kernel

-- ACT-XXII-2010: Sacked Employees (Re-instatement) Act, 2010
def instr_794_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(g)", "cl:(h)", "def:Chairman", "def:competent authority", "def:defunct organization", "def:employer", "def:Sacked Employees' Review Board", "def:sacked employee", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_794_defs : List String :=
  ["Chairman", "competent authority", "defunct organization", "employer", "Sacked Employees' Review Board", "sacked employee", "Secretary"]
def instr_794_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:3", "2", 1), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "16", 15), ("body:6", "3", 2), ("body:6", "3", 2), ("body:6", "3", 2), ("body:11", "13", 12), ("body:12", "11", 10), ("body:13", "11", 10), ("body:13", "11", 10), ("body:13", "4", 3), ("body:13", "5", 4), ("body:13", "6", 5)]
def instr_794_externalRefs : List (String × String × Nat) :=
  []
def instr_794_defRefs : List (String × String × Nat) :=
  []
def instr_794 : Instr :=
  { code := "ACT-XXII-2010",
    title := "Sacked Employees (Re-instatement) Act, 2010",
    year := 2010,
    sections := instr_794_sections,
    defs := instr_794_defs,
    internalRefs := instr_794_internalRefs,
    externalRefs := instr_794_externalRefs,
    defRefs := instr_794_defRefs }
theorem instr_794_internal : internalFaults instr_794 = [] := by decide +kernel
theorem instr_794_omitted : omittedRefFaults instr_794 = [] := by decide +kernel
theorem instr_794_external : externalFaults statuteIndex instr_794 = [] := by decide +kernel
theorem instr_794_defrefs : defRefFaults instr_794 = [] := by decide +kernel

-- ORD-XXXI-2002: Safeguard Measures Ordinance, 2002
def instr_795_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Agreement on Safeguards", "def:Commission", "def:Committee", "def:country", "def:developing country", "def:domestic industry", "def:interested party", "def:investigated product", "def:investigation", "def:like product", "def:Member", "def:participating interested parties", "def:prescribed", "def:public notice", "def:quota", "def:serious injury", "def:threat of serious injury", "def:WTO"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(1)", "prov", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(1)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := true, subs := [] },
   { ctx := "body", label := "40", omitted := true, subs := [] },
   { ctx := "body", label := "41", omitted := true, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "44", omitted := true, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov"] }]
def instr_795_defs : List String :=
  ["Agreement on Safeguards", "Commission", "Committee", "country", "developing country", "domestic industry", "interested party", "investigated product", "investigation", "like product", "Member", "participating interested parties", "prescribed", "public notice", "quota", "serious injury", "threat of serious injury", "WTO"]
def instr_795_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:2", "11", 10), ("body:5", "4", 3), ("body:8", "7", 6), ("body:8", "7", 6), ("body:9", "7", 6), ("body:9", "7", 6), ("body:9", "7", 6), ("body:9", "7", 6), ("body:9", "15", 14), ("body:10", "15", 14), ("body:11", "14", 13), ("body:11", "7", 6), ("body:13", "7", 6), ("body:13", "14", 13), ("body:13", "15", 14), ("body:18", "19", 18), ("body:19", "18", 17), ("body:19", "17", 16), ("body:19", "17", 16), ("body:20", "18", 17), ("body:20", "15", 14), ("body:21", "19", 18), ("body:21", "18", 17), ("body:21", "15", 14), ("body:22", "19", 18), ("body:24", "4", 3), ("body:24", "5", 4), ("body:24", "30", 29), ("body:24", "15", 14), ("body:24", "32", 31), ("body:25", "24", 23), ("body:26", "15", 14), ("body:28", "24", 23), ("body:28", "29", 28), ("body:28", "24", 23), ("body:28", "30", 29), ("body:30", "34", 33), ("body:32", "35", 34), ("body:32", "36", 35), ("body:33", "26", 25), ("body:34", "10", 9), ("body:34", "11", 10), ("body:34", "12", 11), ("body:34", "13", 12), ("body:34", "14", 13), ("body:34", "15", 14), ("body:34", "16", 15), ("body:34", "17", 16), ("body:34", "26", 25), ("body:35", "25", 24), ("body:35", "26", 25), ("body:35", "27", 26), ("body:35", "28", 27), ("body:35", "26", 25), ("body:35", "23", 22), ("body:35", "30", 29), ("body:35", "10", 9), ("body:35", "21", 20), ("body:35", "24", 23), ("body:35", "27", 26), ("body:35", "29", 28), ("body:35", "30", 29), ("body:35", "31", 30), ("body:35", "22", 21), ("body:35", "27", 26), ("body:35", "30", 29)]
def instr_795_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Tariff Commission Act, 1990", 962), ("body:18", "ACT-IV-1969", 150), ("body:46", "National Tariff Commission Act, 1990", 962)]
def instr_795_defRefs : List (String × String × Nat) :=
  []
def instr_795 : Instr :=
  { code := "ORD-XXXI-2002",
    title := "Safeguard Measures Ordinance, 2002",
    year := 2002,
    sections := instr_795_sections,
    defs := instr_795_defs,
    internalRefs := instr_795_internalRefs,
    externalRefs := instr_795_externalRefs,
    defRefs := instr_795_defRefs }
theorem instr_795_internal : internalFaults instr_795 = [] := by decide +kernel
theorem instr_795_omitted : omittedRefFaults instr_795 = [] := by decide +kernel
theorem instr_795_external : externalFaults statuteIndex instr_795 = [("body:2", "National Tariff Commission Act, 1990"), ("body:46", "National Tariff Commission Act, 1990")] := by decide +kernel
theorem instr_795_defrefs : defRefFaults instr_795 = [] := by decide +kernel

-- ACT-III-1930: Sale of Goods Act, 1930
def instr_796_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "def:buyer", "def:delivery", "def:document of title to goods", "def:fault", "def:future goods", "def:goods", "def:mercantile agent", "def:price", "def:property", "def:quality of goods", "def:seller", "def:specific goods"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16A", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "64A", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "65", omitted := true, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] }]
def instr_796_defs : List String :=
  ["buyer", "delivery", "document of title to goods", "fault", "future goods", "goods", "mercantile agent", "price", "property", "quality of goods", "seller", "specific goods"]
def instr_796_internalRefs : List (String × String × Nat) :=
  [("body:16A", "16", 15), ("body:19", "20", 20), ("body:19", "24", 24)]
def instr_796_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1872", 122), ("body:3", "ACT-IX-1872", 122), ("body:29", "ACT-IX-1872", 122), ("body:58", "ACT-I-1877", 826), ("body:64A", "Sales Tax Act, 1951", 962)]
def instr_796_defRefs : List (String × String × Nat) :=
  []
def instr_796 : Instr :=
  { code := "ACT-III-1930",
    title := "Sale of Goods Act, 1930",
    year := 1930,
    sections := instr_796_sections,
    defs := instr_796_defs,
    internalRefs := instr_796_internalRefs,
    externalRefs := instr_796_externalRefs,
    defRefs := instr_796_defRefs }
theorem instr_796_internal : internalFaults instr_796 = [] := by decide +kernel
theorem instr_796_omitted : omittedRefFaults instr_796 = [] := by decide +kernel
theorem instr_796_external : externalFaults statuteIndex instr_796 = [("body:64A", "Sales Tax Act, 1951")] := by decide +kernel
theorem instr_796_defrefs : defRefFaults instr_796 = [] := by decide +kernel

end PkLaw.Gen
