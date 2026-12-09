-- shard-weight: 87037 heavy=false
-- Generated shard pk-acts-10 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XV-2026, ACT-XXIX-2018, ACT-XI-2010, ACT-XXII-2012, ACT-XIII-2023, ACT-XXX-2022, ACT-XXXII-1839, ACT-XXIV-2021, ORD-XX-1960, ACT-XXVIII-1956, ACT-XIV-2022, ORD-XXX-1985, ACT-XLIII-1950, ACT-I-2013, ORD-IV-1966, ORD-XXVI-1962, ORD-III-1966, ACT-XXXV-2026, ORD-CXVIII-2002, ACT-XXV-2021, ACT-XI-2025, ACT-XXI-2018, ACT-XXV-2022, ACT-L-2021, ORD-II-2026, ACT-X-2015, ACT-XI-2013, ACT-XLIX-2021, ACT-III-2023, ORD-VI-2026, ACT-IX-2021, ORD-XXX-2000, ACT-XXV-2020, ACT-XXIX-2020, ORD-XXXIII-1978, ACT-III-1995, ACT-XXIII-2018, ACT-XVII-2010, ACT-XVI-2024, ACT-I-2021, ORD-XIII-1984, ORD-IV-2001, ACT-V-2016, ORD-LXXIII-2002, ACT-I-2024, ORD-CII-2002, ORD-VI-1978, ORD-III-1961, ACT-XVIII-1850, ORD-XXXI-1983, ACT-XXII-2018, ACT-XXVII-2023, ORD-XVII-1999, ACT-LVII-1952, ACT-XXVII-1953, ACT-LXV-1950, ORD-LXXXIV-2002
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

-- ACT-XV-2026: Institute of Management, Sciences and Technology Act, 2026
def instr_346_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:College", "def:Commission", "def:Constituent College", "def:Sponsoring body", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:Prescribed", "def:Professor Emeritus", "def:Principal", "def:Registrar", "def:Review Panel", "def:Representation Committees", "def:Search Committee", "def:Rules", "def:Teacher", "def:Institute Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "ss:(4)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_346_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Constituent College", "Sponsoring body", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committee", "Rules", "Teacher", "Institute Teacher", "Vice-Chancellor"]
def instr_346_internalRefs : List (String × String × Nat) :=
  [("body:10", "19", 18), ("body:19", "25", 24), ("body:20", "27", 26), ("body:20", "28", 27), ("body:21", "25", 24), ("body:23", "25", 24), ("body:25", "22", 21), ("body:25", "24", 23), ("body:28", "6", 5), ("body:41", "19", 18)]
def instr_346_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882), ("body:36", "ACT-XIX-1925", 734)]
def instr_346_defRefs : List (String × String × Nat) :=
  []
def instr_346 : Instr :=
  { code := "ACT-XV-2026",
    title := "Institute of Management, Sciences and Technology Act, 2026",
    year := 2026,
    sections := instr_346_sections,
    defs := instr_346_defs,
    internalRefs := instr_346_internalRefs,
    externalRefs := instr_346_externalRefs,
    defRefs := instr_346_defRefs }
theorem instr_346_internal : internalFaults instr_346 = [] := by decide +kernel
theorem instr_346_omitted : omittedRefFaults instr_346 = [] := by decide +kernel
theorem instr_346_external : externalFaults statuteIndex instr_346 = [] := by decide +kernel
theorem instr_346_defrefs : defRefFaults instr_346 = [] := by decide +kernel

-- ACT-XXIX-2018: Institute Of Science And Technology Bahawalpur Act, 2018
def instr_347_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "def:Academic Council", "def:Authority", "def:Board", "def:Chairperson", "def:Chamber", "def:Chancellor", "def:Commission", "def:Dean", "def:Department", "def:Director", "def:employees", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:quality assurance", "def:Rector", "def:Search Committee", "def:Rules", "def:Teachers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "scl:(ii)", "scl:(iii)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(f)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_347_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chairperson", "Chamber", "Chancellor", "Commission", "Dean", "Department", "Director", "employees", "Faculty", "Government", "Institute", "prescribed", "quality assurance", "Rector", "Search Committee", "Rules", "Teachers"]
def instr_347_internalRefs : List (String × String × Nat) :=
  [("body:2", "8", 6), ("body:2", "13", 11), ("body:8", "13", 11), ("body:8", "20", 18), ("body:9", "8", 6), ("body:17", "2", 0), ("body:17", "7", 5), ("body:17", "21", 19), ("body:25", "6", 4), ("body:38", "24", 22), ("body:38", "25", 23), ("body:38", "19", 17)]
def instr_347_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:32", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:33", "ACT-XIX-1925", 734)]
def instr_347_defRefs : List (String × String × Nat) :=
  []
def instr_347 : Instr :=
  { code := "ACT-XXIX-2018",
    title := "Institute Of Science And Technology Bahawalpur Act, 2018",
    year := 2018,
    sections := instr_347_sections,
    defs := instr_347_defs,
    internalRefs := instr_347_internalRefs,
    externalRefs := instr_347_externalRefs,
    defRefs := instr_347_defRefs }
theorem instr_347_internal : internalFaults instr_347 = [] := by decide +kernel
theorem instr_347_omitted : omittedRefFaults instr_347 = [] := by decide +kernel
theorem instr_347_external : externalFaults statuteIndex instr_347 = [("body:32", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_347_defrefs : defRefFaults instr_347 = [] := by decide +kernel

-- ACT-XI-2010: Institute of Space Technology Act, 2010
def instr_348_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chancellor", "def:college", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Director-General", "def:Faculty", "def:Government", "def:Head of Department", "def:Institute", "def:Institute teacher", "def:prescribed", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate", "def:teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_348_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director-General", "Faculty", "Government", "Head of Department", "Institute", "Institute teacher", "prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_348_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "23", 22), ("body:2", "8", 7), ("body:2", "11", 10), ("body:3", "15", 14), ("body:8", "17", 16), ("body:16", "23", 22), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "19", 18), ("body:23", "21", 20), ("body:26", "6", 5), ("body:38", "25", 24), ("body:38", "26", 25), ("body:39", "16", 15)]
def instr_348_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "Act and the Higher Education Commission Act, 2002", 962), ("body:20", "ACT-II-1882", 882), ("body:32", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:33", "Provident Fund Act, 1925", 962)]
def instr_348_defRefs : List (String × String × Nat) :=
  []
def instr_348 : Instr :=
  { code := "ACT-XI-2010",
    title := "Institute of Space Technology Act, 2010",
    year := 2010,
    sections := instr_348_sections,
    defs := instr_348_defs,
    internalRefs := instr_348_internalRefs,
    externalRefs := instr_348_externalRefs,
    defRefs := instr_348_defRefs }
theorem instr_348_internal : internalFaults instr_348 = [] := by decide +kernel
theorem instr_348_omitted : omittedRefFaults instr_348 = [] := by decide +kernel
theorem instr_348_external : externalFaults statuteIndex instr_348 = [("body:3", "Act and the Higher Education Commission Act, 2002"), ("body:32", "the Constitution of the Islamic Republic of Pakistan"), ("body:33", "Provident Fund Act, 1925")] := by decide +kernel
theorem instr_348_defrefs : defRefFaults instr_348 = [] := by decide +kernel

-- ACT-XXII-2012: Intellectual Property Organization of Pakistan Act, 2012
def instr_349_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:Board", "def:Chairman", "def:Code", "def:Director General", "def:employee", "def:Fund", "def:Intellectual Property", "def:Intellectual Property Laws", "def:Member", "def:offence", "def:Organization", "def:prescribed", "def:rules", "def:regulations", "def:Secretary", "def:Schedule", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] }]
def instr_349_defs : List String :=
  ["Board", "Chairman", "Code", "Director General", "employee", "Fund", "Intellectual Property", "Intellectual Property Laws", "Member", "offence", "Organization", "prescribed", "rules", "regulations", "Secretary", "Schedule", "Tribunal"]
def instr_349_internalRefs : List (String × String × Nat) :=
  [("body:1", "15", 14), ("body:1", "16", 15), ("body:1", "17", 16), ("body:1", "18", 17), ("body:1", "19", 18), ("body:2", "4", 3), ("body:2", "9", 8), ("body:2", "12", 11), ("body:2", "26", 25), ("body:2", "3", 2), ("body:2", "16", 15), ("body:9", "7", 6)]
def instr_349_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1908", 108), ("body:17", "ACT-V-1908", 108), ("body:17", "ACT-V-1898", 109), ("body:17", "ACT-XLV-1860", 652), ("body:24", "ACT-LXXI-1973", 102), ("body:25", "ACT-XLV-1860", 652), ("body:36", "ACT-LXXI-1973", 102)]
def instr_349_defRefs : List (String × String × Nat) :=
  []
def instr_349 : Instr :=
  { code := "ACT-XXII-2012",
    title := "Intellectual Property Organization of Pakistan Act, 2012",
    year := 2012,
    sections := instr_349_sections,
    defs := instr_349_defs,
    internalRefs := instr_349_internalRefs,
    externalRefs := instr_349_externalRefs,
    defRefs := instr_349_defRefs }
theorem instr_349_internal : internalFaults instr_349 = [] := by decide +kernel
theorem instr_349_omitted : omittedRefFaults instr_349 = [] := by decide +kernel
theorem instr_349_external : externalFaults statuteIndex instr_349 = [] := by decide +kernel
theorem instr_349_defrefs : defRefFaults instr_349 = [] := by decide +kernel

-- ACT-XIII-2023: Inter-Boards Coordination Commission Act, 2023
def instr_350_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:allied organizations", "def:attestation", "def:BISE", "def:BoG", "def:IBCC", "def:director", "def:director general", "def:division concerned", "def:equivalence", "def:ED", "def:forum", "def:member", "def:national coordinator", "def:prescribed", "def:regulation", "def:rules", "def:secretariat"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_350_defs : List String :=
  ["allied organizations", "attestation", "BISE", "BoG", "IBCC", "director", "director general", "division concerned", "equivalence", "ED", "forum", "member", "national coordinator", "prescribed", "regulation", "rules", "secretariat"]
def instr_350_internalRefs : List (String × String × Nat) :=
  []
def instr_350_externalRefs : List (String × String × Nat) :=
  [("body:10", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "ACT-XIX-1925", 734)]
def instr_350_defRefs : List (String × String × Nat) :=
  []
def instr_350 : Instr :=
  { code := "ACT-XIII-2023",
    title := "Inter-Boards Coordination Commission Act, 2023",
    year := 2023,
    sections := instr_350_sections,
    defs := instr_350_defs,
    internalRefs := instr_350_internalRefs,
    externalRefs := instr_350_externalRefs,
    defRefs := instr_350_defRefs }
theorem instr_350_internal : internalFaults instr_350 = [] := by decide +kernel
theorem instr_350_omitted : omittedRefFaults instr_350 = [] := by decide +kernel
theorem instr_350_external : externalFaults statuteIndex instr_350 = [("body:10", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_350_defrefs : defRefFaults instr_350 = [] := by decide +kernel

-- ACT-XXX-2022: Inter-Governmental Commercial Transactions Act, 2022
def instr_351_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:commercial agreement", "def:Cabinet Committee", "def:commercial transaction", "def:Federal Government", "def:inter-governmental framework agreement"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_351_defs : List String :=
  ["commercial agreement", "Cabinet Committee", "commercial transaction", "Federal Government", "inter-governmental framework agreement"]
def instr_351_internalRefs : List (String × String × Nat) :=
  []
def instr_351_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "ACT-XIX-2017", 113), ("body:9", "ORD-LII-2000", 721), ("body:9", "ORD-XXII-2002", 751), ("body:9", "ACT-VIII-2017", 750), ("body:9", "ACT-XLII-1997", 801), ("body:9", "ACT-III-2015", 800)]
def instr_351_defRefs : List (String × String × Nat) :=
  []
def instr_351 : Instr :=
  { code := "ACT-XXX-2022",
    title := "Inter-Governmental Commercial Transactions Act, 2022",
    year := 2022,
    sections := instr_351_sections,
    defs := instr_351_defs,
    internalRefs := instr_351_internalRefs,
    externalRefs := instr_351_externalRefs,
    defRefs := instr_351_defRefs }
theorem instr_351_internal : internalFaults instr_351 = [] := by decide +kernel
theorem instr_351_omitted : omittedRefFaults instr_351 = [] := by decide +kernel
theorem instr_351_external : externalFaults statuteIndex instr_351 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_351_defrefs : defRefFaults instr_351 = [] := by decide +kernel

-- ACT-XXXII-1839: Interest Act 1839
def instr_352_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["prov"] }]
def instr_352_defs : List String :=
  []
def instr_352_internalRefs : List (String × String × Nat) :=
  []
def instr_352_externalRefs : List (String × String × Nat) :=
  []
def instr_352_defRefs : List (String × String × Nat) :=
  []
def instr_352 : Instr :=
  { code := "ACT-XXXII-1839",
    title := "Interest Act 1839",
    year := 1839,
    sections := instr_352_sections,
    defs := instr_352_defs,
    internalRefs := instr_352_internalRefs,
    externalRefs := instr_352_externalRefs,
    defRefs := instr_352_defRefs }
theorem instr_352_internal : internalFaults instr_352 = [] := by decide +kernel
theorem instr_352_omitted : omittedRefFaults instr_352 = [] := by decide +kernel
theorem instr_352_external : externalFaults statuteIndex instr_352 = [] := by decide +kernel
theorem instr_352_defrefs : defRefFaults instr_352 = [] := by decide +kernel

-- ACT-XXIV-2021: International Court of Justice (Review and Re-consideration) Act, 2021
def instr_353_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_353_defs : List String :=
  []
def instr_353_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:3", "2", 1)]
def instr_353_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:5", "ACT-XXXIX-1952", 584)]
def instr_353_defRefs : List (String × String × Nat) :=
  []
def instr_353 : Instr :=
  { code := "ACT-XXIV-2021",
    title := "International Court of Justice (Review and Re-consideration) Act, 2021",
    year := 2021,
    sections := instr_353_sections,
    defs := instr_353_defs,
    internalRefs := instr_353_internalRefs,
    externalRefs := instr_353_externalRefs,
    defRefs := instr_353_defRefs }
theorem instr_353_internal : internalFaults instr_353 = [] := by decide +kernel
theorem instr_353_omitted : omittedRefFaults instr_353 = [] := by decide +kernel
theorem instr_353_external : externalFaults statuteIndex instr_353 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_353_defrefs : defRefFaults instr_353 = [] := by decide +kernel

-- ORD-XX-1960: International Development Association Ordinance, 1960
def instr_354_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Agreement", "def:Association", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] }]
def instr_354_defs : List String :=
  ["Agreement", "Association", "member"]
def instr_354_internalRefs : List (String × String × Nat) :=
  []
def instr_354_externalRefs : List (String × String × Nat) :=
  []
def instr_354_defRefs : List (String × String × Nat) :=
  []
def instr_354 : Instr :=
  { code := "ORD-XX-1960",
    title := "International Development Association Ordinance, 1960",
    year := 1960,
    sections := instr_354_sections,
    defs := instr_354_defs,
    internalRefs := instr_354_internalRefs,
    externalRefs := instr_354_externalRefs,
    defRefs := instr_354_defRefs }
theorem instr_354_internal : internalFaults instr_354 = [] := by decide +kernel
theorem instr_354_omitted : omittedRefFaults instr_354 = [] := by decide +kernel
theorem instr_354_external : externalFaults statuteIndex instr_354 = [] := by decide +kernel
theorem instr_354_defrefs : defRefFaults instr_354 = [] := by decide +kernel

-- ACT-XXVIII-1956: International Finance Corporation Act, 1956
def instr_355_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:agreement", "def:Corporation", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] }]
def instr_355_defs : List String :=
  ["agreement", "Corporation", "member"]
def instr_355_internalRefs : List (String × String × Nat) :=
  []
def instr_355_externalRefs : List (String × String × Nat) :=
  []
def instr_355_defRefs : List (String × String × Nat) :=
  []
def instr_355 : Instr :=
  { code := "ACT-XXVIII-1956",
    title := "International Finance Corporation Act, 1956",
    year := 1956,
    sections := instr_355_sections,
    defs := instr_355_defs,
    internalRefs := instr_355_internalRefs,
    externalRefs := instr_355_externalRefs,
    defRefs := instr_355_defRefs }
theorem instr_355_internal : internalFaults instr_355 = [] := by decide +kernel
theorem instr_355_omitted : omittedRefFaults instr_355 = [] := by decide +kernel
theorem instr_355_external : externalFaults statuteIndex instr_355 = [] := by decide +kernel
theorem instr_355_defrefs : defRefFaults instr_355 = [] := by decide +kernel

-- ACT-XIV-2022: International Institute of Science, Arts and Technology Act, 2022
def instr_356_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "def:Academic Council", "def:Authority", "def:Board of Governors", "def:Chancellor", "def:Company", "def:Commission", "def:Constituent Collage", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:Institute", "def:Institute Teacher", "def:Patron", "def:Prescribed", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Schedule", "def:Syndicate", "def:Teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(ix)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] }]
def instr_356_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chancellor", "Company", "Commission", "Constituent Collage", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute Teacher", "Patron", "Prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Syndicate", "Teachers", "Vice-Chancellor"]
def instr_356_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 19), ("body:2", "25", 24), ("body:3", "17", 16), ("body:10", "24", 23), ("body:21", "28", 27), ("body:22", "31", 30), ("body:22", "32", 31), ("body:24", "28", 27), ("body:26", "28", 27), ("body:28", "21", 20), ("body:28", "25", 24), ("body:28", "27", 26), ("body:31", "6", 5), ("body:44", "30", 29), ("body:44", "31", 30)]
def instr_356_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "ORD-LIII-2002", 311), ("body:3", "Act and the Higher Education Commission Act, 2002", 962), ("body:25", "ACT-II-1882", 882)]
def instr_356_defRefs : List (String × String × Nat) :=
  []
def instr_356 : Instr :=
  { code := "ACT-XIV-2022",
    title := "International Institute of Science, Arts and Technology Act, 2022",
    year := 2022,
    sections := instr_356_sections,
    defs := instr_356_defs,
    internalRefs := instr_356_internalRefs,
    externalRefs := instr_356_externalRefs,
    defRefs := instr_356_defRefs }
theorem instr_356_internal : internalFaults instr_356 = [] := by decide +kernel
theorem instr_356_omitted : omittedRefFaults instr_356 = [] := by decide +kernel
theorem instr_356_external : externalFaults statuteIndex instr_356 = [("body:3", "Act and the Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_356_defrefs : defRefFaults instr_356 = [] := by decide +kernel

-- ORD-XXX-1985: International Islamic University Ordinance, 1985
def instr_357_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Academic Council", "def:Academy", "def:Authority", "def:Board of Trustees", "def:Board of Governors", "def:Chancellor", "def:Dean", "def:Director General", "def:Government", "def:Institute", "def:prescribed", "def:President", "def:Pro-Chancellor", "def:Rector", "def:Rules", "def:Trust", "def:Teachers", "def:University", "def:Vice-President"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "ss:(2)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["scl:(i)", "scl:(ii)", "expl"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] }]
def instr_357_defs : List String :=
  ["Academic Council", "Academy", "Authority", "Board of Trustees", "Board of Governors", "Chancellor", "Dean", "Director General", "Government", "Institute", "prescribed", "President", "Pro-Chancellor", "Rector", "Rules", "Trust", "Teachers", "University", "Vice-President"]
def instr_357_internalRefs : List (String × String × Nat) :=
  [("body:45", "28", 27)]
def instr_357_externalRefs : List (String × String × Nat) :=
  [("body:4", "Islamic University Ordinance, 1980", 962), ("body:49", "Islamic University Ordinance, 1980", 962), ("sch1:1", "Islamic University Ordinance, 1980", 962)]
def instr_357_defRefs : List (String × String × Nat) :=
  []
def instr_357 : Instr :=
  { code := "ORD-XXX-1985",
    title := "International Islamic University Ordinance, 1985",
    year := 1985,
    sections := instr_357_sections,
    defs := instr_357_defs,
    internalRefs := instr_357_internalRefs,
    externalRefs := instr_357_externalRefs,
    defRefs := instr_357_defRefs }
theorem instr_357_internal : internalFaults instr_357 = [] := by decide +kernel
theorem instr_357_omitted : omittedRefFaults instr_357 = [] := by decide +kernel
theorem instr_357_external : externalFaults statuteIndex instr_357 = [("body:4", "Islamic University Ordinance, 1980"), ("body:49", "Islamic University Ordinance, 1980"), ("sch1:1", "Islamic University Ordinance, 1980")] := by decide +kernel
theorem instr_357_defrefs : defRefFaults instr_357 = [] := by decide +kernel

-- ACT-XLIII-1950: International Monetary Fund (IMF) and Bank Act , 1950
def instr_358_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "cl:(a)"] },
   { ctx := "sch1", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "cl:(a)"] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := ["scl:(ii)"] }]
def instr_358_defs : List String :=
  []
def instr_358_internalRefs : List (String × String × Nat) :=
  []
def instr_358_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 652), ("body:4", "Income-Tax Ordinance, 1979", 962), ("body:4", "ACT-XLV-1860", 652)]
def instr_358_defRefs : List (String × String × Nat) :=
  []
def instr_358 : Instr :=
  { code := "ACT-XLIII-1950",
    title := "International Monetary Fund (IMF) and Bank Act , 1950",
    year := 1950,
    sections := instr_358_sections,
    defs := instr_358_defs,
    internalRefs := instr_358_internalRefs,
    externalRefs := instr_358_externalRefs,
    defRefs := instr_358_defRefs }
theorem instr_358_internal : internalFaults instr_358 = [] := by decide +kernel
theorem instr_358_omitted : omittedRefFaults instr_358 = [] := by decide +kernel
theorem instr_358_external : externalFaults statuteIndex instr_358 = [("body:4", "Income-Tax Ordinance, 1979")] := by decide +kernel
theorem instr_358_defrefs : defRefFaults instr_358 = [] := by decide +kernel

-- ACT-I-2013: Investigation for fair Trial Act, 2013
def instr_359_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(p)", "def:applicant", "def:authorized officer", "def:competent authority", "def:Court", "def:Designated Agency or Body", "def:expert", "def:Intercepted material", "def:Judge", "def:Minister", "def:Register", "def:Suspect", "def:Schedule", "def:Scheduled offence", "def:Service provider", "def:Warrant"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII", omitted := false, subs := [] }]
def instr_359_defs : List String :=
  ["applicant", "authorized officer", "competent authority", "Court", "Designated Agency or Body", "expert", "Intercepted material", "Judge", "Minister", "Register", "Suspect", "Schedule", "Scheduled offence", "Service provider", "Warrant"]
def instr_359_internalRefs : List (String × String × Nat) :=
  [("body:3", "4", 3), ("body:3", "17", 16), ("body:3", "9", 8), ("body:3", "11", 10), ("body:3", "21", 20), ("body:3", "11", 10), ("body:6", "5", 4), ("body:9", "11", 10), ("body:9", "3", 2), ("body:11", "10", 9), ("body:12", "8", 7), ("body:15", "14", 13), ("body:25", "3", 2)]
def instr_359_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:23", "PO-X-1984", 755), ("body:25", "ACT-V-1898", 109), ("body:38", "ACT-V-1898", 109), ("body:38", "PO-X-1984", 755), ("sch1:1", "ACT-IV-1974", 718), ("sch1:2", "ACT-VII-1974", 705), ("sch1:3", "ACT-XXVII-1997", 25), ("sch1:4", "ORD-III-2001", 647), ("sch1:5", "ACT-V-2010", 495), ("sch1:5", "ACT-XXVII-1997", 25), ("sch4:partI/1", "Investigation for Fair Trial Act, 2012", 962), ("sch4:partII", "Investigation for Fair Trial Act, 2012", 962)]
def instr_359_defRefs : List (String × String × Nat) :=
  []
def instr_359 : Instr :=
  { code := "ACT-I-2013",
    title := "Investigation for fair Trial Act, 2013",
    year := 2013,
    sections := instr_359_sections,
    defs := instr_359_defs,
    internalRefs := instr_359_internalRefs,
    externalRefs := instr_359_externalRefs,
    defRefs := instr_359_defRefs }
theorem instr_359_internal : internalFaults instr_359 = [] := by decide +kernel
theorem instr_359_omitted : omittedRefFaults instr_359 = [] := by decide +kernel
theorem instr_359_external : externalFaults statuteIndex instr_359 = [("sch4:partI/1", "Investigation for Fair Trial Act, 2012"), ("sch4:partII", "Investigation for Fair Trial Act, 2012")] := by decide +kernel
theorem instr_359_defrefs : defRefFaults instr_359 = [] := by decide +kernel

-- ORD-IV-1966: Investment Corporation of Pakistan Ordinance, 1966
def instr_360_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(jj)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:advance", "def:Board", "def:bond", "def:Chairman", "def:company", "def:constituent institution", "def:Corporation", "def:debenture", "def:Deposit Account", "def:Director", "def:ICP Mutual Funds", "def:institution", "def:investment", "def:Managing Director", "def:prescribed", "def:prospectus", "def:regulations", "def:rule", "def:securities", "def:share", "def:State Bank", "def:underwriting"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(15)", "ss:(16)", "ss:(17)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(3)", "ss:(4)"] }]
def instr_360_defs : List String :=
  ["advance", "Board", "bond", "Chairman", "company", "constituent institution", "Corporation", "debenture", "Deposit Account", "Director", "ICP Mutual Funds", "institution", "investment", "Managing Director", "prescribed", "prospectus", "regulations", "rule", "securities", "share", "State Bank", "underwriting"]
def instr_360_internalRefs : List (String × String × Nat) :=
  [("body:11", "12", 11), ("body:12", "13", 12), ("body:12", "14", 13), ("body:16", "12", 11)]
def instr_360_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:3", "ORD-LVII-1962", 49), ("body:5", "ACT-II-1882", 882), ("body:5", "Insurance Act, 1938", 962), ("body:5", "ORD-LVII-1962", 49), ("body:28", "ORD-X-1961", 87)]
def instr_360_defRefs : List (String × String × Nat) :=
  []
def instr_360 : Instr :=
  { code := "ORD-IV-1966",
    title := "Investment Corporation of Pakistan Ordinance, 1966",
    year := 1966,
    sections := instr_360_sections,
    defs := instr_360_defs,
    internalRefs := instr_360_internalRefs,
    externalRefs := instr_360_externalRefs,
    defRefs := instr_360_defRefs }
theorem instr_360_internal : internalFaults instr_360 = [] := by decide +kernel
theorem instr_360_omitted : omittedRefFaults instr_360 = [] := by decide +kernel
theorem instr_360_external : externalFaults statuteIndex instr_360 = [("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:5", "Insurance Act, 1938")] := by decide +kernel
theorem instr_360_defrefs : defRefFaults instr_360 = [] := by decide +kernel

-- ORD-XXVI-1962: Iqbal Academy Ordinance, 1962
def instr_361_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Academy", "def:Act", "def:Governing Body", "def:Executive Committee", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_361_defs : List String :=
  ["Academy", "Act", "Governing Body", "Executive Committee", "prescribed"]
def instr_361_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_361_externalRefs : List (String × String × Nat) :=
  [("body:2", "Iqbal Academy Act, 1951", 962)]
def instr_361_defRefs : List (String × String × Nat) :=
  []
def instr_361 : Instr :=
  { code := "ORD-XXVI-1962",
    title := "Iqbal Academy Ordinance, 1962",
    year := 1962,
    sections := instr_361_sections,
    defs := instr_361_defs,
    internalRefs := instr_361_internalRefs,
    externalRefs := instr_361_externalRefs,
    defRefs := instr_361_defRefs }
theorem instr_361_internal : internalFaults instr_361 = [] := by decide +kernel
theorem instr_361_omitted : omittedRefFaults instr_361 = [] := by decide +kernel
theorem instr_361_external : externalFaults statuteIndex instr_361 = [("body:2", "Iqbal Academy Act, 1951")] := by decide +kernel
theorem instr_361_defrefs : defRefFaults instr_361 = [] := by decide +kernel

-- ORD-III-1966: Islamabad (Preservation of Landscape) Ordinance, 1966
def instr_362_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:landscape"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_362_defs : List String :=
  ["landscape"]
def instr_362_internalRefs : List (String × String × Nat) :=
  []
def instr_362_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 69), ("body:3", "ORD-XXIII-1960", 69), ("body:8", "ACT-V-1898", 109), ("body:11", "ACT-XLV-1860", 652)]
def instr_362_defRefs : List (String × String × Nat) :=
  []
def instr_362 : Instr :=
  { code := "ORD-III-1966",
    title := "Islamabad (Preservation of Landscape) Ordinance, 1966",
    year := 1966,
    sections := instr_362_sections,
    defs := instr_362_defs,
    internalRefs := instr_362_internalRefs,
    externalRefs := instr_362_externalRefs,
    defRefs := instr_362_defRefs }
theorem instr_362_internal : internalFaults instr_362 = [] := by decide +kernel
theorem instr_362_omitted : omittedRefFaults instr_362 = [] := by decide +kernel
theorem instr_362_external : externalFaults statuteIndex instr_362 = [] := by decide +kernel
theorem instr_362_defrefs : defRefFaults instr_362 = [] := by decide +kernel

-- ACT-XXXV-2026: Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026
def instr_363_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Book", "def:Plastic cover", "def:Prescribed", "def:Sale", "def:Seller", "def:Territory"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_363_defs : List String :=
  ["Book", "Plastic cover", "Prescribed", "Sale", "Seller", "Territory"]
def instr_363_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2)]
def instr_363_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 109)]
def instr_363_defRefs : List (String × String × Nat) :=
  []
def instr_363 : Instr :=
  { code := "ACT-XXXV-2026",
    title := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026",
    year := 2026,
    sections := instr_363_sections,
    defs := instr_363_defs,
    internalRefs := instr_363_internalRefs,
    externalRefs := instr_363_externalRefs,
    defRefs := instr_363_defRefs }
theorem instr_363_internal : internalFaults instr_363 = [] := by decide +kernel
theorem instr_363_omitted : omittedRefFaults instr_363 = [] := by decide +kernel
theorem instr_363_external : externalFaults statuteIndex instr_363 = [] := by decide +kernel
theorem instr_363_defrefs : defRefFaults instr_363 = [] := by decide +kernel

-- ORD-CXVIII-2002: Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002
def instr_364_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(dehi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:agriculture Produce", "def:dealer", "def:Director of Agriculture", "def:Deputy Commissioner", "def:Extra Assistant Director Agriculture", "def:grower", "def:Government", "def:market", "def:market committee", "def:prescribed", "def:Secretary market committee", "def:trade allowance", "def:warehouseman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "scl:(iv)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(1)", "ss:(2)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov"] }]
def instr_364_defs : List String :=
  ["agriculture Produce", "dealer", "Director of Agriculture", "Deputy Commissioner", "Extra Assistant Director Agriculture", "grower", "Government", "market", "market committee", "prescribed", "Secretary market committee", "trade allowance", "warehouseman"]
def instr_364_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "7", 6), ("body:6", "4", 3), ("body:8", "10", 9), ("body:8", "6", 5), ("body:8", "10", 9), ("body:8", "6", 5), ("body:8", "10", 9), ("body:8", "10", 9), ("body:11", "14", 13), ("body:15", "12", 11), ("body:15", "8", 7), ("body:15", "11", 10), ("body:16", "28", 27), ("body:23", "22", 21), ("body:30", "7", 6), ("body:30", "4", 3), ("body:31", "8", 7), ("body:37", "4", 3), ("body:37", "19", 18), ("body:37", "21", 20), ("body:37", "25", 24), ("body:38", "6", 5), ("body:38", "6", 5), ("body:38", "10", 9), ("body:38", "6", 5), ("body:39", "38", 37), ("body:39", "17", 16)]
def instr_364_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 105), ("body:6", "ACT-VII-1925", 811), ("body:7", "Agricultural Produce Market Act, 1939", 962), ("body:7", "Islamabad Capital Territory Local Government Ordinance, 1979", 962), ("body:19", "ACT-XLV-1860", 652), ("body:32", "ACT-I-1894", 409)]
def instr_364_defRefs : List (String × String × Nat) :=
  []
def instr_364 : Instr :=
  { code := "ORD-CXVIII-2002",
    title := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002",
    year := 2002,
    sections := instr_364_sections,
    defs := instr_364_defs,
    internalRefs := instr_364_internalRefs,
    externalRefs := instr_364_externalRefs,
    defRefs := instr_364_defRefs }
theorem instr_364_internal : internalFaults instr_364 = [] := by decide +kernel
theorem instr_364_omitted : omittedRefFaults instr_364 = [] := by decide +kernel
theorem instr_364_external : externalFaults statuteIndex instr_364 = [("body:7", "Agricultural Produce Market Act, 1939"), ("body:7", "Islamabad Capital Territory Local Government Ordinance, 1979")] := by decide +kernel
theorem instr_364_defrefs : defRefFaults instr_364 = [] := by decide +kernel

-- ACT-XXV-2021: Islamabad Capital Territory Charities Registration, regulation and Facilitation Act, 2021
def instr_365_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:appellate authority", "def:charity", "def:charter", "def:donation", "def:financial irregularity", "def:fund", "def:executive body", "def:government funds", "def:register", "def:registered", "def:registration authority", "def:regulations", "def:rules", "def:person", "def:prescribed", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] }]
def instr_365_defs : List String :=
  ["appellate authority", "charity", "charter", "donation", "financial irregularity", "fund", "executive body", "government funds", "register", "registered", "registration authority", "regulations", "rules", "person", "prescribed", "Schedule"]
def instr_365_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:13", "10", 9), ("body:13", "11", 10), ("body:15", "6", 5), ("body:20", "18", 17)]
def instr_365_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XIX-2017", 113), ("body:20", "ACT-XLV-1860", 652), ("body:20", "ACT-XXVII-1997", 25), ("body:20", "ACT-VII-2010", 27), ("body:20", "ACT-II-1947", 706), ("body:20", "ACT-VII-1947", 276), ("body:20", "ORD-XXXIV-1962", 128), ("body:20", "ORD-XX-1965", 583), ("body:20", "ORD-XVIII-1979", 202), ("body:20", "ACT-XXV-1997", 124), ("body:20", "ACT-XXXIV-1997", 607), ("body:20", "ORD-XVIII-1999", 484), ("body:20", "ORD-XLV-2000", 768), ("body:20", "ORD-XIX-2001", 866), ("body:20", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:20", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:27", "ORD-XLVI-1961", 895), ("sch2:1", "ACT-XLV-1860", 652), ("sch2:2", "ACT-XXVII-1997", 25), ("sch2:3", "ACT-VII-2010", 27), ("sch2:4", "ACT-II-1947", 706), ("sch2:5", "ACT-VII-1947", 276)]
def instr_365_defRefs : List (String × String × Nat) :=
  []
def instr_365 : Instr :=
  { code := "ACT-XXV-2021",
    title := "Islamabad Capital Territory Charities Registration, regulation and Facilitation Act, 2021",
    year := 2021,
    sections := instr_365_sections,
    defs := instr_365_defs,
    internalRefs := instr_365_internalRefs,
    externalRefs := instr_365_externalRefs,
    defRefs := instr_365_defRefs }
theorem instr_365_internal : internalFaults instr_365 = [] := by decide +kernel
theorem instr_365_omitted : omittedRefFaults instr_365 = [] := by decide +kernel
theorem instr_365_external : externalFaults statuteIndex instr_365 = [("body:20", "Prevention and Control of Human Trafficking Ordinance, 2002")] := by decide +kernel
theorem instr_365_defrefs : defRefFaults instr_365 = [] := by decide +kernel

-- ACT-XI-2025: Islamabad Capital Territory Child Marriage Restraint Act, 2025
def instr_366_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:child", "def:child abuse", "def:child bride", "def:child groom", "def:child marriage", "def:Code", "def:Court", "def:Guardian", "def:Child Trafficking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_366_defs : List String :=
  ["child", "child abuse", "child bride", "child groom", "child marriage", "Code", "Court", "Guardian", "Child Trafficking"]
def instr_366_internalRefs : List (String × String × Nat) :=
  []
def instr_366_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-2018", 366), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-VIII-1890", 301), ("body:13", "ACT-XIX-1929", 91), ("body:13", "Child Marriages Restraint Act, 1929", 962)]
def instr_366_defRefs : List (String × String × Nat) :=
  []
def instr_366 : Instr :=
  { code := "ACT-XI-2025",
    title := "Islamabad Capital Territory Child Marriage Restraint Act, 2025",
    year := 2025,
    sections := instr_366_sections,
    defs := instr_366_defs,
    internalRefs := instr_366_internalRefs,
    externalRefs := instr_366_externalRefs,
    defRefs := instr_366_defRefs }
theorem instr_366_internal : internalFaults instr_366 = [] := by decide +kernel
theorem instr_366_omitted : omittedRefFaults instr_366 = [] := by decide +kernel
theorem instr_366_external : externalFaults statuteIndex instr_366 = [("body:13", "Child Marriages Restraint Act, 1929")] := by decide +kernel
theorem instr_366_defrefs : defRefFaults instr_366 = [] := by decide +kernel

-- ACT-XXI-2018: Islamabad Capital Territory Child Protection Act, 2018
def instr_367_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "def:alternative care", "def:Board", "def:caregiver", "def:child", "def:child abuse", "def:child exploitation", "def:Child protection Institution", "def:Child Protection Officer", "def:child care plan", "def:comprehensive assessment", "def:Court", "def:guardian", "def:initial assessment", "def:maltreatment", "def:mental violence", "def:neglect", "def:physical violence", "def:sexual abuse and exploitation", "def:supervision order", "def:unattended child"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_367_defs : List String :=
  ["alternative care", "Board", "caregiver", "child", "child abuse", "child exploitation", "Child protection Institution", "Child Protection Officer", "child care plan", "comprehensive assessment", "Court", "guardian", "initial assessment", "maltreatment", "mental violence", "neglect", "physical violence", "sexual abuse and exploitation", "supervision order", "unattended child"]
def instr_367_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "1", 0), ("body:2", "10", 9), ("body:2", "14", 13), ("body:2", "13", 12), ("body:7", "9", 8), ("body:13", "12", 11), ("body:13", "18", 17), ("body:14", "18", 17), ("body:15", "16", 15), ("body:16", "15", 14), ("body:18", "5", 4)]
def instr_367_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1964", 858), ("body:2", "ACT-VIII-1890", 301), ("body:17", "ACT-VIII-1890", 301), ("body:25", "ORD-VIII-2000", 502), ("body:29", "ACT-XLV-1860", 652)]
def instr_367_defRefs : List (String × String × Nat) :=
  []
def instr_367 : Instr :=
  { code := "ACT-XXI-2018",
    title := "Islamabad Capital Territory Child Protection Act, 2018",
    year := 2018,
    sections := instr_367_sections,
    defs := instr_367_defs,
    internalRefs := instr_367_internalRefs,
    externalRefs := instr_367_externalRefs,
    defRefs := instr_367_defRefs }
theorem instr_367_internal : internalFaults instr_367 = [] := by decide +kernel
theorem instr_367_omitted : omittedRefFaults instr_367 = [] := by decide +kernel
theorem instr_367_external : externalFaults statuteIndex instr_367 = [] := by decide +kernel
theorem instr_367_defrefs : defRefFaults instr_367 = [] := by decide +kernel

-- ACT-XXV-2022: Islamabad Capital Territory Domestic Workers Act, 2022
def instr_368_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Act", "def:Administrator", "def:Appellate Authority", "def:beneficiary", "def:Board", "def:dispute", "def:domestic work", "def:employ", "def:employer", "def:Government", "def:household", "def:ICT", "def:Labour Court", "def:Prescribed", "def:Shift", "def:Wages"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_368_defs : List String :=
  ["Act", "Administrator", "Appellate Authority", "beneficiary", "Board", "dispute", "domestic work", "employ", "employer", "Government", "household", "ICT", "Labour Court", "Prescribed", "Shift", "Wages"]
def instr_368_internalRefs : List (String × String × Nat) :=
  [("body:2", "26", 25), ("body:7", "6", 5), ("body:7", "6", 5), ("body:17", "16", 15), ("body:29", "3", 2), ("body:29", "3", 2), ("body:29", "36", 35)]
def instr_368_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXXIX-1961", 472), ("body:2", "ORD-X-1965", 735), ("body:17", "ORD-XXXIX-1961", 472), ("body:19", "ORD-XXXIX-1961", 472), ("body:21", "ORD-X-1965", 735), ("body:25", "ACT-V-1908", 108), ("body:28", "ORD-XLIX-2001", 333)]
def instr_368_defRefs : List (String × String × Nat) :=
  []
def instr_368 : Instr :=
  { code := "ACT-XXV-2022",
    title := "Islamabad Capital Territory Domestic Workers Act, 2022",
    year := 2022,
    sections := instr_368_sections,
    defs := instr_368_defs,
    internalRefs := instr_368_internalRefs,
    externalRefs := instr_368_externalRefs,
    defRefs := instr_368_defRefs }
theorem instr_368_internal : internalFaults instr_368 = [] := by decide +kernel
theorem instr_368_omitted : omittedRefFaults instr_368 = [] := by decide +kernel
theorem instr_368_external : externalFaults statuteIndex instr_368 = [] := by decide +kernel
theorem instr_368_defrefs : defRefFaults instr_368 = [] := by decide +kernel

-- ACT-L-2021: Islamabad Capital Territory Food Safety Act, 2021
def instr_369_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "prov", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Act", "def:adulterated food", "def:advertisement", "def:competent authority", "def:consumer", "def:Director Food Authority", "def:fee", "def:food", "def:food additive", "def:Food Authority", "def:food business", "def:food laboratory", "def:food safety officer", "def:godown", "def:Food Tribunal", "def:Government", "def:injury", "def:ingredient", "def:label", "def:licence", "def:misbranded food", "def:package", "def:premises", "def:prescribed", "def:public analyst", "def:safe food", "def:sub-standard", "def:transit", "def:unsafe food", "def:food operator", "def:scientific panel"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "expl"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] }]
def instr_369_defs : List String :=
  ["Act", "adulterated food", "advertisement", "competent authority", "consumer", "Director Food Authority", "fee", "food", "food additive", "Food Authority", "food business", "food laboratory", "food safety officer", "godown", "Food Tribunal", "Government", "injury", "ingredient", "label", "licence", "misbranded food", "package", "premises", "prescribed", "public analyst", "safe food", "sub-standard", "transit", "unsafe food", "food operator", "scientific panel"]
def instr_369_internalRefs : List (String × String × Nat) :=
  []
def instr_369_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-V-1898", 109), ("body:29", "ACT-V-1898", 109), ("body:31", "ACT-V-1898", 109), ("body:31", "ACT-V-1898", 109), ("body:33", "ACT-XVII-1967", 926), ("body:34", "ACT-V-1898", 109), ("body:39", "ACT-XLV-1860", 652), ("body:44", "ACT-V-1898", 109), ("body:44", "ACT-V-1898", 109), ("body:45", "West Pakistan Pure Food Ordinance 1960", 962)]
def instr_369_defRefs : List (String × String × Nat) :=
  []
def instr_369 : Instr :=
  { code := "ACT-L-2021",
    title := "Islamabad Capital Territory Food Safety Act, 2021",
    year := 2021,
    sections := instr_369_sections,
    defs := instr_369_defs,
    internalRefs := instr_369_internalRefs,
    externalRefs := instr_369_externalRefs,
    defRefs := instr_369_defRefs }
theorem instr_369_internal : internalFaults instr_369 = [] := by decide +kernel
theorem instr_369_omitted : omittedRefFaults instr_369 = [] := by decide +kernel
theorem instr_369_external : externalFaults statuteIndex instr_369 = [("body:45", "West Pakistan Pure Food Ordinance 1960")] := by decide +kernel
theorem instr_369_defrefs : defRefFaults instr_369 = [] := by decide +kernel

-- ORD-II-2026: Islamabad Capital Territory Local Government (Amendment) Ordinance, 2026
def instr_370_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_370_defs : List String :=
  []
def instr_370_internalRefs : List (String × String × Nat) :=
  [("body:4", "4", 3), ("body:6", "4", 3), ("body:10", "11", 15), ("body:10", "12", 11), ("body:16", "12", 11), ("body:16", "12", 11)]
def instr_370_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-2015", 370), ("body:6", "ACT-XXXIII-2017", 197)]
def instr_370_defRefs : List (String × String × Nat) :=
  []
def instr_370 : Instr :=
  { code := "ORD-II-2026",
    title := "Islamabad Capital Territory Local Government (Amendment) Ordinance, 2026",
    year := 2026,
    sections := instr_370_sections,
    defs := instr_370_defs,
    internalRefs := instr_370_internalRefs,
    externalRefs := instr_370_externalRefs,
    defRefs := instr_370_defRefs }
theorem instr_370_internal : internalFaults instr_370 = [("body:10", "11")] := by decide +kernel
theorem instr_370_omitted : omittedRefFaults instr_370 = [] := by decide +kernel
theorem instr_370_external : externalFaults statuteIndex instr_370 = [] := by decide +kernel
theorem instr_370_defrefs : defRefFaults instr_370 = [] := by decide +kernel

-- ACT-X-2015: Islamabad Capital Territory Local Government Act, 2015
def instr_371_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(bb)", "cl:(cc)", "cl:(dd)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(ee)", "cl:(ff)", "cl:(gg)", "cl:(hh)", "cl:(jj)", "cl:(kk)", "cl:(ll)", "cl:(mm)", "cl:(nn)", "cl:(oo)", "cl:(pp)", "cl:(qq)", "cl:(rr)", "cl:(ss)", "cl:(tt)", "cl:(uu)", "cl:(vv)", "cl:(ww)", "scl:(xx)", "cl:(yy)", "cl:(zz)", "cl:(aaa)", "cl:(bbb)", "cl:(ccc)", "cl:(ddd)", "cl:(eee)", "cl:(fff)", "ss:(2)", "def:Administration", "def:Authority", "def:budget", "def:building", "def:building line", "def:bye-laws", "def:cattle", "def:Chairman", "def:Chief Officer", "def:Code", "def:conservancy", "def:dairy", "def:Deputy Mayor", "def:District", "def:drain", "def:dwelling house", "def:Election Commission", "def:factory", "def:food", "def:Government", "def:infectious disease", "def:land", "def:Local Fund", "def:local government", "def:market", "def:Master Plan", "def:Mayor", "def:member", "def:Metropolitan Corporation", "def:misconduct", "def:municipal offence", "def:notification", "def:nuisance", "def:occupier", "def:owner", "def:peasant", "def:prescribed", "def:prohibited zone", "def:public road", "def:public place", "def:rate", "def:refuse", "def:rent", "def:revenue estate", "def:road", "def:rules", "def:Schedule", "def:streets line", "def:tax", "def:technocrat", "def:Union Council", "def:vehicle", "def:Vice Chairman", "def:village", "def:voter", "def:worker", "def:youth", "def:Zoning Regulation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "expl"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(7)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "103", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "116", omitted := false, subs := [] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] },
   { ctx := "sch1", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "28", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "32", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/22", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/23", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/24", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/25", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/26", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/1", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/2", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/3", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/4", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/5", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/7", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/8", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/9", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/10", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/11", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/12", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/13", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/14", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/15", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/16", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/17", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/18", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/19", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/20", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/21", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/22", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/23", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/24", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/25", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/26", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/29", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/30", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/31", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/32", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/33", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/34", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/35", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/36", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/37", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/38", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/39", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/40", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/41", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/42", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/43", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/44", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/45", omitted := false, subs := [] },
   { ctx := "sch8", label := "1", omitted := false, subs := [] },
   { ctx := "sch8", label := "2", omitted := false, subs := [] },
   { ctx := "sch8", label := "3", omitted := false, subs := [] },
   { ctx := "sch8", label := "4", omitted := false, subs := [] },
   { ctx := "sch8", label := "5", omitted := false, subs := [] },
   { ctx := "sch8", label := "6", omitted := false, subs := [] },
   { ctx := "sch8", label := "7", omitted := false, subs := [] },
   { ctx := "sch8", label := "8", omitted := false, subs := [] },
   { ctx := "sch8", label := "9", omitted := false, subs := [] },
   { ctx := "sch8", label := "10", omitted := false, subs := [] },
   { ctx := "sch8", label := "11", omitted := false, subs := [] },
   { ctx := "sch8", label := "12", omitted := false, subs := [] },
   { ctx := "sch8", label := "13", omitted := false, subs := [] },
   { ctx := "sch8", label := "14", omitted := false, subs := [] },
   { ctx := "sch8", label := "15", omitted := false, subs := [] },
   { ctx := "sch8", label := "16", omitted := false, subs := [] },
   { ctx := "sch8", label := "1", omitted := false, subs := [] },
   { ctx := "sch8", label := "2", omitted := false, subs := [] },
   { ctx := "sch8", label := "3", omitted := false, subs := [] },
   { ctx := "sch8", label := "4", omitted := false, subs := [] },
   { ctx := "sch8", label := "5", omitted := false, subs := [] },
   { ctx := "sch8", label := "6", omitted := false, subs := [] },
   { ctx := "sch8", label := "7", omitted := false, subs := [] },
   { ctx := "sch8", label := "8", omitted := false, subs := [] },
   { ctx := "sch8", label := "9", omitted := false, subs := [] },
   { ctx := "sch8", label := "10", omitted := false, subs := [] },
   { ctx := "sch8", label := "11", omitted := false, subs := [] },
   { ctx := "sch8", label := "12", omitted := false, subs := [] },
   { ctx := "sch8", label := "13", omitted := false, subs := [] },
   { ctx := "sch8", label := "14", omitted := false, subs := [] },
   { ctx := "sch8", label := "15", omitted := false, subs := [] },
   { ctx := "sch8", label := "16", omitted := false, subs := [] },
   { ctx := "sch8", label := "17", omitted := false, subs := [] },
   { ctx := "sch8", label := "18", omitted := false, subs := [] },
   { ctx := "sch8", label := "19", omitted := false, subs := [] },
   { ctx := "sch8", label := "20", omitted := false, subs := [] },
   { ctx := "sch8", label := "21", omitted := false, subs := [] },
   { ctx := "sch8", label := "22", omitted := false, subs := [] },
   { ctx := "sch8", label := "23", omitted := false, subs := [] },
   { ctx := "sch8", label := "24", omitted := false, subs := [] },
   { ctx := "sch8", label := "25", omitted := false, subs := [] },
   { ctx := "sch8", label := "26", omitted := false, subs := [] },
   { ctx := "sch8", label := "27", omitted := false, subs := [] },
   { ctx := "sch8", label := "28", omitted := false, subs := [] },
   { ctx := "sch8", label := "29", omitted := false, subs := [] },
   { ctx := "sch9", label := "1", omitted := false, subs := [] },
   { ctx := "sch9", label := "2", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)"] },
   { ctx := "sch9", label := "3", omitted := false, subs := [] },
   { ctx := "sch9", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch9", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch9", label := "6", omitted := false, subs := [] },
   { ctx := "sch9", label := "7", omitted := false, subs := [] },
   { ctx := "sch9", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)"] },
   { ctx := "sch9", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "11", omitted := false, subs := [] },
   { ctx := "sch9", label := "12", omitted := false, subs := [] },
   { ctx := "sch9", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "14", omitted := false, subs := [] },
   { ctx := "sch9", label := "15", omitted := false, subs := [] },
   { ctx := "sch9", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "sch9", label := "17", omitted := false, subs := [] },
   { ctx := "sch9", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch9", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "sch9", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch9", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(b)", "ss:(8)"] },
   { ctx := "sch9", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch9", label := "23", omitted := false, subs := [] },
   { ctx := "sch9", label := "24", omitted := false, subs := [] },
   { ctx := "sch9", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "sch9", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "sch9", label := "27", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "sch9", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch9", label := "31", omitted := false, subs := [] },
   { ctx := "sch9", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "35", omitted := false, subs := [] },
   { ctx := "sch9", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch9", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch9", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "41", omitted := false, subs := [] },
   { ctx := "sch9", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "expl", "prov", "cl:(c)", "cl:(d)"] },
   { ctx := "sch9", label := "43", omitted := false, subs := [] },
   { ctx := "sch9", label := "44", omitted := false, subs := [] },
   { ctx := "sch9", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "46", omitted := false, subs := [] },
   { ctx := "sch9", label := "47", omitted := false, subs := [] },
   { ctx := "sch9", label := "48", omitted := false, subs := [] },
   { ctx := "sch9", label := "49", omitted := false, subs := [] },
   { ctx := "sch9", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch9", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch9", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)", "ss:(4)"] },
   { ctx := "sch9", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch9", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch9", label := "56", omitted := false, subs := [] },
   { ctx := "sch9", label := "57", omitted := false, subs := [] },
   { ctx := "sch9", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch9", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "60", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch9", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch9", label := "62", omitted := false, subs := [] },
   { ctx := "sch9", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "sch9", label := "64", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch9", label := "65", omitted := false, subs := [] },
   { ctx := "sch9", label := "66", omitted := false, subs := [] },
   { ctx := "sch9", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch9", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch9", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch9", label := "72", omitted := false, subs := [] }]
def instr_371_defs : List String :=
  ["Administration", "Authority", "budget", "building", "building line", "bye-laws", "cattle", "Chairman", "Chief Officer", "Code", "conservancy", "dairy", "Deputy Mayor", "District", "drain", "dwelling house", "Election Commission", "factory", "food", "Government", "infectious disease", "land", "Local Fund", "local government", "market", "Master Plan", "Mayor", "member", "Metropolitan Corporation", "misconduct", "municipal offence", "notification", "nuisance", "occupier", "owner", "peasant", "prescribed", "prohibited zone", "public road", "public place", "rate", "refuse", "rent", "revenue estate", "road", "rules", "Schedule", "streets line", "tax", "technocrat", "Union Council", "vehicle", "Vice Chairman", "village", "voter", "worker", "youth", "Zoning Regulation"]
def instr_371_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 11), ("body:2", "63", 63), ("body:2", "12", 12), ("body:2", "78", 78), ("body:2", "12", 12), ("body:2", "9", 8), ("body:2", "7", 6), ("body:2", "11", 11), ("body:6", "5", 4), ("body:6", "7", 6), ("body:8", "6", 5), ("body:10", "11", 11), ("body:10", "12", 12), ("body:15", "11", 11), ("body:15", "11", 11), ("body:16", "12", 12), ("body:26", "25", 25), ("body:26", "26", 26), ("body:32", "26", 26), ("body:32", "25", 25), ("body:59", "46", 46), ("body:60", "56", 56), ("body:60", "57", 57), ("body:61", "46", 46), ("body:62", "59", 59), ("body:86", "85", 85), ("body:86", "95", 95), ("body:99", "29", 29), ("body:100", "3", 2), ("body:108", "103", 103), ("body:111", "106", 106), ("sch5:partIII/28", "105", 105)]
def instr_371_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 69), ("body:2", "Municipal Administration Ordinance, 1960", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "ORD-VI-1963", 70), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-XVII-1967", 926), ("body:2", "ORD-XXIII-1960", 69), ("body:2", "ACT-X-2012", 338), ("body:2", "Islamabad Capital Territory Zoning Regulations 1992", 962), ("body:6", "ACT-XXXIV-1974", 166), ("body:17", "ACT-XXXIII-2017", 197), ("body:25", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:26", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:39", "ACT-V-1908", 108), ("body:71", "ORD-XXIII-1960", 69), ("body:73", "ORD-XXIII-1960", 69), ("body:73", "Islamabad Capital Territory Zoning Regulations 1992", 962), ("body:100", "Capital Territory Local Government Ordinance, 1979", 962), ("body:122", "ACT-XLV-1860", 652), ("body:127", "Capital Territory Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 69), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:127", "Federal Capital Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 69), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:127", "Capital Territory Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 69), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:129", "Federal Capital Local Government Ordinance, 1979", 962), ("body:129", "Federal Capital Local Government Ordinance, 1979", 962), ("body:129", "ORD-XXIII-1960", 69), ("body:132", "Capital Territory Local Government Ordinance, 1979", 962), ("body:132", "Islamabad Capital Territory Local Government Ordinance, 2002", 962), ("body:132", "Islamabad Capital Territory Local Government Elections Ordinance, 2002", 962), ("body:132", "ORD-XXIII-1960", 69), ("body:132", "Capital Territory Local Government Ordinance, 1979", 962), ("body:132", "ORD-XXIII-1960", 69)]
def instr_371_defRefs : List (String × String × Nat) :=
  []
def instr_371 : Instr :=
  { code := "ACT-X-2015",
    title := "Islamabad Capital Territory Local Government Act, 2015",
    year := 2015,
    sections := instr_371_sections,
    defs := instr_371_defs,
    internalRefs := instr_371_internalRefs,
    externalRefs := instr_371_externalRefs,
    defRefs := instr_371_defRefs }
theorem instr_371_internal : internalFaults instr_371 = [] := by decide +kernel
theorem instr_371_omitted : omittedRefFaults instr_371 = [] := by decide +kernel
theorem instr_371_external : externalFaults statuteIndex instr_371 = [("body:2", "Municipal Administration Ordinance, 1960"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Islamabad Capital Territory Zoning Regulations 1992"), ("body:25", "the Constitution of the Islamic Republic of Pakistan"), ("body:26", "the Constitution of the Islamic Republic of Pakistan"), ("body:73", "Islamabad Capital Territory Zoning Regulations 1992"), ("body:100", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:127", "Federal Capital Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:127", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:129", "Federal Capital Local Government Ordinance, 1979"), ("body:129", "Federal Capital Local Government Ordinance, 1979"), ("body:132", "Capital Territory Local Government Ordinance, 1979"), ("body:132", "Islamabad Capital Territory Local Government Ordinance, 2002"), ("body:132", "Islamabad Capital Territory Local Government Elections Ordinance, 2002"), ("body:132", "Capital Territory Local Government Ordinance, 1979")] := by decide +kernel
theorem instr_371_defrefs : defRefFaults instr_371 = [] := by decide +kernel

-- ACT-XI-2013: Islamabad Capital Territory Private Education Institution (Registration and Regulation) Act, 2013
def instr_372_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Authority", "def:Board", "def:Chairman", "def:college", "def:Government", "def:institution", "def:member", "def:prescribed", "def:privately managed", "def:school"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_372_defs : List String :=
  ["Authority", "Board", "Chairman", "college", "Government", "institution", "member", "prescribed", "privately managed", "school"]
def instr_372_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:14", "13", 12), ("body:19", "13", 12)]
def instr_372_externalRefs : List (String × String × Nat) :=
  []
def instr_372_defRefs : List (String × String × Nat) :=
  []
def instr_372 : Instr :=
  { code := "ACT-XI-2013",
    title := "Islamabad Capital Territory Private Education Institution (Registration and Regulation) Act, 2013",
    year := 2013,
    sections := instr_372_sections,
    defs := instr_372_defs,
    internalRefs := instr_372_internalRefs,
    externalRefs := instr_372_externalRefs,
    defRefs := instr_372_defRefs }
theorem instr_372_internal : internalFaults instr_372 = [] := by decide +kernel
theorem instr_372_omitted : omittedRefFaults instr_372 = [] := by decide +kernel
theorem instr_372_external : externalFaults statuteIndex instr_372 = [] := by decide +kernel
theorem instr_372_defrefs : defRefFaults instr_372 = [] := by decide +kernel

-- ACT-XLIX-2021: Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021
def instr_373_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(d)", "cl:(e)", "ss:(2)", "def:care institutions", "def:child", "def:physical", "def:educational institution", "def:work place"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(3)", "ss:(4)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_373_defs : List String :=
  ["care institutions", "child", "physical", "educational institution", "work place"]
def instr_373_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_373_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:4", "ACT-XLV-1860", 652)]
def instr_373_defRefs : List (String × String × Nat) :=
  []
def instr_373 : Instr :=
  { code := "ACT-XLIX-2021",
    title := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021",
    year := 2021,
    sections := instr_373_sections,
    defs := instr_373_defs,
    internalRefs := instr_373_internalRefs,
    externalRefs := instr_373_externalRefs,
    defRefs := instr_373_defRefs }
theorem instr_373_internal : internalFaults instr_373 = [] := by decide +kernel
theorem instr_373_omitted : omittedRefFaults instr_373 = [] := by decide +kernel
theorem instr_373_external : externalFaults statuteIndex instr_373 = [] := by decide +kernel
theorem instr_373_defrefs : defRefFaults instr_373 = [] := by decide +kernel

-- ACT-III-2023: Islamabad Capital Territory Prohibition of Interest of Private Loans Act, 2023
def instr_374_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "cl:(j)", "expl", "cl:(k)", "cl:(l)", "cl:(m)", "def:debtor", "def:Code", "def:financial institution", "def:Government", "def:Interest", "def:Interest based transactions", "def:loan or debt", "def:money lender", "def:Prescribed", "def:Rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_374_defs : List String :=
  ["debtor", "Code", "financial institution", "Government", "Interest", "Interest based transactions", "loan or debt", "money lender", "Prescribed", "Rules"]
def instr_374_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_374_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:2", "ORD-XLVI-2001", 265), ("body:13", "ACT-V-1908", 108), ("body:13", "ACT-V-1908", 108), ("body:18", "West Pakistan Private Money Lenders Ordinance, 1960", 962)]
def instr_374_defRefs : List (String × String × Nat) :=
  []
def instr_374 : Instr :=
  { code := "ACT-III-2023",
    title := "Islamabad Capital Territory Prohibition of Interest of Private Loans Act, 2023",
    year := 2023,
    sections := instr_374_sections,
    defs := instr_374_defs,
    internalRefs := instr_374_internalRefs,
    externalRefs := instr_374_externalRefs,
    defRefs := instr_374_defRefs }
theorem instr_374_internal : internalFaults instr_374 = [] := by decide +kernel
theorem instr_374_omitted : omittedRefFaults instr_374 = [] := by decide +kernel
theorem instr_374_external : externalFaults statuteIndex instr_374 = [("body:18", "West Pakistan Private Money Lenders Ordinance, 1960")] := by decide +kernel
theorem instr_374_defrefs : defRefFaults instr_374 = [] := by decide +kernel

-- ORD-VI-2026: Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026
def instr_375_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)"] }]
def instr_375_defs : List String :=
  []
def instr_375_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3), ("body:5", "3", 2), ("body:5", "4", 3), ("body:5", "5", 4)]
def instr_375_externalRefs : List (String × String × Nat) :=
  []
def instr_375_defRefs : List (String × String × Nat) :=
  []
def instr_375 : Instr :=
  { code := "ORD-VI-2026",
    title := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026",
    year := 2026,
    sections := instr_375_sections,
    defs := instr_375_defs,
    internalRefs := instr_375_internalRefs,
    externalRefs := instr_375_externalRefs,
    defRefs := instr_375_defRefs }
theorem instr_375_internal : internalFaults instr_375 = [] := by decide +kernel
theorem instr_375_omitted : omittedRefFaults instr_375 = [] := by decide +kernel
theorem instr_375_external : externalFaults statuteIndex instr_375 = [] := by decide +kernel
theorem instr_375_defrefs : defRefFaults instr_375 = [] := by decide +kernel

-- ACT-IX-2021: Islamabad Capital Territory Senior Citizens Act, 2021
def instr_376_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "def:Act", "def:Code", "def:Council", "def:Court", "def:Chairperson", "def:Controlling Ministry", "def:division concerned", "def:Fund", "def:Government", "def:Indigent", "def:Prescribed", "def:Regulations", "def:Rules", "def:Senior Citizen", "def:Welfare", "def:Welfare Packages or Grants"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] }]
def instr_376_defs : List String :=
  ["Act", "Code", "Council", "Court", "Chairperson", "Controlling Ministry", "division concerned", "Fund", "Government", "Indigent", "Prescribed", "Regulations", "Rules", "Senior Citizen", "Welfare", "Welfare Packages or Grants"]
def instr_376_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "15", 16), ("body:2", "26", 27), ("body:2", "25", 26), ("body:15", "8", 7), ("body:15", "10", 9), ("body:15", "11", 11), ("body:21", "19", 20), ("body:21", "20", 21)]
def instr_376_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:14", "ACT-XX-2017", 22), ("body:18", "ACT-V-1908", 108), ("body:21", "Land Revenue Act, 1967", 962), ("body:23", "ACT-XLV-1860", 652)]
def instr_376_defRefs : List (String × String × Nat) :=
  []
def instr_376 : Instr :=
  { code := "ACT-IX-2021",
    title := "Islamabad Capital Territory Senior Citizens Act, 2021",
    year := 2021,
    sections := instr_376_sections,
    defs := instr_376_defs,
    internalRefs := instr_376_internalRefs,
    externalRefs := instr_376_externalRefs,
    defRefs := instr_376_defRefs }
theorem instr_376_internal : internalFaults instr_376 = [] := by decide +kernel
theorem instr_376_omitted : omittedRefFaults instr_376 = [] := by decide +kernel
theorem instr_376_external : externalFaults statuteIndex instr_376 = [("body:21", "Land Revenue Act, 1967")] := by decide +kernel
theorem instr_376_defrefs : defRefFaults instr_376 = [] := by decide +kernel

-- ORD-XXX-2000: Islamabad Capital Territory Shops, Business and Industrial Establishments (Security) Ordinance, 2000
def instr_377_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "def:establishment", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_377_defs : List String :=
  ["establishment", "Government"]
def instr_377_internalRefs : List (String × String × Nat) :=
  []
def instr_377_externalRefs : List (String × String × Nat) :=
  []
def instr_377_defRefs : List (String × String × Nat) :=
  []
def instr_377 : Instr :=
  { code := "ORD-XXX-2000",
    title := "Islamabad Capital Territory Shops, Business and Industrial Establishments (Security) Ordinance, 2000",
    year := 2000,
    sections := instr_377_sections,
    defs := instr_377_defs,
    internalRefs := instr_377_internalRefs,
    externalRefs := instr_377_externalRefs,
    defRefs := instr_377_defRefs }
theorem instr_377_internal : internalFaults instr_377 = [] := by decide +kernel
theorem instr_377_omitted : omittedRefFaults instr_377 = [] := by decide +kernel
theorem instr_377_external : externalFaults statuteIndex instr_377 = [] := by decide +kernel
theorem instr_377_defrefs : defRefFaults instr_377 = [] := by decide +kernel

-- ACT-XXV-2020: Islamabad Capital Territory Trust Act, 2020.
def instr_378_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "def:author of the trust", "def:beneficiary", "def:breach of trust", "def:competent authorities", "def:department", "def:director", "def:district intelligence coordination committee", "def:financial monitoring unit", "def:home department", "def:instrument of the trust", "def:interest", "def:investigating or prosecuting agency", "def:law department", "def:notice", "def:prescribed", "def:provincial government", "def:purpose", "def:registered", "def:reporting entity", "def:revenue department", "def:trust", "def:trustee", "def:trust property"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(g)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] }]
def instr_378_defs : List String :=
  ["author of the trust", "beneficiary", "breach of trust", "competent authorities", "department", "director", "district intelligence coordination committee", "financial monitoring unit", "home department", "instrument of the trust", "interest", "investigating or prosecuting agency", "law department", "notice", "prescribed", "provincial government", "purpose", "registered", "reporting entity", "revenue department", "trust", "trustee", "trust property"]
def instr_378_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:16", "13", 12), ("body:16", "15", 14), ("body:16", "14", 13), ("body:16", "13", 12), ("body:17", "20", 19), ("body:17", "22", 21), ("body:17", "23", 22), ("body:17", "20", 19), ("body:17", "20", 19), ("body:23", "22", 21), ("body:31", "23", 22), ("body:33", "32", 31), ("body:38", "25", 24), ("body:38", "27", 26), ("body:42", "35", 34), ("body:42", "38", 37), ("body:48", "29", 28), ("body:52", "32", 31), ("body:53", "32", 31), ("body:76", "75", 74), ("body:76", "75", 74), ("body:83", "17", 16), ("body:84", "22", 21), ("body:86", "85", 84), ("body:87", "85", 84), ("body:87", "86", 85), ("body:89", "16", 15), ("body:92", "93", 92), ("body:112", "111", 110)]
def instr_378_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-VII-2010", 27), ("body:5", "ACT-IX-1872", 122), ("body:9", "ACT-IX-1872", 122), ("body:15", "ACT-XVI-1908", 770), ("body:15", "ACT-XVI-1908", 770), ("body:16", "ACT-XXVII-1997", 25), ("body:16", "ACT-XIV-1948", 886), ("body:76", "ACT-IX-1872", 122), ("body:94", "ACT-V-1908", 108), ("body:110", "ACT-II-1882", 882), ("body:111", "ACT-II-1882", 882)]
def instr_378_defRefs : List (String × String × Nat) :=
  []
def instr_378 : Instr :=
  { code := "ACT-XXV-2020",
    title := "Islamabad Capital Territory Trust Act, 2020.",
    year := 2020,
    sections := instr_378_sections,
    defs := instr_378_defs,
    internalRefs := instr_378_internalRefs,
    externalRefs := instr_378_externalRefs,
    defRefs := instr_378_defRefs }
theorem instr_378_internal : internalFaults instr_378 = [] := by decide +kernel
theorem instr_378_omitted : omittedRefFaults instr_378 = [] := by decide +kernel
theorem instr_378_external : externalFaults statuteIndex instr_378 = [] := by decide +kernel
theorem instr_378_defrefs : defRefFaults instr_378 = [] := by decide +kernel

-- ACT-XXIX-2020: Islamabad Capital Territory Waqf Properties Act, 2020
def instr_379_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "expl", "cl:(o)", "cl:(p)", "def:administrator", "def:beneficiary", "def:beneficial owner", "def:chief administrator", "def:competent authorities", "def:district courts", "def:High Court", "def:investigation or prosecuting agency", "def:legal person", "def:natural person", "def:person", "def:prescribed", "def:reporting entity", "def:waqf property", "def:waqf", "def:waqf manager"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_379_defs : List String :=
  ["administrator", "beneficiary", "beneficial owner", "chief administrator", "competent authorities", "district courts", "High Court", "investigation or prosecuting agency", "legal person", "natural person", "person", "prescribed", "reporting entity", "waqf property", "waqf", "waqf manager"]
def instr_379_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2), ("body:6", "8", 7), ("body:7", "6", 5), ("body:8", "6", 5), ("body:8", "6", 5), ("body:12", "10", 9), ("body:12", "11", 10), ("body:12", "10", 9), ("body:12", "11", 10), ("body:12", "10", 9), ("body:12", "11", 10), ("body:13", "8", 7), ("body:16", "8", 7), ("body:21", "8", 7), ("body:21", "8", 7), ("body:21", "6", 5), ("body:21", "8", 7), ("body:25", "21", 20), ("body:25", "7", 6)]
def instr_379_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-VII-2010", 27), ("body:2", "Mussalman Waqf Validating Act, 1913", 962), ("body:5", "ACT-XLV-1860", 652), ("body:6", "ACT-XVI-1908", 770), ("body:8", "Religious Endowments Act, 1863", 962), ("body:9", "ACT-VII-2010", 27), ("body:20", "ACT-XVII-1967", 926), ("body:22", "ACT-VII-2010", 27), ("body:28", "Auqaf (Federal Control) Act, 1976", 962), ("body:29", "Auqaf (Federal Control) Act, 1976", 962), ("body:29", "Auqaf (Federal Control) Act, 1976", 962)]
def instr_379_defRefs : List (String × String × Nat) :=
  []
def instr_379 : Instr :=
  { code := "ACT-XXIX-2020",
    title := "Islamabad Capital Territory Waqf Properties Act, 2020",
    year := 2020,
    sections := instr_379_sections,
    defs := instr_379_defs,
    internalRefs := instr_379_internalRefs,
    externalRefs := instr_379_externalRefs,
    defRefs := instr_379_defRefs }
theorem instr_379_internal : internalFaults instr_379 = [] := by decide +kernel
theorem instr_379_omitted : omittedRefFaults instr_379 = [] := by decide +kernel
theorem instr_379_external : externalFaults statuteIndex instr_379 = [("body:2", "Mussalman Waqf Validating Act, 1913"), ("body:8", "Religious Endowments Act, 1863"), ("body:28", "Auqaf (Federal Control) Act, 1976"), ("body:29", "Auqaf (Federal Control) Act, 1976"), ("body:29", "Auqaf (Federal Control) Act, 1976")] := by decide +kernel
theorem instr_379_defrefs : defRefFaults instr_379 = [] := by decide +kernel

-- ORD-XXXIII-1978: Islamabad Club (Administration) Ordinance, 1978
def instr_380_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Administrator", "def:Company", "def:Islamabad Club", "def:Managing Committee"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_380_defs : List String :=
  ["Administrator", "Company", "Islamabad Club", "Managing Committee"]
def instr_380_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "5", 4)]
def instr_380_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962)]
def instr_380_defRefs : List (String × String × Nat) :=
  []
def instr_380 : Instr :=
  { code := "ORD-XXXIII-1978",
    title := "Islamabad Club (Administration) Ordinance, 1978",
    year := 1978,
    sections := instr_380_sections,
    defs := instr_380_defs,
    internalRefs := instr_380_internalRefs,
    externalRefs := instr_380_externalRefs,
    defRefs := instr_380_defRefs }
theorem instr_380_internal : internalFaults instr_380 = [] := by decide +kernel
theorem instr_380_omitted : omittedRefFaults instr_380 = [] := by decide +kernel
theorem instr_380_external : externalFaults statuteIndex instr_380 = [("body:2", "Companies Act, 1913"), ("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_380_defrefs : defRefFaults instr_380 = [] := by decide +kernel

-- ACT-III-1995: Islamabad Consumers Protection Act, 1995
def instr_381_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "def:Authority", "def:complaint", "def:consumer", "def:Council", "def:Services", "def:unfair trade practice"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_381_defs : List String :=
  ["Authority", "complaint", "consumer", "Council", "Services", "unfair trade practice"]
def instr_381_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:9", "7", 6)]
def instr_381_externalRefs : List (String × String × Nat) :=
  [("body:8A", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109)]
def instr_381_defRefs : List (String × String × Nat) :=
  []
def instr_381 : Instr :=
  { code := "ACT-III-1995",
    title := "Islamabad Consumers Protection Act, 1995",
    year := 1995,
    sections := instr_381_sections,
    defs := instr_381_defs,
    internalRefs := instr_381_internalRefs,
    externalRefs := instr_381_externalRefs,
    defRefs := instr_381_defRefs }
theorem instr_381_internal : internalFaults instr_381 = [] := by decide +kernel
theorem instr_381_omitted : omittedRefFaults instr_381 = [] := by decide +kernel
theorem instr_381_external : externalFaults statuteIndex instr_381 = [] := by decide +kernel
theorem instr_381_defrefs : defRefFaults instr_381 = [] := by decide +kernel

-- ACT-XXIII-2018: Islamabad Healthcare Regulation Act, 2018 (Act No_ XXIII of 2018)
def instr_382_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:accreditation", "def:assessor", "def:allied health professional", "def:allopathic", "def:alternative medicine system", "def:Authority", "def:Board", "def:Chairperson", "def:chief executive officer", "def:council", "def:Council for Homeopathy", "def:Council for Tibb", "def:equipment", "def:Fund", "def:healthcare establishment", "def:healthcare professional", "def:healthcare services", "def:in-charge of a healthcare establishment", "def:inspection", "def:inspection team", "def:licence", "def:licensee", "def:Medical and Dental Council", "def:medical negligence", "def:Nursing Council", "def:notified practices", "def:patient data", "def:prescribed", "def:quack", "def:registration", "def:regulations", "def:rules", "def:Registration Board", "def:standards"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] }]
def instr_382_defs : List String :=
  ["accreditation", "assessor", "allied health professional", "allopathic", "alternative medicine system", "Authority", "Board", "Chairperson", "chief executive officer", "council", "Council for Homeopathy", "Council for Tibb", "equipment", "Fund", "healthcare establishment", "healthcare professional", "healthcare services", "in-charge of a healthcare establishment", "inspection", "inspection team", "licence", "licensee", "Medical and Dental Council", "medical negligence", "Nursing Council", "notified practices", "patient data", "prescribed", "quack", "registration", "regulations", "rules", "Registration Board", "standards"]
def instr_382_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "5", 4), ("body:2", "37", 36), ("body:2", "14", 13), ("body:24", "23", 22), ("body:47", "34", 33)]
def instr_382_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1965", 883), ("body:2", "ACT-II-1965", 883), ("body:2", "Pharmacy Council of Pakistan Act, 1967", 962), ("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:2", "Pakistan Nursing Council Act, 1973", 962), ("body:4", "ACT-V-1908", 108), ("body:43", "ACT-XLV-1860", 652)]
def instr_382_defRefs : List (String × String × Nat) :=
  []
def instr_382 : Instr :=
  { code := "ACT-XXIII-2018",
    title := "Islamabad Healthcare Regulation Act, 2018 (Act No_ XXIII of 2018)",
    year := 2018,
    sections := instr_382_sections,
    defs := instr_382_defs,
    internalRefs := instr_382_internalRefs,
    externalRefs := instr_382_externalRefs,
    defRefs := instr_382_defRefs }
theorem instr_382_internal : internalFaults instr_382 = [] := by decide +kernel
theorem instr_382_omitted : omittedRefFaults instr_382 = [] := by decide +kernel
theorem instr_382_external : externalFaults statuteIndex instr_382 = [("body:2", "Pharmacy Council of Pakistan Act, 1967"), ("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:2", "Pakistan Nursing Council Act, 1973")] := by decide +kernel
theorem instr_382_defrefs : defRefFaults instr_382 = [] := by decide +kernel

-- ACT-XVII-2010: Islamabad High Court Act, 2010
def instr_383_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:appointed date"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_383_defs : List String :=
  ["appointed date"]
def instr_383_internalRefs : List (String × String × Nat) :=
  []
def instr_383_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:15", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:16", "High Courts (Establishment) Order, 1970", 962)]
def instr_383_defRefs : List (String × String × Nat) :=
  []
def instr_383 : Instr :=
  { code := "ACT-XVII-2010",
    title := "Islamabad High Court Act, 2010",
    year := 2010,
    sections := instr_383_sections,
    defs := instr_383_defs,
    internalRefs := instr_383_internalRefs,
    externalRefs := instr_383_externalRefs,
    defRefs := instr_383_defRefs }
theorem instr_383_internal : internalFaults instr_383 = [] := by decide +kernel
theorem instr_383_omitted : omittedRefFaults instr_383 = [] := by decide +kernel
theorem instr_383_external : externalFaults statuteIndex instr_383 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "the Constitution"), ("body:4", "the Constitution"), ("body:15", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:16", "High Courts (Establishment) Order, 1970")] := by decide +kernel
theorem instr_383_defrefs : defRefFaults instr_383 = [] := by decide +kernel

-- ACT-XVI-2024: Islamabad Nature Conservation and Wildlife Management Act, 2024
def instr_384_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:Animals", "def:Authorised officer", "def:Board", "def:Beard Member", "def:Capture", "def:Court", "def:Exotic Species", "def:Fund", "def:Habitat", "def:Hunting", "def:Humus", "def:indigenous", "def:Invasive species", "def:ICT", "def:National Park", "def:Nature", "def:Plant", "def:Protected Animals", "def:Protected Area", "def:Trophy", "def:Wild Animal", "def:Wildlife"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "scl:(i)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_384_defs : List String :=
  ["Animals", "Authorised officer", "Board", "Beard Member", "Capture", "Court", "Exotic Species", "Fund", "Habitat", "Hunting", "Humus", "indigenous", "Invasive species", "ICT", "National Park", "Nature", "Plant", "Protected Animals", "Protected Area", "Trophy", "Wild Animal", "Wildlife"]
def instr_384_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "3", 2), ("body:2", "34", 33), ("body:2", "11", 10), ("body:2", "12", 11), ("body:25", "12", 11), ("body:25", "13", 12), ("body:25", "14", 13), ("body:25", "16", 15), ("body:25", "16", 15), ("body:25", "16", 15), ("body:25", "16", 15), ("body:25", "17", 16), ("body:25", "18", 17), ("body:25", "19", 18), ("body:25", "20", 19), ("body:25", "21", 20), ("body:26", "27", 26)]
def instr_384_externalRefs : List (String × String × Nat) :=
  [("body:32", "ACT-V-1898", 109)]
def instr_384_defRefs : List (String × String × Nat) :=
  []
def instr_384 : Instr :=
  { code := "ACT-XVI-2024",
    title := "Islamabad Nature Conservation and Wildlife Management Act, 2024",
    year := 2024,
    sections := instr_384_sections,
    defs := instr_384_defs,
    internalRefs := instr_384_internalRefs,
    externalRefs := instr_384_externalRefs,
    defRefs := instr_384_defRefs }
theorem instr_384_internal : internalFaults instr_384 = [] := by decide +kernel
theorem instr_384_omitted : omittedRefFaults instr_384 = [] := by decide +kernel
theorem instr_384_external : externalFaults statuteIndex instr_384 = [] := by decide +kernel
theorem instr_384_defrefs : defRefFaults instr_384 = [] := by decide +kernel

-- ACT-I-2021: Islamabad Real Estate (Regulation and Development) Act, 2020.
def instr_385_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "expl", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zd)", "cl:(ze)", "cl:(zf)", "cl:(zg)", "cl:(zh)", "cl:(zi)", "cl:(zj)", "cl:(zk)", "cl:(zl)", "cl:(zm)", "cl:(zn)", "cl:(zo)", "cl:(zp)", "cl:(zq)", "cl:(zr)", "cl:(zs)", "cl:(zt)", "ss:(2)", "def:Authority", "def:Appraisal or inquiry officer", "def:Advertisement", "def:Agreement for sale", "def:Appellate Tribunal", "def:Government", "def:architect", "def:building", "def:carpet area", "def:exclusive balcony or verandah area", "def:exclusive open terrace area", "def:Chairperson", "def:commencement certificate", "def:common areas", "def:company", "def:corporation", "def:development authority", "def:completion certificate", "def:day", "def:Land owner", "def:development works", "def:engineer", "def:estimated cost of real estate project", "def:external development works", "def:family", "def:garage", "def:immovable property", "def:interest", "def:local authority", "def:Member", "def:Ministry", "def:notification", "def:occupancy certificate", "def:person", "def:planning area", "def:prescribed", "def:project", "def:developer", "def:prospectus", "def:real estate agent", "def:real estate project", "def:regulations", "def:rule", "def:sanctioned plan"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "scl:(v)", "scl:(vi)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "cl:(g)", "cl:(h)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "prov", "expl", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] }]
def instr_385_defs : List String :=
  ["Authority", "Appraisal or inquiry officer", "Advertisement", "Agreement for sale", "Appellate Tribunal", "Government", "architect", "building", "carpet area", "exclusive balcony or verandah area", "exclusive open terrace area", "Chairperson", "commencement certificate", "common areas", "company", "corporation", "development authority", "completion certificate", "day", "Land owner", "development works", "engineer", "estimated cost of real estate project", "external development works", "family", "garage", "immovable property", "interest", "local authority", "Member", "Ministry", "notification", "occupancy certificate", "person", "planning area", "prescribed", "project", "developer", "prospectus", "real estate agent", "real estate project", "regulations", "rule", "sanctioned plan"]
def instr_385_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:7", "5", 4), ("body:7", "5", 4), ("body:9", "3", 2), ("body:10", "9", 8), ("body:11", "5", 4), ("body:11", "4", 3), ("body:11", "14", 14), ("body:25", "23", 24), ("body:25", "27", 28), ("body:44", "4", 3), ("body:55", "52", 53), ("body:55", "53", 54), ("body:55", "57", 58), ("body:62", "61", 62), ("body:83", "77", 78), ("body:83", "78", 79), ("body:83", "10", 9), ("body:84", "4", 3), ("body:84", "6", 5), ("body:84", "11", 10), ("body:84", "11", 10), ("body:84", "11", 10), ("body:84", "30", 31), ("body:84", "32", 33)]
def instr_385_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "Pakistani Partnership Act, 1932", 962), ("body:2", "ACT-XIX-2017", 113), ("body:9", "Islamabad Real Estate Agents and Motor Vehicle Ordinance, 1984", 962), ("body:37", "ACT-V-1908", 108), ("body:38", "ACT-XLV-1860", 652), ("body:38", "ACT-V-1898", 109), ("body:48", "ACT-XIX-2017", 113), ("body:48", "ACT-XXI-1860", 819), ("body:48", "ACT-VII-1925", 811), ("body:49", "ACT-V-1898", 109), ("body:61", "ACT-V-1908", 108), ("body:61", "PO-X-1984", 755), ("body:61", "ACT-V-1908", 108), ("body:64", "ACT-V-1908", 108), ("body:64", "ACT-V-1908", 108), ("body:64", "ACT-XLV-1860", 652), ("body:64", "ACT-V-1898", 109), ("body:73", "ACT-V-1908", 108), ("body:85", "ACT-XLV-1860", 652)]
def instr_385_defRefs : List (String × String × Nat) :=
  []
def instr_385 : Instr :=
  { code := "ACT-I-2021",
    title := "Islamabad Real Estate (Regulation and Development) Act, 2020.",
    year := 2020,
    sections := instr_385_sections,
    defs := instr_385_defs,
    internalRefs := instr_385_internalRefs,
    externalRefs := instr_385_externalRefs,
    defRefs := instr_385_defRefs }
theorem instr_385_internal : internalFaults instr_385 = [] := by decide +kernel
theorem instr_385_omitted : omittedRefFaults instr_385 = [] := by decide +kernel
theorem instr_385_external : externalFaults statuteIndex instr_385 = [("body:2", "Pakistani Partnership Act, 1932"), ("body:9", "Islamabad Real Estate Agents and Motor Vehicle Ordinance, 1984")] := by decide +kernel
theorem instr_385_defrefs : defRefFaults instr_385 = [] := by decide +kernel

-- ORD-XIII-1984: Islamabad Real Estate Agents and Motor Vehicles Dealers (Regulation of Business) Ordinance, 1984
def instr_386_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:motor vehicle", "def:motor vehicles dealer", "def:prescribed", "def:real estate", "def:real estate agent", "def:registering authority", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_386_defs : List String :=
  ["motor vehicle", "motor vehicles dealer", "prescribed", "real estate", "real estate agent", "registering authority", "rules"]
def instr_386_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:6", "5", 4), ("body:6", "4", 3)]
def instr_386_externalRefs : List (String × String × Nat) :=
  []
def instr_386_defRefs : List (String × String × Nat) :=
  []
def instr_386 : Instr :=
  { code := "ORD-XIII-1984",
    title := "Islamabad Real Estate Agents and Motor Vehicles Dealers (Regulation of Business) Ordinance, 1984",
    year := 1984,
    sections := instr_386_sections,
    defs := instr_386_defs,
    internalRefs := instr_386_internalRefs,
    externalRefs := instr_386_externalRefs,
    defRefs := instr_386_defRefs }
theorem instr_386_internal : internalFaults instr_386 = [] := by decide +kernel
theorem instr_386_omitted : omittedRefFaults instr_386 = [] := by decide +kernel
theorem instr_386_external : externalFaults statuteIndex instr_386 = [] := by decide +kernel
theorem instr_386_defrefs : defRefFaults instr_386 = [] := by decide +kernel

-- ORD-IV-2001: Islamabad Rent Restriction Ordinance, 2001
def instr_387_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "cl:(k)", "def:Authority", "def:building", "def:commercial building", "def:Controller", "def:fair rent", "def:family", "def:landlord", "def:Mediation Council", "def:rented land", "def:residential building", "def:tenant", "def:Urban area"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_387_defs : List String :=
  ["Authority", "building", "commercial building", "Controller", "fair rent", "family", "landlord", "Mediation Council", "rented land", "residential building", "tenant", "Urban area"]
def instr_387_internalRefs : List (String × String × Nat) :=
  [("body:2", "16A", 16), ("body:6", "17", 17), ("body:19", "17", 17), ("body:20", "17", 17), ("body:23", "14", 13), ("body:23", "17", 17), ("body:23", "18", 18), ("body:23", "21", 21), ("body:24", "9", 8), ("body:24", "14", 13), ("body:24", "15", 14), ("body:24", "17", 17), ("body:24", "18", 18)]
def instr_387_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 69), ("body:23", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:25", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1898", 109), ("body:32", "West Pakistan Urban Rent Restriction Ordinance, 1959", 962)]
def instr_387_defRefs : List (String × String × Nat) :=
  []
def instr_387 : Instr :=
  { code := "ORD-IV-2001",
    title := "Islamabad Rent Restriction Ordinance, 2001",
    year := 2001,
    sections := instr_387_sections,
    defs := instr_387_defs,
    internalRefs := instr_387_internalRefs,
    externalRefs := instr_387_externalRefs,
    defRefs := instr_387_defRefs }
theorem instr_387_internal : internalFaults instr_387 = [] := by decide +kernel
theorem instr_387_omitted : omittedRefFaults instr_387 = [] := by decide +kernel
theorem instr_387_external : externalFaults statuteIndex instr_387 = [("body:32", "West Pakistan Urban Rent Restriction Ordinance, 1959")] := by decide +kernel
theorem instr_387_defrefs : defRefFaults instr_387 = [] := by decide +kernel

-- ACT-V-2016: Islamabad Subordinate Judiciary Service Tribunal Act, 2016
def instr_388_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Chairman", "def:Government", "def:Member", "def:Member of subordinate judiciary", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_388_defs : List String :=
  ["Chairman", "Government", "Member", "Member of subordinate judiciary", "Tribunal"]
def instr_388_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_388_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-LXXI-1973", 102), ("body:6", "ACT-V-1908", 108), ("body:8", "ACT-IX-1908", 431), ("body:9", "ACT-LXX-1973", 805)]
def instr_388_defRefs : List (String × String × Nat) :=
  []
def instr_388 : Instr :=
  { code := "ACT-V-2016",
    title := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016",
    year := 2016,
    sections := instr_388_sections,
    defs := instr_388_defs,
    internalRefs := instr_388_internalRefs,
    externalRefs := instr_388_externalRefs,
    defRefs := instr_388_defRefs }
theorem instr_388_internal : internalFaults instr_388 = [] := by decide +kernel
theorem instr_388_omitted : omittedRefFaults instr_388 = [] := by decide +kernel
theorem instr_388_external : externalFaults statuteIndex instr_388 = [] := by decide +kernel
theorem instr_388_defrefs : defRefFaults instr_388 = [] := by decide +kernel

-- ORD-LXXIII-2002: Islamabad Transfusion of Safe Blood Ordinance, 2002
def instr_389_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Authority", "def:blood bank", "def:incharge", "def:prescribed", "def:safe blood", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_389_defs : List String :=
  ["Authority", "blood bank", "incharge", "prescribed", "safe blood", "Schedule"]
def instr_389_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:3", "2", 1)]
def instr_389_externalRefs : List (String × String × Nat) :=
  [("body:6", "Medical and Dental Council Ordinance, 1962", 962), ("body:12", "ACT-V-1898", 109)]
def instr_389_defRefs : List (String × String × Nat) :=
  []
def instr_389 : Instr :=
  { code := "ORD-LXXIII-2002",
    title := "Islamabad Transfusion of Safe Blood Ordinance, 2002",
    year := 2002,
    sections := instr_389_sections,
    defs := instr_389_defs,
    internalRefs := instr_389_internalRefs,
    externalRefs := instr_389_externalRefs,
    defRefs := instr_389_defRefs }
theorem instr_389_internal : internalFaults instr_389 = [] := by decide +kernel
theorem instr_389_omitted : omittedRefFaults instr_389 = [] := by decide +kernel
theorem instr_389_external : externalFaults statuteIndex instr_389 = [("body:6", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_389_defrefs : defRefFaults instr_389 = [] := by decide +kernel

-- ACT-I-2024: Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024
def instr_390_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:Chairperson", "def:Commission", "def:Company", "def:Constituent Unit", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:IUHT", "def:Patron", "def:Prescribed", "def:Principal", "def:Pro Vice Chancellor", "def:Search Committee", "def:Rules", "def:Teacher", "def:University", "def:Vice Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(8)", "ss:(9)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(10)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(3)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_390_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Chairperson", "Commission", "Company", "Constituent Unit", "Dean", "Department", "Director", "Faculty", "Government", "IUHT", "Patron", "Prescribed", "Principal", "Pro Vice Chancellor", "Search Committee", "Rules", "Teacher", "University", "Vice Chancellor"]
def instr_390_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 23)]
def instr_390_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311)]
def instr_390_defRefs : List (String × String × Nat) :=
  []
def instr_390 : Instr :=
  { code := "ACT-I-2024",
    title := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024",
    year := 2024,
    sections := instr_390_sections,
    defs := instr_390_defs,
    internalRefs := instr_390_internalRefs,
    externalRefs := instr_390_externalRefs,
    defRefs := instr_390_defRefs }
theorem instr_390_internal : internalFaults instr_390 = [] := by decide +kernel
theorem instr_390_omitted : omittedRefFaults instr_390 = [] := by decide +kernel
theorem instr_390_external : externalFaults statuteIndex instr_390 = [] := by decide +kernel
theorem instr_390_defrefs : defRefFaults instr_390 = [] := by decide +kernel

-- ORD-CII-2002: Islambad Capital Territory Local Government Elections Ordinance, 2002
def instr_391_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_391_defs : List String :=
  []
def instr_391_internalRefs : List (String × String × Nat) :=
  []
def instr_391_externalRefs : List (String × String × Nat) :=
  [("body:2", "Islamabad Capital Territory Local Government Elections Ordinance, 2002", 962)]
def instr_391_defRefs : List (String × String × Nat) :=
  []
def instr_391 : Instr :=
  { code := "ORD-CII-2002",
    title := "Islambad Capital Territory Local Government Elections Ordinance, 2002",
    year := 2002,
    sections := instr_391_sections,
    defs := instr_391_defs,
    internalRefs := instr_391_internalRefs,
    externalRefs := instr_391_externalRefs,
    defRefs := instr_391_defRefs }
theorem instr_391_internal : internalFaults instr_391 = [] := by decide +kernel
theorem instr_391_omitted : omittedRefFaults instr_391 = [] := by decide +kernel
theorem instr_391_external : externalFaults statuteIndex instr_391 = [("body:2", "Islamabad Capital Territory Local Government Elections Ordinance, 2002")] := by decide +kernel
theorem instr_391_defrefs : defRefFaults instr_391 = [] := by decide +kernel

-- ORD-VI-1978: Islamic Development Bank Ordinance, 1978
def instr_392_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Agreement", "def:Article", "def:Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)"] }]
def instr_392_defs : List String :=
  ["Agreement", "Article", "Bank"]
def instr_392_internalRefs : List (String × String × Nat) :=
  []
def instr_392_externalRefs : List (String × String × Nat) :=
  []
def instr_392_defRefs : List (String × String × Nat) :=
  []
def instr_392 : Instr :=
  { code := "ORD-VI-1978",
    title := "Islamic Development Bank Ordinance, 1978",
    year := 1978,
    sections := instr_392_sections,
    defs := instr_392_defs,
    internalRefs := instr_392_internalRefs,
    externalRefs := instr_392_externalRefs,
    defRefs := instr_392_defRefs }
theorem instr_392_internal : internalFaults instr_392 = [] := by decide +kernel
theorem instr_392_omitted : omittedRefFaults instr_392 = [] := by decide +kernel
theorem instr_392_external : externalFaults statuteIndex instr_392 = [] := by decide +kernel
theorem instr_392_defrefs : defRefFaults instr_392 = [] := by decide +kernel

-- ORD-III-1961: Jammu and Kashmir (Administration of property) Ordinance, 1961
def instr_393_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "3B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "3C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "5B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5C", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_393_defs : List String :=
  []
def instr_393_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3", "6", 11), ("body:3A", "3", 2), ("body:3B", "3A", 3), ("body:3C", "3B", 4), ("body:4", "3", 2), ("body:4", "6", 11), ("body:5", "6", 11), ("body:5B", "2", 1), ("body:6", "3", 2), ("body:6", "4", 6), ("body:7", "4", 6)]
def instr_393_externalRefs : List (String × String × Nat) :=
  [("body:3B", "ACT-V-1908", 108), ("body:5A", "ACT-XLV-1860", 652)]
def instr_393_defRefs : List (String × String × Nat) :=
  []
def instr_393 : Instr :=
  { code := "ORD-III-1961",
    title := "Jammu and Kashmir (Administration of property) Ordinance, 1961",
    year := 1961,
    sections := instr_393_sections,
    defs := instr_393_defs,
    internalRefs := instr_393_internalRefs,
    externalRefs := instr_393_externalRefs,
    defRefs := instr_393_defRefs }
theorem instr_393_internal : internalFaults instr_393 = [] := by decide +kernel
theorem instr_393_omitted : omittedRefFaults instr_393 = [] := by decide +kernel
theorem instr_393_external : externalFaults statuteIndex instr_393 = [] := by decide +kernel
theorem instr_393_defrefs : defRefFaults instr_393 = [] := by decide +kernel

-- ACT-XVIII-1850: Judicial Officers´ Protection Act, 1850
def instr_394_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] }]
def instr_394_defs : List String :=
  []
def instr_394_internalRefs : List (String × String × Nat) :=
  []
def instr_394_externalRefs : List (String × String × Nat) :=
  []
def instr_394_defRefs : List (String × String × Nat) :=
  []
def instr_394 : Instr :=
  { code := "ACT-XVIII-1850",
    title := "Judicial Officers´ Protection Act, 1850",
    year := 1850,
    sections := instr_394_sections,
    defs := instr_394_defs,
    internalRefs := instr_394_internalRefs,
    externalRefs := instr_394_externalRefs,
    defRefs := instr_394_defRefs }
theorem instr_394_internal : internalFaults instr_394 = [] := by decide +kernel
theorem instr_394_omitted : omittedRefFaults instr_394 = [] := by decide +kernel
theorem instr_394_external : externalFaults statuteIndex instr_394 = [] := by decide +kernel
theorem instr_394_defrefs : defRefFaults instr_394 = [] := by decide +kernel

-- ORD-XXXI-1983: Jute (Repeal) Ordinance, 1983
def instr_395_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_395_defs : List String :=
  []
def instr_395_internalRefs : List (String × String × Nat) :=
  []
def instr_395_externalRefs : List (String × String × Nat) :=
  [("body:2", "Jute Ordinance, 1962", 962)]
def instr_395_defRefs : List (String × String × Nat) :=
  []
def instr_395 : Instr :=
  { code := "ORD-XXXI-1983",
    title := "Jute (Repeal) Ordinance, 1983",
    year := 1983,
    sections := instr_395_sections,
    defs := instr_395_defs,
    internalRefs := instr_395_internalRefs,
    externalRefs := instr_395_externalRefs,
    defRefs := instr_395_defRefs }
theorem instr_395_internal : internalFaults instr_395 = [] := by decide +kernel
theorem instr_395_omitted : omittedRefFaults instr_395 = [] := by decide +kernel
theorem instr_395_external : externalFaults statuteIndex instr_395 = [("body:2", "Jute Ordinance, 1962")] := by decide +kernel
theorem instr_395_defrefs : defRefFaults instr_395 = [] := by decide +kernel

-- ACT-XXII-2018: Juvenile Justice System Act, 2018
def instr_396_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "expl", "def:best interest of the child", "def:child", "def:Code", "def:diversion", "def:Government", "def:heinous offence", "def:juvenile", "def:Juvenile Court", "def:Juvenile Justice Committee", "def:Juvenile Rehabilitation Centre", "def:Juvenile offender", "def:major offence", "def:medical officer", "def:minor offence", "def:observation home", "def:prescribed", "def:probation officer", "def:suitable person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "expl", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_396_defs : List String :=
  ["best interest of the child", "child", "Code", "diversion", "Government", "heinous offence", "juvenile", "Juvenile Court", "Juvenile Justice Committee", "Juvenile Rehabilitation Centre", "Juvenile offender", "major offence", "medical officer", "minor offence", "observation home", "prescribed", "probation officer", "suitable person"]
def instr_396_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "10", 9), ("body:5", "9", 8), ("body:15", "14", 13), ("body:21", "20", 19)]
def instr_396_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ORD-XLV-1960", 723), ("body:25", "Juvenile Justice System Ordinance, 2000", 962)]
def instr_396_defRefs : List (String × String × Nat) :=
  []
def instr_396 : Instr :=
  { code := "ACT-XXII-2018",
    title := "Juvenile Justice System Act, 2018",
    year := 2018,
    sections := instr_396_sections,
    defs := instr_396_defs,
    internalRefs := instr_396_internalRefs,
    externalRefs := instr_396_externalRefs,
    defRefs := instr_396_defRefs }
theorem instr_396_internal : internalFaults instr_396 = [] := by decide +kernel
theorem instr_396_omitted : omittedRefFaults instr_396 = [] := by decide +kernel
theorem instr_396_external : externalFaults statuteIndex instr_396 = [("body:25", "Juvenile Justice System Ordinance, 2000")] := by decide +kernel
theorem instr_396_defrefs : defRefFaults instr_396 = [] := by decide +kernel

-- ACT-XXVII-2023: Kalam Bibi International Women Institute Bannu Act, 2023
def instr_397_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chairman", "def:Chairperson", "def:Chancellor", "def:Commission", "def:Controller of Examinations", "def:constituent institution", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Government", "def:Institute", "def:Institute teacher", "def:prescribed", "def:Pro-Chancellor", "def:registered Graduate", "def:Registrar", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Secretariat", "def:Senate", "def:Rules", "def:Syndicate", "def:teachers", "def:Treasurer", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(4)"] }]
def instr_397_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chairman", "Chairperson", "Chancellor", "Commission", "Controller of Examinations", "constituent institution", "Dean", "department", "Director", "Faculty", "Government", "Institute", "Institute teacher", "prescribed", "Pro-Chancellor", "registered Graduate", "Registrar", "Representation Committees", "Review Panel", "Search Committee", "Secretariat", "Senate", "Rules", "Syndicate", "teachers", "Treasurer", "Vice-Chancellor"]
def instr_397_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 19), ("body:2", "28", 27), ("body:2", "13", 12), ("body:2", "12", 11), ("body:4", "20", 19), ("body:10", "28", 27), ("body:10", "18", 17), ("body:21", "28", 27), ("body:24", "28", 27), ("body:26", "28", 27), ("body:28", "21", 20), ("body:28", "24", 23), ("body:28", "26", 25), ("body:31", "8", 7), ("body:44", "26", 25)]
def instr_397_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:25", "ACT-II-1882", 882), ("body:38", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:39", "ACT-XIX-1925", 734)]
def instr_397_defRefs : List (String × String × Nat) :=
  []
def instr_397 : Instr :=
  { code := "ACT-XXVII-2023",
    title := "Kalam Bibi International Women Institute Bannu Act, 2023",
    year := 2023,
    sections := instr_397_sections,
    defs := instr_397_defs,
    internalRefs := instr_397_internalRefs,
    externalRefs := instr_397_externalRefs,
    defRefs := instr_397_defRefs }
theorem instr_397_internal : internalFaults instr_397 = [] := by decide +kernel
theorem instr_397_omitted : omittedRefFaults instr_397 = [] := by decide +kernel
theorem instr_397_external : externalFaults statuteIndex instr_397 = [("body:38", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_397_defrefs : defRefFaults instr_397 = [] := by decide +kernel

-- ORD-XVII-1999: Karachi Electric Supply Corporation (Removal from Service) Ordinance, 1999
def instr_398_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] }]
def instr_398_defs : List String :=
  []
def instr_398_internalRefs : List (String × String × Nat) :=
  []
def instr_398_externalRefs : List (String × String × Nat) :=
  []
def instr_398_defRefs : List (String × String × Nat) :=
  []
def instr_398 : Instr :=
  { code := "ORD-XVII-1999",
    title := "Karachi Electric Supply Corporation (Removal from Service) Ordinance, 1999",
    year := 1999,
    sections := instr_398_sections,
    defs := instr_398_defs,
    internalRefs := instr_398_internalRefs,
    externalRefs := instr_398_externalRefs,
    defRefs := instr_398_defRefs }
theorem instr_398_internal : internalFaults instr_398 = [] := by decide +kernel
theorem instr_398_omitted : omittedRefFaults instr_398 = [] := by decide +kernel
theorem instr_398_external : externalFaults statuteIndex instr_398 = [] := by decide +kernel
theorem instr_398_defrefs : defRefFaults instr_398 = [] := by decide +kernel

-- ACT-LVII-1952: Karachi Electricity Control Act, 1952
def instr_399_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_399_defs : List String :=
  []
def instr_399_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:6", "3", 2), ("body:7", "3", 2)]
def instr_399_externalRefs : List (String × String × Nat) :=
  [("body:1", "Sind Electricity Control Act, 1947", 962), ("body:2", "ACT-IX-1910", 198), ("body:5", "Sind Electricity Control Act, 1947", 962), ("body:7", "Sind Electricity Control Act, 1947", 962), ("body:11", "ACT-IX-1910", 198), ("body:12", "Sind Electricity Control Act, 1947", 962)]
def instr_399_defRefs : List (String × String × Nat) :=
  []
def instr_399 : Instr :=
  { code := "ACT-LVII-1952",
    title := "Karachi Electricity Control Act, 1952",
    year := 1952,
    sections := instr_399_sections,
    defs := instr_399_defs,
    internalRefs := instr_399_internalRefs,
    externalRefs := instr_399_externalRefs,
    defRefs := instr_399_defRefs }
theorem instr_399_internal : internalFaults instr_399 = [] := by decide +kernel
theorem instr_399_omitted : omittedRefFaults instr_399 = [] := by decide +kernel
theorem instr_399_external : externalFaults statuteIndex instr_399 = [("body:1", "Sind Electricity Control Act, 1947"), ("body:5", "Sind Electricity Control Act, 1947"), ("body:7", "Sind Electricity Control Act, 1947"), ("body:12", "Sind Electricity Control Act, 1947")] := by decide +kernel
theorem instr_399_defrefs : defRefFaults instr_399 = [] := by decide +kernel

-- ACT-XXVII-1953: Karachi Essential Articles (Price Control and Antl-Hoarding) Act, 1953
def instr_400_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Commissioner", "def:essential article", "def:notification", "def:prescribed", "def:retailer", "def:trader", "def:wholesaler"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_400_defs : List String :=
  ["Commissioner", "essential article", "notification", "prescribed", "retailer", "trader", "wholesaler"]
def instr_400_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:7", "3", 2)]
def instr_400_externalRefs : List (String × String × Nat) :=
  [("body:2", "Essential Supplies (Temporary Powers) Act, 1946", 962), ("body:13", "Hoarding and Black Market Act, 1948", 962), ("body:15", "ACT-XLV-1860", 652), ("body:18", "Karachi Essential Articles (Price Control and Anti-Hoarding) Ordinance, 1953", 962)]
def instr_400_defRefs : List (String × String × Nat) :=
  []
def instr_400 : Instr :=
  { code := "ACT-XXVII-1953",
    title := "Karachi Essential Articles (Price Control and Antl-Hoarding) Act, 1953",
    year := 1953,
    sections := instr_400_sections,
    defs := instr_400_defs,
    internalRefs := instr_400_internalRefs,
    externalRefs := instr_400_externalRefs,
    defRefs := instr_400_defRefs }
theorem instr_400_internal : internalFaults instr_400 = [] := by decide +kernel
theorem instr_400_omitted : omittedRefFaults instr_400 = [] := by decide +kernel
theorem instr_400_external : externalFaults statuteIndex instr_400 = [("body:2", "Essential Supplies (Temporary Powers) Act, 1946"), ("body:13", "Hoarding and Black Market Act, 1948"), ("body:18", "Karachi Essential Articles (Price Control and Anti-Hoarding) Ordinance, 1953")] := by decide +kernel
theorem instr_400_defrefs : defRefFaults instr_400 = [] := by decide +kernel

-- ACT-LXV-1950: Karachi Hotels and Lodging-houses (Control) Act, 1950
def instr_401_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:fair rate", "def:guest", "def:Hotel or Lodging-house", "def:manager of a hotel", "def:owner of a lodging-house", "def:prescribed", "def:public rooms", "def:service"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_401_defs : List String :=
  ["fair rate", "guest", "Hotel or Lodging-house", "manager of a hotel", "owner of a lodging-house", "prescribed", "public rooms", "service"]
def instr_401_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:12", "5", 4), ("body:12", "6", 5), ("body:12", "7", 6), ("body:12", "11", 10), ("body:13", "11", 10), ("body:13", "9", 8), ("body:13", "9", 8), ("body:14", "5", 4), ("body:14", "6", 5), ("body:14", "7", 6), ("body:14", "9", 8), ("body:15", "4", 3), ("body:16", "8", 7), ("body:17", "9", 8), ("body:18", "6", 5), ("body:18", "7", 6), ("body:19", "16", 15), ("body:19", "17", 16), ("body:19", "18", 17), ("body:22", "8", 7), ("body:22", "9", 8), ("body:22", "7", 6), ("body:22", "9", 8)]
def instr_401_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 652)]
def instr_401_defRefs : List (String × String × Nat) :=
  []
def instr_401 : Instr :=
  { code := "ACT-LXV-1950",
    title := "Karachi Hotels and Lodging-houses (Control) Act, 1950",
    year := 1950,
    sections := instr_401_sections,
    defs := instr_401_defs,
    internalRefs := instr_401_internalRefs,
    externalRefs := instr_401_externalRefs,
    defRefs := instr_401_defRefs }
theorem instr_401_internal : internalFaults instr_401 = [] := by decide +kernel
theorem instr_401_omitted : omittedRefFaults instr_401 = [] := by decide +kernel
theorem instr_401_external : externalFaults statuteIndex instr_401 = [] := by decide +kernel
theorem instr_401_defrefs : defRefFaults instr_401 = [] := by decide +kernel

-- ORD-LXXXIV-2002: Karachi Port Security Force Ordinance, 2002
def instr_402_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "def:Board", "def:Chairman", "def:Commandant", "def:custody", "def:Deputy Commandant", "def:Force", "def:Magistrate", "def:member", "def:officer", "def:Port Area", "def:prescribed", "def:Regulation", "def:Rules", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_402_defs : List String :=
  ["Board", "Chairman", "Commandant", "custody", "Deputy Commandant", "Force", "Magistrate", "member", "officer", "Port Area", "prescribed", "Regulation", "Rules", "Schedule"]
def instr_402_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "4", 3), ("body:2", "3", 2), ("body:5", "6", 5), ("body:5", "4", 3), ("body:6", "5", 4)]
def instr_402_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1886-2", 402), ("body:2", "ACT-VI-1886-2", 402), ("body:3", "ACT-XI-1952", 410), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:8", "ACT-IV-1969", 150), ("body:8", "PO-22-2002", 691), ("body:8", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-XLV-1860", 652), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-XI-1952", 410), ("body:14", "ACT-V-1898", 109), ("body:15", "ACT-V-1898", 109), ("body:15", "ACT-V-1898", 109)]
def instr_402_defRefs : List (String × String × Nat) :=
  []
def instr_402 : Instr :=
  { code := "ORD-LXXXIV-2002",
    title := "Karachi Port Security Force Ordinance, 2002",
    year := 2002,
    sections := instr_402_sections,
    defs := instr_402_defs,
    internalRefs := instr_402_internalRefs,
    externalRefs := instr_402_externalRefs,
    defRefs := instr_402_defRefs }
theorem instr_402_internal : internalFaults instr_402 = [] := by decide +kernel
theorem instr_402_omitted : omittedRefFaults instr_402 = [] := by decide +kernel
theorem instr_402_external : externalFaults statuteIndex instr_402 = [("body:7", "Industrial Relations Ordinance, 1969"), ("body:7", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_402_defrefs : defRefFaults instr_402 = [] := by decide +kernel

end PkLaw.Gen
