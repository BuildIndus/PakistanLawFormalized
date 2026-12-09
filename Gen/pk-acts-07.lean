-- shard-weight: 89734 heavy=false
-- Generated shard pk-acts-07 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXII-2022, ACT-XXI-1972, ORD-LI-1960, ACT-XXV-1934, ACT-XIII-1855, ACT-LXVIII-1975, ACT-IV-2007, ACT-IV-2007-2, PO-3-2025, ACT-II-2014, ACT-II-1969, PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026, ACT-IV-2020, ORD-LIV-1965, ACT-VIII-1975, ACT-XXVIII-1997, ACT-LXII-1975, ACT-XIV-2013, ACT-LXV-2023, ACT-XXXIV-2021, ORD-XLV-1977, ACT-X-1976, ORD-CXX-2002, ORD-CXIX-2002, ACT-IV-2024, ACT-LXXVII-1976, ACT-XVII-1878, ORD-XXV-2001, ORD-XLVI-2001, ACT-XXXI-2016, ACT-VI-2005, ACT-IV-1897, ORD-XXIX-1977, ORD-XXVII-1978, ACT-XXX-2018, ACT-LXXIX-1975, ORD-L-2001, ACT-XXII-1972, ACT-IV-1998, ACT-VII-1947, ACT-XXXV-2022, ACT-XLII-1976, ACT-XXXI-1946, ACT-XVI-1927, ORD-LXXXVIII-2002, ORD-XXVI-1959, ACT-LX-1973, ACT-XIV-2016, ACT-XI-2016, ACT-IV-2015, ACT-X-1897, ACT-XIV-2011, ACT-XIV-1936, ACT-XVIII-2020, ACT-XVI-2026, ACT-XIII-1899, ACT-XVII-2013, ACT-IV-1899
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

-- ACT-XXII-2022: Export-Import Bank of Pakistan Act, 2022
def instr_238_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xia)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Bank", "def:Board", "def:chairman", "def:director", "def:entity", "def:equity participation", "def:foreign agencies", "def:independent director", "def:international trade", "def:international trade schemes", "def:person", "def:prescribed", "def:President", "def:prudential regulations", "def:regulations", "def:rules", "def:security interest", "def:SOE Act", "def:State Bank", "def:trade credit insurance", "def:trade financing", "def:trade investment", "def:trade services"] },
   { ctx := "body", label := "2A", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_238_defs : List String :=
  ["Bank", "Board", "chairman", "director", "entity", "equity participation", "foreign agencies", "independent director", "international trade", "international trade schemes", "person", "prescribed", "President", "prudential regulations", "regulations", "rules", "security interest", "SOE Act", "State Bank", "trade credit insurance", "trade financing", "trade investment", "trade services"]
def instr_238_internalRefs : List (String × String × Nat) :=
  [("body:1", "35", 35), ("body:1", "36", 36), ("body:2", "3", 3), ("body:2", "15", 15), ("body:2", "41", 41), ("body:2", "40", 40), ("body:2A", "26", 26), ("body:11", "17", 17), ("body:12", "11", 11), ("body:12", "41", 41), ("body:17", "19", 19), ("body:22", "20", 20), ("body:22", "21", 21), ("body:26", "27", 27), ("body:31", "30", 30), ("body:31", "31", 31)]
def instr_238_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1950", 332), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "ACT-XXXIX-1950", 332), ("body:2", "ACT-XXVI-1881", 548), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-VII-2023", 836), ("body:2", "ACT-XXXIII-1956", 833), ("body:4", "ORD-LVII-1962", 49), ("body:5", "ACT-XIX-2017", 113), ("body:27", "ORD-LVII-1962", 49), ("body:27", "ACT-VII-1947", 276), ("body:31", "Chartered Accountants Ordinance, 1961", 962), ("body:31", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-II-1899", 829), ("body:36", "Wealth Tax Act, 1963", 962), ("body:36", "ORD-XLIX-2001", 333), ("body:36", "ACT-VII-1990", 796), ("body:36", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:42", "ORD-LVII-1962", 49), ("body:42", "ACT-XIX-2017", 113)]
def instr_238_defRefs : List (String × String × Nat) :=
  []
def instr_238 : Instr :=
  { code := "ACT-XXII-2022",
    title := "Export-Import Bank of Pakistan Act, 2022",
    year := 2022,
    sections := instr_238_sections,
    defs := instr_238_defs,
    internalRefs := instr_238_internalRefs,
    externalRefs := instr_238_externalRefs,
    defRefs := instr_238_defRefs }
theorem instr_238_internal : internalFaults instr_238 = [] := by decide +kernel
theorem instr_238_omitted : omittedRefFaults instr_238 = [] := by decide +kernel
theorem instr_238_external : externalFaults statuteIndex instr_238 = [("body:31", "Chartered Accountants Ordinance, 1961"), ("body:31", "the Constitution of the Islamic Republic of Pakistan"), ("body:36", "Wealth Tax Act, 1963")] := by decide +kernel
theorem instr_238_defrefs : defRefFaults instr_238 = [] := by decide +kernel

-- ACT-XXI-1972: Extradition Act, 1972
def instr_239_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "def:extradition offence", "def:extradition treaty", "def:foreign State", "def:fugitive offender", "def:prescribed", "def:treaty State"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] }]
def instr_239_defs : List String :=
  ["extradition offence", "extradition treaty", "foreign State", "fugitive offender", "prescribed", "treaty State"]
def instr_239_internalRefs : List (String × String × Nat) :=
  [("body:1", "3", 2), ("body:1", "4", 3), ("body:2", "4", 3), ("body:7", "6", 5), ("body:8", "7", 6), ("body:10", "8", 7), ("body:11", "10", 9), ("body:16", "15", 14), ("body:17", "15", 14)]
def instr_239_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-V-1898", 109)]
def instr_239_defRefs : List (String × String × Nat) :=
  []
def instr_239 : Instr :=
  { code := "ACT-XXI-1972",
    title := "Extradition Act, 1972",
    year := 1972,
    sections := instr_239_sections,
    defs := instr_239_defs,
    internalRefs := instr_239_internalRefs,
    externalRefs := instr_239_externalRefs,
    defRefs := instr_239_defRefs }
theorem instr_239_internal : internalFaults instr_239 = [] := by decide +kernel
theorem instr_239_omitted : omittedRefFaults instr_239 = [] := by decide +kernel
theorem instr_239_external : externalFaults statuteIndex instr_239 = [] := by decide +kernel
theorem instr_239_defrefs : defRefFaults instr_239 = [] := by decide +kernel

-- ORD-LI-1960: Eye Surgery (Restriction) ordinance, 1960
def instr_240_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "def:complete blindness", "def:eye surgery", "def:partial blindness", "def:registered medical practitioner"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_240_defs : List String :=
  ["complete blindness", "eye surgery", "partial blindness", "registered medical practitioner"]
def instr_240_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:5", "4", 3)]
def instr_240_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 109)]
def instr_240_defRefs : List (String × String × Nat) :=
  []
def instr_240 : Instr :=
  { code := "ORD-LI-1960",
    title := "Eye Surgery (Restriction) ordinance, 1960",
    year := 1960,
    sections := instr_240_sections,
    defs := instr_240_defs,
    internalRefs := instr_240_internalRefs,
    externalRefs := instr_240_externalRefs,
    defRefs := instr_240_defRefs }
theorem instr_240_internal : internalFaults instr_240 = [] := by decide +kernel
theorem instr_240_omitted : omittedRefFaults instr_240 = [] := by decide +kernel
theorem instr_240_external : externalFaults statuteIndex instr_240 = [] := by decide +kernel
theorem instr_240_defrefs : defRefFaults instr_240 = [] := by decide +kernel

-- ACT-XXV-1934: Factories Act, 1934
def instr_241_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "prov", "cl:(m)", "cl:(n)", "def:adolescent", "def:adult", "def:child", "def:day", "def:week", "def:power", "def:manufacturing process", "def:worker", "def:factory", "def:machinery", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["cl:(b)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "24A", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33D", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "33E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33F", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33G", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "33I", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33J", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33K", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33L", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33M", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33N", omitted := false, subs := [] },
   { ctx := "body", label := "33P", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "33Q", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "49A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "49C", omitted := false, subs := [] },
   { ctx := "body", label := "49D", omitted := false, subs := [] },
   { ctx := "body", label := "49E", omitted := false, subs := [] },
   { ctx := "body", label := "49F", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49G", omitted := false, subs := [] },
   { ctx := "body", label := "49H", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49I", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "59A", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov"] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(g)", "prov"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := true, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] }]
def instr_241_defs : List String :=
  ["adolescent", "adult", "child", "day", "week", "power", "manufacturing process", "worker", "factory", "machinery", "prescribed"]
def instr_241_internalRefs : List (String × String × Nat) :=
  [("body:5", "2", 1), ("body:7A", "14", 14), ("body:7A", "15", 15), ("body:7A", "16", 16), ("body:7A", "17", 17), ("body:7A", "18", 18), ("body:7A", "21", 21), ("body:7A", "22", 22), ("body:7A", "23", 23), ("body:7A", "25", 27), ("body:7A", "33Q", 50), ("body:11", "5", 4), ("body:19", "15", 15), ("body:26", "27", 29), ("body:27", "26", 28), ("body:33P", "33I", 43), ("body:33P", "33M", 47), ("body:35A", "35", 52), ("body:38", "37", 55), ("body:39", "76", 104), ("body:39", "34", 51), ("body:39", "35", 52), ("body:39", "36", 54), ("body:39", "37", 55), ("body:39", "38", 56), ("body:40", "39", 57), ("body:42", "39", 57), ("body:42", "41", 59), ("body:42", "39", 57), ("body:42", "41", 59), ("body:43", "34", 51), ("body:43", "35", 52), ("body:43", "36", 54), ("body:43", "37", 55), ("body:43", "38", 56), ("body:43", "34", 51), ("body:43", "36", 54), ("body:43", "37", 55), ("body:43", "38", 56), ("body:43", "37", 55), ("body:43", "34", 51), ("body:43", "36", 54), ("body:43", "37", 55), ("body:43", "38", 56), ("body:43", "34", 51), ("body:43", "35", 52), ("body:43", "36", 54), ("body:43", "37", 55), ("body:43", "38", 56), ("body:43", "35", 52), ("body:43", "35", 52), ("body:43", "35", 52), ("body:43", "37", 55), ("body:43", "35", 52), ("body:43", "39", 57), ("body:43", "40", 58), ("body:44", "39", 57), ("body:44", "40", 58), ("body:44", "34", 51), ("body:44", "35", 52), ("body:44", "36", 54), ("body:44", "37", 55), ("body:44", "38", 56), ("body:44", "39", 57), ("body:44", "40", 58), ("body:44", "43", 61), ("body:45", "36", 54), ("body:49B", "35", 52), ("body:49B", "49C", 70), ("body:49B", "35", 52), ("body:49C", "35", 52), ("body:49C", "49B", 69), ("body:49D", "49B", 69), ("body:49I", "35", 52), ("body:51", "52", 79), ("body:52", "12", 12), ("body:53", "52", 79), ("body:53", "52", 79), ("body:54", "35", 52), ("body:55", "76", 104), ("body:55", "39", 57), ("body:55", "54", 81), ("body:55", "40", 58), ("body:56", "52", 79), ("body:57", "55", 82), ("body:57", "56", 83), ("body:58", "12", 12), ("body:59", "52", 79), ("body:60", "13", 13), ("body:60", "33J", 44), ("body:60", "33J", 44), ("body:60", "33Q", 50), ("body:60", "34", 51), ("body:60", "38", 56), ("body:60", "49", 67), ("body:60", "43", 61), ("body:60", "44", 62), ("body:60", "45", 63), ("body:60", "38", 56), ("body:60", "49", 67), ("body:60", "39", 57), ("body:60", "41", 59), ("body:60", "39", 57), ("body:60", "41", 59), ("body:60", "47", 65), ("body:60", "41", 59), ("body:60", "44", 62), ("body:60", "47", 65), ("body:60", "50", 77), ("body:60", "51", 78), ("body:60", "54", 81), ("body:60", "55", 82), ("body:60", "57", 84), ("body:60", "58", 85), ("body:60", "55", 82), ("body:60", "56", 83), ("body:60", "59", 86), ("body:60", "49B", 69), ("body:60", "49C", 70), ("body:60", "49D", 71), ("body:60", "49F", 73), ("body:61", "60", 88), ("body:62", "9", 9), ("body:63", "11", 11), ("body:65", "77", 105), ("body:67", "52", 79), ("body:69", "76", 104), ("body:74", "66", 94), ("body:74", "66", 94), ("body:74", "67", 95), ("body:75", "62", 90), ("body:75", "64", 92)]
def instr_241_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 469), ("body:9", "Factories (Amendment) Ordinance, 1972", 962), ("body:10", "ACT-XLV-1860", 652), ("body:18", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:18", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:30", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:31", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:49C", "ACT-IV-1936", 678), ("body:59A", "Employment of Children Act, 1938", 962), ("body:79", "ACT-X-1897", 287)]
def instr_241_defRefs : List (String × String × Nat) :=
  []
def instr_241 : Instr :=
  { code := "ACT-XXV-1934",
    title := "Factories Act, 1934",
    year := 1934,
    sections := instr_241_sections,
    defs := instr_241_defs,
    internalRefs := instr_241_internalRefs,
    externalRefs := instr_241_externalRefs,
    defRefs := instr_241_defRefs }
theorem instr_241_internal : internalFaults instr_241 = [] := by decide +kernel
theorem instr_241_omitted : omittedRefFaults instr_241 = [] := by decide +kernel
theorem instr_241_external : externalFaults statuteIndex instr_241 = [("body:9", "Factories (Amendment) Ordinance, 1972"), ("body:18", "Labour Laws (Amendment) Ordinance, 1972"), ("body:18", "Labour Laws (Amendment) Ordinance, 1972"), ("body:30", "Labour Laws (Amendment) Ordinance, 1972"), ("body:31", "Labour Laws (Amendment) Ordinance, 1972"), ("body:59A", "Employment of Children Act, 1938")] := by decide +kernel
theorem instr_241_defrefs : defRefFaults instr_241 = [] := by decide +kernel

-- ACT-XIII-1855: Fatal Accidents Act, 1855
def instr_242_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["def:parent", "def:child"] }]
def instr_242_defs : List String :=
  ["parent", "child"]
def instr_242_internalRefs : List (String × String × Nat) :=
  []
def instr_242_externalRefs : List (String × String × Nat) :=
  []
def instr_242_defRefs : List (String × String × Nat) :=
  []
def instr_242 : Instr :=
  { code := "ACT-XIII-1855",
    title := "Fatal Accidents Act, 1855",
    year := 1855,
    sections := instr_242_sections,
    defs := instr_242_defs,
    internalRefs := instr_242_internalRefs,
    externalRefs := instr_242_externalRefs,
    defRefs := instr_242_defRefs }
theorem instr_242_internal : internalFaults instr_242 = [] := by decide +kernel
theorem instr_242_omitted : omittedRefFaults instr_242 = [] := by decide +kernel
theorem instr_242_external : externalFaults statuteIndex instr_242 = [] := by decide +kernel
theorem instr_242_defrefs : defRefFaults instr_242 = [] := by decide +kernel

-- ACT-LXVIII-1975: Federal Board of Intermediate and Secondary Education Act, 1975
def instr_243_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Board", "def:Chairman", "def:college", "def:committee", "def:head of an institution", "def:headmistress", "def:institution", "def:Intermediate college", "def:Intermediate education", "def:prescribed", "def:principal", "def:school", "def:regulations", "def:Secondary education", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(h)", "cl:(g)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(7)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] }]
def instr_243_defs : List String :=
  ["Board", "Chairman", "college", "committee", "head of an institution", "headmistress", "institution", "Intermediate college", "Intermediate education", "prescribed", "principal", "school", "regulations", "Secondary education", "Secretary"]
def instr_243_internalRefs : List (String × String × Nat) :=
  []
def instr_243_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-II-1924", 65), ("body:16", "ACT-XIX-1925", 734)]
def instr_243_defRefs : List (String × String × Nat) :=
  []
def instr_243 : Instr :=
  { code := "ACT-LXVIII-1975",
    title := "Federal Board of Intermediate and Secondary Education Act, 1975",
    year := 1975,
    sections := instr_243_sections,
    defs := instr_243_defs,
    internalRefs := instr_243_internalRefs,
    externalRefs := instr_243_externalRefs,
    defRefs := instr_243_defRefs }
theorem instr_243_internal : internalFaults instr_243 = [] := by decide +kernel
theorem instr_243_omitted : omittedRefFaults instr_243 = [] := by decide +kernel
theorem instr_243_external : externalFaults statuteIndex instr_243 = [] := by decide +kernel
theorem instr_243_defrefs : defRefFaults instr_243 = [] := by decide +kernel

-- ACT-IV-2007: Federal Board of Revenue Act, 2007
def instr_244_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "scl:(i)", "cl:(j)", "cl:(ja)", "cl:(k)", "cl:(ka)", "cl:(l)", "cl:(m)", "def:Board", "def:Central Board of Revenue", "def:Chairman", "def:Committee", "def:employees", "def:fiscal laws", "def:human resource policy", "def:incentive", "def:member", "def:person", "def:Policy Board", "def:prescribed", "def:reward", "def:rules", "def:regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov"] }]
def instr_244_defs : List String :=
  ["Board", "Central Board of Revenue", "Chairman", "Committee", "employees", "fiscal laws", "human resource policy", "incentive", "member", "person", "Policy Board", "prescribed", "reward", "rules", "regulations"]
def instr_244_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:20", "4", 3), ("body:20", "5", 4), ("body:20", "11", 10), ("body:20", "13", 12), ("body:20", "16", 15), ("body:20", "18", 17), ("body:20", "19", 18)]
def instr_244_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-VII-1990", 796), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:3", "Central Board of Revenue Act, 1924", 962), ("body:15", "Central Board of Revenue Act 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962)]
def instr_244_defRefs : List (String × String × Nat) :=
  []
def instr_244 : Instr :=
  { code := "ACT-IV-2007",
    title := "Federal Board of Revenue Act, 2007",
    year := 2007,
    sections := instr_244_sections,
    defs := instr_244_defs,
    internalRefs := instr_244_internalRefs,
    externalRefs := instr_244_externalRefs,
    defRefs := instr_244_defRefs }
theorem instr_244_internal : internalFaults instr_244 = [] := by decide +kernel
theorem instr_244_omitted : omittedRefFaults instr_244 = [] := by decide +kernel
theorem instr_244_external : externalFaults statuteIndex instr_244 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:2", "Central Board of Revenue Act, 1924"), ("body:3", "Central Board of Revenue Act, 1924"), ("body:15", "Central Board of Revenue Act 1924"), ("body:23", "Central Board of Revenue Act, 1924"), ("body:23", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_244_defrefs : defRefFaults instr_244 = [] := by decide +kernel

-- ACT-IV-2007-2: Federal Board of Revenue Act, 2007 (extracted from Finance Act, 2007)
def instr_245_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "scl:(i)", "cl:(j)", "cl:(ja)", "cl:(k)", "cl:(ka)", "cl:(l)", "cl:(m)", "def:Board", "def:Central Board of Revenue", "def:Chairman", "def:Committee", "def:employees", "def:fiscal laws", "def:human resource policy", "def:incentive", "def:member", "def:person", "def:prescribed", "def:reward", "def:rules", "def:regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)"] }]
def instr_245_defs : List String :=
  ["Board", "Central Board of Revenue", "Chairman", "Committee", "employees", "fiscal laws", "human resource policy", "incentive", "member", "person", "prescribed", "reward", "rules", "regulations"]
def instr_245_internalRefs : List (String × String × Nat) :=
  [("body:20", "4", 3), ("body:20", "5", 4), ("body:20", "11", 10), ("body:20", "13", 12), ("body:20", "16", 15), ("body:20", "18", 17), ("body:20", "19", 18)]
def instr_245_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 243), ("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-VII-1990", 796), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:3", "Central Board of Revenue Act, 1924", 962), ("body:15", "Central Board of Revenue Act 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026", 962), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026", 962), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026", 962)]
def instr_245_defRefs : List (String × String × Nat) :=
  []
def instr_245 : Instr :=
  { code := "ACT-IV-2007-2",
    title := "Federal Board of Revenue Act, 2007 (extracted from Finance Act, 2007)",
    year := 2007,
    sections := instr_245_sections,
    defs := instr_245_defs,
    internalRefs := instr_245_internalRefs,
    externalRefs := instr_245_externalRefs,
    defRefs := instr_245_defRefs }
theorem instr_245_internal : internalFaults instr_245 = [] := by decide +kernel
theorem instr_245_omitted : omittedRefFaults instr_245 = [] := by decide +kernel
theorem instr_245_external : externalFaults statuteIndex instr_245 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:2", "Central Board of Revenue Act, 1924"), ("body:3", "Central Board of Revenue Act, 1924"), ("body:15", "Central Board of Revenue Act 1924"), ("body:23", "Central Board of Revenue Act, 1924"), ("body:23", "Central Board of Revenue Act, 1924"), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026"), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026"), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026")] := by decide +kernel
theorem instr_245_defrefs : defRefFaults instr_245 = [] := by decide +kernel

-- PO-3-2025: Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025
def instr_246_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:acting Chief Justice", "def:acting Judge", "def:actual service", "def:Chief Justice", "def:High Court", "def:Judge", "def:Judge of a High Court", "def:service as Judge", "def:service for pension", "def:Federal Constitutional Court", "def:vacation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "16A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "20B", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_246_defs : List String :=
  ["acting Chief Justice", "acting Judge", "actual service", "Chief Justice", "High Court", "Judge", "Judge of a High Court", "service as Judge", "service for pension", "Federal Constitutional Court", "vacation"]
def instr_246_internalRefs : List (String × String × Nat) :=
  []
def instr_246_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_246_defRefs : List (String × String × Nat) :=
  []
def instr_246 : Instr :=
  { code := "PO-3-2025",
    title := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025",
    year := 2025,
    sections := instr_246_sections,
    defs := instr_246_defs,
    internalRefs := instr_246_internalRefs,
    externalRefs := instr_246_externalRefs,
    defRefs := instr_246_defRefs }
theorem instr_246_internal : internalFaults instr_246 = [] := by decide +kernel
theorem instr_246_omitted : omittedRefFaults instr_246 = [] := by decide +kernel
theorem instr_246_external : externalFaults statuteIndex instr_246 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_246_defrefs : defRefFaults instr_246 = [] := by decide +kernel

-- ACT-II-2014: Federal Court (Repeal) Act, 2014
def instr_247_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_247_defs : List String :=
  []
def instr_247_internalRefs : List (String × String × Nat) :=
  []
def instr_247_externalRefs : List (String × String × Nat) :=
  [("body:2", "Federal Court Act, 1937", 962)]
def instr_247_defRefs : List (String × String × Nat) :=
  []
def instr_247 : Instr :=
  { code := "ACT-II-2014",
    title := "Federal Court (Repeal) Act, 2014",
    year := 2014,
    sections := instr_247_sections,
    defs := instr_247_defs,
    internalRefs := instr_247_internalRefs,
    externalRefs := instr_247_externalRefs,
    defRefs := instr_247_defRefs }
theorem instr_247_internal : internalFaults instr_247 = [] := by decide +kernel
theorem instr_247_omitted : omittedRefFaults instr_247 = [] := by decide +kernel
theorem instr_247_external : externalFaults statuteIndex instr_247 = [("body:2", "Federal Court Act, 1937")] := by decide +kernel
theorem instr_247_defrefs : defRefFaults instr_247 = [] := by decide +kernel

-- ACT-II-1969: Federal Employees Benevolent Fund and Group Insurance Act,1969
def instr_248_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:Article", "def:Benevolent Fund", "def:Board", "def:employee", "def:family", "def:Insurance Fund", "def:pay", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "15A", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_248_defs : List String :=
  ["Article", "Benevolent Fund", "Board", "employee", "family", "Insurance Fund", "pay", "prescribed", "rules"]
def instr_248_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "4", 3), ("body:2", "17", 18), ("body:12", "13", 12), ("body:14", "13", 12), ("body:17", "15", 15), ("body:17", "16", 17)]
def instr_248_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:22", "Income-tax Act, 1922", 962)]
def instr_248_defRefs : List (String × String × Nat) :=
  []
def instr_248 : Instr :=
  { code := "ACT-II-1969",
    title := "Federal Employees Benevolent Fund and Group Insurance Act,1969",
    year := 1969,
    sections := instr_248_sections,
    defs := instr_248_defs,
    internalRefs := instr_248_internalRefs,
    externalRefs := instr_248_externalRefs,
    defRefs := instr_248_defRefs }
theorem instr_248_internal : internalFaults instr_248 = [] := by decide +kernel
theorem instr_248_omitted : omittedRefFaults instr_248 = [] := by decide +kernel
theorem instr_248_external : externalFaults statuteIndex instr_248 = [("body:2", "the Constitution"), ("body:22", "Income-tax Act, 1922")] := by decide +kernel
theorem instr_248_defrefs : defRefFaults instr_248 = [] := by decide +kernel

-- PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026: Federal Excise Act, 2005 (Same as on the official website of FBR dated 30-06-2026)
def instr_249_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(8)", "ss:(4A)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8a)", "ss:(8b)", "ss:(8c)", "ss:(8d)", "ss:(9)", "ss:(9a)", "ss:(9b)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(12a)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(15a)", "ss:(16)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "prov", "ss:(16a)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(19a)", "ss:(19b)", "ss:(20)", "ss:(21)", "ss:(21a)", "ss:(22)", "ss:(23)", "ss:(23a)", "ss:(24)", "ss:(24A)", "ss:(24B)", "ss:(25)", "ss:(26)", "def:adjudicating authority", "def:adjustment", "def:algorithmic settlement mechanism", "def:Appellate Tribunal", "def:Chief Commissioner", "def:Commissioner", "def:conveyance", "def:default surcharge", "def:distributor", "def:dutiable goods", "def:dutiable supply", "def:dutiable services", "def:duty", "def:duty due", "def:electronic invoicing system", "def:establishment", "def:factory", "def:Officer of Inland Revenue", "def:franchise", "def:goods", "def:goods insurance", "def:export", "def:KIBOR", "def:manufacture", "def:non-fund banking services", "def:National faceless centre", "def:non-tariff area", "def:person", "def:prescribed", "def:property developers or promoters", "def:production monitoring system", "def:registered person", "def:sales tax mode", "def:Schedule", "def:services", "def:supply", "def:tariff area", "def:un-manufactured tobacco", "def:whistleblower", "def:wholesale dealer", "def:zero-rated"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(3B)", "prov", "ss:(4)", "ss:(5)", "ss:(5A)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(2)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "14A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14B", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(10A)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "19A", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1A)", "ss:(1B)", "ss:(1C)", "ss:(2)", "cl:(aa)", "scl:(ii)", "ss:(3)", "ss:(5)"] },
   { ctx := "body", label := "29A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(1B)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(1C)", "scl:(i)", "scl:(ii)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33A", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34AA", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "34AB", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "42A", omitted := false, subs := [] },
   { ctx := "body", label := "42B", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42C", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "42D", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "43A", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(45A)"] },
   { ctx := "body", label := "45AA", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(2B)", "ss:(2C)", "ss:(3)", "prov", "ss:(3A)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "47A", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47AB", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "47B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "47C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(53)", "cl:(a)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(a)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "57", omitted := true, subs := [] },
   { ctx := "sch1", label := "58", omitted := true, subs := [] },
   { ctx := "sch1", label := "59", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "cl:(c)", "ss:(1)"] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "25", omitted := false, subs := [] },
   { ctx := "sch3", label := "28", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "scl:(iii)", "cl:(c)"] }]
def instr_249_defs : List String :=
  ["adjudicating authority", "adjustment", "algorithmic settlement mechanism", "Appellate Tribunal", "Chief Commissioner", "Commissioner", "conveyance", "default surcharge", "distributor", "dutiable goods", "dutiable supply", "dutiable services", "duty", "duty due", "electronic invoicing system", "establishment", "factory", "Officer of Inland Revenue", "franchise", "goods", "goods insurance", "export", "KIBOR", "manufacture", "non-fund banking services", "National faceless centre", "non-tariff area", "person", "prescribed", "property developers or promoters", "production monitoring system", "registered person", "sales tax mode", "Schedule", "services", "supply", "tariff area", "un-manufactured tobacco", "whistleblower", "wholesale dealer", "zero-rated"]
def instr_249_internalRefs : List (String × String × Nat) :=
  [("body:2", "29", 34), ("body:2", "29", 34), ("body:2", "8", 8), ("body:2", "4", 3), ("body:2", "49", 69), ("body:2", "29", 34), ("body:2", "5", 4), ("body:3", "6", 5), ("body:5", "3", 2), ("body:5", "6", 5), ("body:16", "3", 2), ("body:16", "6", 5), ("body:16", "8", 8), ("body:19", "4", 3), ("body:26", "45A", 82), ("body:27", "45A", 82), ("body:27", "19", 22), ("body:27", "19", 22), ("body:27", "45A", 82), ("body:27", "26", 31), ("body:27", "27", 32), ("body:29", "29", 34), ("body:29A", "29", 34), ("body:29A", "29", 34), ("body:29A", "29", 34), ("body:34", "35", 44), ("body:34", "33", 38), ("body:34AB", "34", 40), ("body:34AB", "34A", 41), ("body:35", "35", 44), ("body:35", "45", 60), ("body:35", "46", 62), ("body:35", "42B", 53), ("body:35", "42B", 53), ("body:37", "33", 38), ("body:42B", "46", 62), ("body:43", "29", 34), ("body:44A", "44", 58), ("body:46", "14", 14), ("body:46", "14", 14), ("body:46", "19", 22), ("body:46", "14", 14), ("body:46", "14", 14), ("body:46", "23", 28), ("body:46", "45", 60), ("body:46", "46", 62), ("body:47AB", "47B", 66), ("body:47C", "29", 34), ("body:47C", "29", 34), ("body:48", "1", 0), ("sch1:1", "3", 2)]
def instr_249_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1990", 796), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-VII-1990", 796), ("body:2", "ACT-VII-1990", 796), ("body:2", "Federal Excise Act, 1990", 962), ("body:3", "ACT-IV-1969", 150), ("body:3", "ACT-IV-1969", 150), ("body:7", "ACT-VII-1990", 796), ("body:7", "ACT-VII-1990", 796), ("body:7A", "ACT-VII-1990", 796), ("body:7A", "ACT-VII-1990", 796), ("body:7A", "ACT-VII-1990", 796), ("body:12", "ACT-VII-1990", 796), ("body:12", "ACT-IV-1969", 150), ("body:12", "ACT-VII-1990", 796), ("body:13", "ACT-VII-1990", 796), ("body:13", "ACT-VII-1990", 796), ("body:13", "ACT-VII-1990", 796), ("body:15", "ACT-IV-1969", 150), ("body:15", "ACT-IV-1969", 150), ("body:18", "ACT-VII-1990", 796), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-V-1898", 109), ("body:21A", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:23", "ACT-V-1908", 108), ("body:23", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1898", 109), ("body:34", "ORD-XLIX-2001", 333), ("body:34", "ORD-XLIX-2001", 333), ("body:34A", "ORD-XLIX-2001", 333), ("body:34AA", "Finance Act 2026", 962), ("body:34AB", "Tax Laws (Amendment) Act, 2024", 962), ("body:38", "ACT-VII-2023", 836), ("body:38", "ORD-XLIX-2001", 333), ("body:46", "ORD-X-1961", 87), ("body:46", "ACT-XIV-1966", 133), ("body:47", "ORD-XLIX-2001", 333), ("body:47", "ACT-V-1908", 108), ("body:47", "ACT-V-1908", 108), ("body:47A", "ORD-XLIX-2001", 333), ("body:47AB", "ORD-VIII-2000", 502), ("body:47AB", "ORD-XVIII-1979", 202), ("body:47B", "ORD-XLIX-2001", 333), ("body:47B", "Freedom of Information Ordinance, 2002", 962), ("body:47C", "Finance Act, 2017", 962), ("body:48", "Central Excises Act, 1944", 962), ("sch1:2", "ACT-IV-1969", 150), ("sch1:59", "ACT-VII-1990", 796), ("sch1:59", "ACT-VII-1990", 796), ("sch3:25", "ACT-XXXV-2022", 277), ("sch3:25", "ACT-VII-1990", 796), ("sch3:25", "ACT-VII-1990", 796), ("sch3:25", "ACT-IV-1969", 150), ("sch3:25", "ORD-XLIX-2001", 333), ("sch3:28", "ACT-XXXV-2022", 277)]
def instr_249_defRefs : List (String × String × Nat) :=
  []
def instr_249 : Instr :=
  { code := "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026",
    title := "Federal Excise Act, 2005 (Same as on the official website of FBR dated 30-06-2026)",
    year := 2005,
    sections := instr_249_sections,
    defs := instr_249_defs,
    internalRefs := instr_249_internalRefs,
    externalRefs := instr_249_externalRefs,
    defRefs := instr_249_defRefs }
theorem instr_249_internal : internalFaults instr_249 = [("body:26", "45A"), ("body:27", "45A"), ("body:27", "45A")] := by decide +kernel
theorem instr_249_omitted : omittedRefFaults instr_249 = [] := by decide +kernel
theorem instr_249_external : externalFaults statuteIndex instr_249 = [("body:2", "Federal Excise Act, 1990"), ("body:34AA", "Finance Act 2026"), ("body:34AB", "Tax Laws (Amendment) Act, 2024"), ("body:47B", "Freedom of Information Ordinance, 2002"), ("body:47C", "Finance Act, 2017"), ("body:48", "Central Excises Act, 1944")] := by decide +kernel
theorem instr_249_defrefs : defRefFaults instr_249 = [] := by decide +kernel

-- ACT-IV-2020: Federal Government Employees Housing Authority Act, 2020.
def instr_250_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Authority", "def:Chairman", "def:Deputy Commissioner", "def:Director General", "def:Executive Board", "def:Foundation", "def:land", "def:member", "def:prescribed", "def:registered member", "def:regulations", "def:rules", "def:scheme", "def:specified area", "def:specified groups"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_250_defs : List String :=
  ["Authority", "Chairman", "Deputy Commissioner", "Director General", "Executive Board", "Foundation", "land", "member", "prescribed", "registered member", "regulations", "rules", "scheme", "specified area", "specified groups"]
def instr_250_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "4", 3), ("body:13", "12", 11), ("body:14", "13", 12), ("body:15", "14", 13), ("body:16", "15", 14), ("body:16", "12", 11), ("body:17", "15", 14), ("body:17", "14", 13), ("body:19", "15", 14), ("body:20", "19", 18), ("body:28", "3", 2)]
def instr_250_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-I-1894", 409), ("body:12", "ACT-I-1894", 409), ("body:20", "ACT-V-1908", 108), ("body:20", "ACT-V-1898", 109), ("body:20", "ACT-XLV-1860", 652), ("body:22", "ACT-V-1898", 109), ("body:32", "ACT-XLV-1860", 652), ("body:32", "ACT-V-1898", 109), ("body:32", "ACT-V-1908", 108), ("body:32", "PO-X-1984", 755), ("body:32", "ACT-I-1894", 409)]
def instr_250_defRefs : List (String × String × Nat) :=
  []
def instr_250 : Instr :=
  { code := "ACT-IV-2020",
    title := "Federal Government Employees Housing Authority Act, 2020.",
    year := 2020,
    sections := instr_250_sections,
    defs := instr_250_defs,
    internalRefs := instr_250_internalRefs,
    externalRefs := instr_250_externalRefs,
    defRefs := instr_250_defRefs }
theorem instr_250_internal : internalFaults instr_250 = [] := by decide +kernel
theorem instr_250_omitted : omittedRefFaults instr_250 = [] := by decide +kernel
theorem instr_250_external : externalFaults statuteIndex instr_250 = [] := by decide +kernel
theorem instr_250_defrefs : defRefFaults instr_250 = [] := by decide +kernel

-- ORD-LIV-1965: Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965
def instr_251_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "def:building", "def:land", "def:lessee", "def:licensee", "def:unauthorized occupant"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_251_defs : List String :=
  ["building", "land", "lessee", "licensee", "unauthorized occupant"]
def instr_251_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4), ("body:7", "3", 2), ("body:7", "5", 4), ("body:7", "3", 2), ("body:7", "5", 4), ("body:7", "3", 2), ("body:7", "5", 4)]
def instr_251_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 875), ("body:2", "ACT-V-1882", 195), ("body:4", "ACT-V-1882", 195)]
def instr_251_defRefs : List (String × String × Nat) :=
  []
def instr_251 : Instr :=
  { code := "ORD-LIV-1965",
    title := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965",
    year := 1965,
    sections := instr_251_sections,
    defs := instr_251_defs,
    internalRefs := instr_251_internalRefs,
    externalRefs := instr_251_externalRefs,
    defRefs := instr_251_defRefs }
theorem instr_251_internal : internalFaults instr_251 = [] := by decide +kernel
theorem instr_251_omitted : omittedRefFaults instr_251 = [] := by decide +kernel
theorem instr_251_external : externalFaults statuteIndex instr_251 = [] := by decide +kernel
theorem instr_251_defrefs : defRefFaults instr_251 = [] := by decide +kernel

-- ACT-VIII-1975: Federal Investigation Agency Act (FIA), 1974
def instr_252_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Agency", "def:Code", "def:Director-General", "def:Provincial Police", "def:public servant", "def:Special Police", "def:specified persons", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_252_defs : List String :=
  ["Agency", "Code", "Director-General", "Provincial Police", "public servant", "Special Police", "specified persons", "rules"]
def instr_252_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "3", 2)]
def instr_252_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1861", 689), ("body:2", "ACT-XLV-1860", 652), ("body:2", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:2", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("body:4", "ACT-V-1861", 689), ("body:9", "ACT-V-1861", 689), ("body:10", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:10", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962)]
def instr_252_defRefs : List (String × String × Nat) :=
  []
def instr_252 : Instr :=
  { code := "ACT-VIII-1975",
    title := "Federal Investigation Agency Act (FIA), 1974",
    year := 1974,
    sections := instr_252_sections,
    defs := instr_252_defs,
    internalRefs := instr_252_internalRefs,
    externalRefs := instr_252_externalRefs,
    defRefs := instr_252_defRefs }
theorem instr_252_internal : internalFaults instr_252 = [] := by decide +kernel
theorem instr_252_omitted : omittedRefFaults instr_252 = [] := by decide +kernel
theorem instr_252_external : externalFaults statuteIndex instr_252 = [("body:2", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:2", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("body:10", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:10", "Special Police and Provincial Police (Amalgamation) Order, 1962")] := by decide +kernel
theorem instr_252_defrefs : defRefFaults instr_252 = [] := by decide +kernel

-- ACT-XXVIII-1997: Federal Judicial Academy Act, 1997
def instr_253_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Academy", "def:Board", "def:Chairman", "def:Director-General", "def:prescribed", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(viia)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_253_defs : List String :=
  ["Academy", "Board", "Chairman", "Director-General", "prescribed", "staff"]
def instr_253_internalRefs : List (String × String × Nat) :=
  []
def instr_253_externalRefs : List (String × String × Nat) :=
  []
def instr_253_defRefs : List (String × String × Nat) :=
  []
def instr_253 : Instr :=
  { code := "ACT-XXVIII-1997",
    title := "Federal Judicial Academy Act, 1997",
    year := 1997,
    sections := instr_253_sections,
    defs := instr_253_defs,
    internalRefs := instr_253_internalRefs,
    externalRefs := instr_253_externalRefs,
    defRefs := instr_253_defRefs }
theorem instr_253_internal : internalFaults instr_253 = [] := by decide +kernel
theorem instr_253_omitted : omittedRefFaults instr_253 = [] := by decide +kernel
theorem instr_253_external : externalFaults statuteIndex instr_253 = [] := by decide +kernel
theorem instr_253_defrefs : defRefFaults instr_253 = [] := by decide +kernel

-- ACT-LXII-1975: Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975
def instr_254_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:family", "def:Government", "def:Minister", "def:official residence", "def:prescribed", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(ii)", "ss:(3)", "ss:(4)", "cl:(f)", "cl:(g)", "ss:(5)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "22B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_254_defs : List String :=
  ["family", "Government", "Minister", "official residence", "prescribed", "year"]
def instr_254_internalRefs : List (String × String × Nat) :=
  [("body:10", "8", 7), ("body:11", "12", 12), ("body:11", "12", 12), ("body:11", "12", 12)]
def instr_254_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_254_defRefs : List (String × String × Nat) :=
  []
def instr_254 : Instr :=
  { code := "ACT-LXII-1975",
    title := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_254_sections,
    defs := instr_254_defs,
    internalRefs := instr_254_internalRefs,
    externalRefs := instr_254_externalRefs,
    defRefs := instr_254_defRefs }
theorem instr_254_internal : internalFaults instr_254 = [] := by decide +kernel
theorem instr_254_omitted : omittedRefFaults instr_254 = [] := by decide +kernel
theorem instr_254_external : externalFaults statuteIndex instr_254 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_254_defrefs : defRefFaults instr_254 = [] := by decide +kernel

-- ACT-XIV-2013: Federal Ombudsmen Institutional Reform Act, 2013
def instr_255_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Agency", "def:Ombudsman", "def:relevant legislation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_255_defs : List String :=
  ["Agency", "Ombudsman", "relevant legislation"]
def instr_255_internalRefs : List (String × String × Nat) :=
  [("body:2", "21", 20), ("body:19", "4", 3)]
def instr_255_externalRefs : List (String × String × Nat) :=
  [("body:2", "PO-I-1983", 221), ("body:2", "Office of Wafaqi Mohtasib (Ombudsman) Order, 1983", 962), ("body:2", "ORD-XXXV-2000", 220), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-IV-2010", 727), ("body:12", "ORD-V-2003", 121), ("body:21", "ACT-IV-2010", 727)]
def instr_255_defRefs : List (String × String × Nat) :=
  []
def instr_255 : Instr :=
  { code := "ACT-XIV-2013",
    title := "Federal Ombudsmen Institutional Reform Act, 2013",
    year := 2013,
    sections := instr_255_sections,
    defs := instr_255_defs,
    internalRefs := instr_255_internalRefs,
    externalRefs := instr_255_externalRefs,
    defRefs := instr_255_defRefs }
theorem instr_255_internal : internalFaults instr_255 = [] := by decide +kernel
theorem instr_255_omitted : omittedRefFaults instr_255 = [] := by decide +kernel
theorem instr_255_external : externalFaults statuteIndex instr_255 = [("body:2", "Office of Wafaqi Mohtasib (Ombudsman) Order, 1983"), ("body:2", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_255_defrefs : defRefFaults instr_255 = [] := by decide +kernel

-- ACT-LXV-2023: Federal Prosecution Service, Act, 2023
def instr_256_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Code", "def:Federal agency", "def:FIR", "def:Government", "def:Prescribed", "def:prosecutor", "def:Service", "def:Special Federal law"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_256_defs : List String :=
  ["Code", "Federal agency", "FIR", "Government", "Prescribed", "prosecutor", "Service", "Special Federal law"]
def instr_256_internalRefs : List (String × String × Nat) :=
  [("body:7", "5", 4), ("body:8", "9", 8), ("body:11", "8", 7), ("body:12", "9", 8), ("body:20", "9", 8), ("body:20", "12", 11), ("body:20", "2", 1)]
def instr_256_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "the Constitution", 962), ("body:18", "ACT-XLV-1860", 652)]
def instr_256_defRefs : List (String × String × Nat) :=
  []
def instr_256 : Instr :=
  { code := "ACT-LXV-2023",
    title := "Federal Prosecution Service, Act, 2023",
    year := 2023,
    sections := instr_256_sections,
    defs := instr_256_defs,
    internalRefs := instr_256_internalRefs,
    externalRefs := instr_256_externalRefs,
    defRefs := instr_256_defRefs }
theorem instr_256_internal : internalFaults instr_256 = [] := by decide +kernel
theorem instr_256_omitted : omittedRefFaults instr_256 = [] := by decide +kernel
theorem instr_256_external : externalFaults statuteIndex instr_256 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_256_defrefs : defRefFaults instr_256 = [] := by decide +kernel

-- ACT-XXXIV-2021: Federal Public Service Commission (Validation of Rules) Act, 2021
def instr_257_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)", "ss:(1)"] }]
def instr_257_defs : List String :=
  []
def instr_257_internalRefs : List (String × String × Nat) :=
  []
def instr_257_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLV-1977", 257)]
def instr_257_defRefs : List (String × String × Nat) :=
  []
def instr_257 : Instr :=
  { code := "ACT-XXXIV-2021",
    title := "Federal Public Service Commission (Validation of Rules) Act, 2021",
    year := 2021,
    sections := instr_257_sections,
    defs := instr_257_defs,
    internalRefs := instr_257_internalRefs,
    externalRefs := instr_257_externalRefs,
    defRefs := instr_257_defRefs }
theorem instr_257_internal : internalFaults instr_257 = [] := by decide +kernel
theorem instr_257_omitted : omittedRefFaults instr_257 = [] := by decide +kernel
theorem instr_257_external : externalFaults statuteIndex instr_257 = [] := by decide +kernel
theorem instr_257_defrefs : defRefFaults instr_257 = [] := by decide +kernel

-- ORD-XLV-1977: Federal Public Service Commission Ordinance (FPSC), 1977
def instr_258_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Commission", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "ss:(1a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "expl", "ss:(2)", "cl:(ia)", "prov", "scl:(iv)", "scl:(v)", "ss:(3)", "cl:(d)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] }]
def instr_258_defs : List String :=
  ["Commission", "member"]
def instr_258_internalRefs : List (String × String × Nat) :=
  []
def instr_258_externalRefs : List (String × String × Nat) :=
  [("body:4", "Federal Public Service Commission (Amendment) Act, 2006", 962)]
def instr_258_defRefs : List (String × String × Nat) :=
  []
def instr_258 : Instr :=
  { code := "ORD-XLV-1977",
    title := "Federal Public Service Commission Ordinance (FPSC), 1977",
    year := 1977,
    sections := instr_258_sections,
    defs := instr_258_defs,
    internalRefs := instr_258_internalRefs,
    externalRefs := instr_258_externalRefs,
    defRefs := instr_258_defRefs }
theorem instr_258_internal : internalFaults instr_258 = [] := by decide +kernel
theorem instr_258_omitted : omittedRefFaults instr_258 = [] := by decide +kernel
theorem instr_258_external : externalFaults statuteIndex instr_258 = [("body:4", "Federal Public Service Commission (Amendment) Act, 2006")] := by decide +kernel
theorem instr_258_defrefs : defRefFaults instr_258 = [] := by decide +kernel

-- ACT-X-1976: Federal Supervision of Curricula Text-books and Maintenance of Standards of Education Act, 1976
def instr_259_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Competent Authority", "def:institution"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_259_defs : List String :=
  ["Competent Authority", "institution"]
def instr_259_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "3", 2)]
def instr_259_externalRefs : List (String × String × Nat) :=
  []
def instr_259_defRefs : List (String × String × Nat) :=
  []
def instr_259 : Instr :=
  { code := "ACT-X-1976",
    title := "Federal Supervision of Curricula Text-books and Maintenance of Standards of Education Act, 1976",
    year := 1976,
    sections := instr_259_sections,
    defs := instr_259_defs,
    internalRefs := instr_259_internalRefs,
    externalRefs := instr_259_externalRefs,
    defRefs := instr_259_defRefs }
theorem instr_259_internal : internalFaults instr_259 = [] := by decide +kernel
theorem instr_259_omitted : omittedRefFaults instr_259 = [] := by decide +kernel
theorem instr_259_external : externalFaults statuteIndex instr_259 = [] := by decide +kernel
theorem instr_259_defrefs : defRefFaults instr_259 = [] := by decide +kernel

-- ORD-CXX-2002: Federal Universities Ordinance, 2002
def instr_260_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chancellor", "def:college", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Government", "def:prescribed", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Schedule", "def:Search Committee", "def:Senate", "def:Rules", "def:Syndicate", "def:teachers", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(8)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(i)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] }]
def instr_260_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "prescribed", "Principal", "Representation Committees", "Review Panel", "Schedule", "Search Committee", "Senate", "Rules", "Syndicate", "teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_260_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "23", 22), ("body:2", "8", 7), ("body:2", "11", 10), ("body:3", "15", 14), ("body:8", "19", 18), ("body:16", "23", 22), ("body:17", "26", 25), ("body:17", "27", 26), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "20", 19), ("body:23", "22", 21), ("body:26", "6", 5), ("body:41", "16", 15), ("body:41", "16", 15)]
def instr_260_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882), ("body:33", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:34", "ACT-XIX-1925", 734)]
def instr_260_defRefs : List (String × String × Nat) :=
  []
def instr_260 : Instr :=
  { code := "ORD-CXX-2002",
    title := "Federal Universities Ordinance, 2002",
    year := 2002,
    sections := instr_260_sections,
    defs := instr_260_defs,
    internalRefs := instr_260_internalRefs,
    externalRefs := instr_260_externalRefs,
    defRefs := instr_260_defRefs }
theorem instr_260_internal : internalFaults instr_260 = [] := by decide +kernel
theorem instr_260_omitted : omittedRefFaults instr_260 = [] := by decide +kernel
theorem instr_260_external : externalFaults statuteIndex instr_260 = [("body:33", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_260_defrefs : defRefFaults instr_260 = [] := by decide +kernel

-- ORD-CXIX-2002: Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002
def instr_261_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chancellor", "def:college", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Government", "def:Nominating Committees", "def:prescribed", "def:Principal", "def:Review Panel", "def:Search Committee", "def:Senate", "def:Rules", "def:Syndicate", "def:teachers", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "cl:(p)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] }]
def instr_261_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "Nominating Committees", "prescribed", "Principal", "Review Panel", "Search Committee", "Senate", "Rules", "Syndicate", "teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_261_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "24", 23), ("body:2", "8", 7), ("body:2", "12", 11), ("body:3", "16", 15), ("body:8", "19", 18), ("body:17", "24", 23), ("body:18", "26", 24), ("body:18", "27", 25), ("body:18", "28", 26), ("body:24", "17", 16), ("body:24", "20", 19), ("body:24", "22", 21), ("body:27", "6", 5), ("body:41", "17", 16)]
def instr_261_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:21", "ACT-II-1882", 882), ("body:34", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:35", "ACT-XIX-1925", 734)]
def instr_261_defRefs : List (String × String × Nat) :=
  []
def instr_261 : Instr :=
  { code := "ORD-CXIX-2002",
    title := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002",
    year := 2002,
    sections := instr_261_sections,
    defs := instr_261_defs,
    internalRefs := instr_261_internalRefs,
    externalRefs := instr_261_externalRefs,
    defRefs := instr_261_defRefs }
theorem instr_261_internal : internalFaults instr_261 = [] := by decide +kernel
theorem instr_261_omitted : omittedRefFaults instr_261 = [] := by decide +kernel
theorem instr_261_external : externalFaults statuteIndex instr_261 = [("body:34", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_261_defrefs : defRefFaults instr_261 = [] := by decide +kernel

-- ACT-IV-2024: Federal Ziauddin University Act, 2024
def instr_262_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "def:Academic Council", "def:Affiliated Institute", "def:Authority", "def:Chancellor", "def:Chief Trustee", "def:Dean", "def:Director", "def:Governing Body", "def:Government", "def:Prescribed", "def:Pro-Chancellor", "def:Professor Emeritus", "def:Rector", "def:Trust", "def:Vice Chancellor", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(d)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_262_defs : List String :=
  ["Academic Council", "Affiliated Institute", "Authority", "Chancellor", "Chief Trustee", "Dean", "Director", "Governing Body", "Government", "Prescribed", "Pro-Chancellor", "Professor Emeritus", "Rector", "Trust", "Vice Chancellor", "University"]
def instr_262_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 16)]
def instr_262_externalRefs : List (String × String × Nat) :=
  []
def instr_262_defRefs : List (String × String × Nat) :=
  []
def instr_262 : Instr :=
  { code := "ACT-IV-2024",
    title := "Federal Ziauddin University Act, 2024",
    year := 2024,
    sections := instr_262_sections,
    defs := instr_262_defs,
    internalRefs := instr_262_internalRefs,
    externalRefs := instr_262_externalRefs,
    defRefs := instr_262_defRefs }
theorem instr_262_internal : internalFaults instr_262 = [] := by decide +kernel
theorem instr_262_omitted : omittedRefFaults instr_262 = [] := by decide +kernel
theorem instr_262_external : externalFaults statuteIndex instr_262 = [] := by decide +kernel
theorem instr_262_defrefs : defRefFaults instr_262 = [] := by decide +kernel

-- ACT-LXXVII-1976: Fee-Charging Employment Agencies (Regulation) Act, 1976
def instr_263_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "def:competent authority", "def:employment agency", "def:establishment", "def:industry", "def:fee-charging employment agency", "def:licence", "def:prescribed", "def:public employment service", "def:rules", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_263_defs : List String :=
  ["competent authority", "employment agency", "establishment", "industry", "fee-charging employment agency", "licence", "prescribed", "public employment service", "rules", "worker"]
def instr_263_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "5", 4), ("body:9", "4", 3)]
def instr_263_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-XLV-1860", 652), ("body:12", "Merchant Shipping Act, 1923", 962), ("body:12", "ORD-XVIII-1979", 202)]
def instr_263_defRefs : List (String × String × Nat) :=
  []
def instr_263 : Instr :=
  { code := "ACT-LXXVII-1976",
    title := "Fee-Charging Employment Agencies (Regulation) Act, 1976",
    year := 1976,
    sections := instr_263_sections,
    defs := instr_263_defs,
    internalRefs := instr_263_internalRefs,
    externalRefs := instr_263_externalRefs,
    defRefs := instr_263_defRefs }
theorem instr_263_internal : internalFaults instr_263 = [] := by decide +kernel
theorem instr_263_omitted : omittedRefFaults instr_263 = [] := by decide +kernel
theorem instr_263_external : externalFaults statuteIndex instr_263 = [("body:12", "Merchant Shipping Act, 1923")] := by decide +kernel
theorem instr_263_defrefs : defRefFaults instr_263 = [] := by decide +kernel

-- ACT-XVII-1878: Ferries Act, 1878
def instr_264_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:ferry"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:appropriate Government"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := true, subs := [] }]
def instr_264_defs : List String :=
  ["ferry", "appropriate Government"]
def instr_264_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 4), ("body:6", "7", 7), ("body:6", "7A", 8), ("body:8", "7", 7), ("body:8", "7A", 8), ("body:12", "8", 9), ("body:15", "8", 9), ("body:20", "15", 16), ("body:21", "16", 17), ("body:21", "16", 17), ("body:21", "12", 13), ("body:23", "12", 13), ("body:23", "19", 20), ("body:23", "12", 13), ("body:23", "19", 20), ("body:24", "23", 24), ("body:24", "21", 22), ("body:24", "22", 23), ("body:26", "13", 14), ("body:27", "25", 26), ("body:27", "26", 27), ("body:27", "17", 18), ("body:29", "25", 26), ("body:29", "28", 29), ("body:31", "28", 29), ("body:32", "11", 12), ("body:32", "24", 25)]
def instr_264_externalRefs : List (String × String × Nat) :=
  [("body:30", "ACT-V-1898", 109)]
def instr_264_defRefs : List (String × String × Nat) :=
  []
def instr_264 : Instr :=
  { code := "ACT-XVII-1878",
    title := "Ferries Act, 1878",
    year := 1878,
    sections := instr_264_sections,
    defs := instr_264_defs,
    internalRefs := instr_264_internalRefs,
    externalRefs := instr_264_externalRefs,
    defRefs := instr_264_defRefs }
theorem instr_264_internal : internalFaults instr_264 = [] := by decide +kernel
theorem instr_264_omitted : omittedRefFaults instr_264 = [] := by decide +kernel
theorem instr_264_external : externalFaults statuteIndex instr_264 = [] := by decide +kernel
theorem instr_264_defrefs : defRefFaults instr_264 = [] := by decide +kernel

-- ORD-XXV-2001: Finance Ordinance, 2001
def instr_265_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(kkk)", "scl:(v)", "cl:(la)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(b)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(s)", "cl:(c)", "cl:(d)", "cl:(vid)", "cl:(e)", "ss:(6A)", "ss:(7A)", "ss:(9)", "ss:(10)", "cl:(l)", "prov", "ss:(12)", "ss:(13)", "cl:(iia)", "ss:(15)", "ss:(17)", "ss:(18)", "ss:(19)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "cl:(a)", "ss:(1)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "scl:(i)", "scl:(iii)", "cl:(f)", "cl:(h)", "scl:(ii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(20)", "ss:(9)", "cl:(k)", "ss:(21)", "ss:(2)", "ss:(22)", "cl:(ir)", "cl:(rii)", "ss:(8)", "ss:(10)", "ss:(12)", "ss:(13)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] }]
def instr_265_defs : List String :=
  []
def instr_265_internalRefs : List (String × String × Nat) :=
  [("body:1", "5", 5), ("body:2", "4", 3)]
def instr_265_externalRefs : List (String × String × Nat) :=
  [("body:7", "Amendments in Salcs Tax Act, 1990", 962), ("body:7", "ACT-VII-1990", 796), ("body:7", "Central Excises Act, 1944", 962), ("body:7", "Central Excises Act, 1944", 962), ("body:7", "First Schodule Customs Act, 1969", 962), ("body:7", "ACT-IV-1969", 150)]
def instr_265_defRefs : List (String × String × Nat) :=
  []
def instr_265 : Instr :=
  { code := "ORD-XXV-2001",
    title := "Finance Ordinance, 2001",
    year := 2001,
    sections := instr_265_sections,
    defs := instr_265_defs,
    internalRefs := instr_265_internalRefs,
    externalRefs := instr_265_externalRefs,
    defRefs := instr_265_defRefs }
theorem instr_265_internal : internalFaults instr_265 = [("body:1", "5")] := by decide +kernel
theorem instr_265_omitted : omittedRefFaults instr_265 = [] := by decide +kernel
theorem instr_265_external : externalFaults statuteIndex instr_265 = [("body:7", "Amendments in Salcs Tax Act, 1990"), ("body:7", "Central Excises Act, 1944"), ("body:7", "Central Excises Act, 1944"), ("body:7", "First Schodule Customs Act, 1969")] := by decide +kernel
theorem instr_265_defrefs : defRefFaults instr_265 = [] := by decide +kernel

-- ORD-XLVI-2001: Financial Institutions (Recovery of Finances) Ordinance, 2001
def instr_266_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(e)", "cl:(f)", "cl:(h)", "cl:(g)", "def:financial institution", "def:Banking Court", "def:customer", "def:finance", "def:obligation", "def:rules", "def:Deputy Commissioner", "def:housing finance", "def:willful default"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)"] },
   { ctx := "body", label := "15A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_266_defs : List String :=
  ["financial institution", "Banking Court", "customer", "finance", "obligation", "rules", "Deputy Commissioner", "housing finance", "willful default"]
def instr_266_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:6", "5", 4), ("body:6", "5", 4), ("body:10", "9", 8), ("body:10", "9", 8), ("body:10", "11", 10), ("body:11", "22", 22), ("body:11", "10", 9), ("body:11", "3", 2), ("body:12", "10", 9), ("body:12", "10", 9), ("body:15", "25", 25), ("body:15", "26", 26), ("body:15A", "15", 14), ("body:15A", "25", 25), ("body:15A", "26", 26), ("body:15A", "15", 14), ("body:17", "3", 2), ("body:17", "16", 16), ("body:19", "22", 22), ("body:19", "15", 14), ("body:20", "10", 9), ("body:20", "11", 10), ("body:20", "7", 6), ("body:22", "15", 14), ("body:22", "15A", 15), ("body:22", "19", 19), ("body:23", "9", 8), ("body:23", "11", 10), ("body:23", "9", 8), ("body:27", "22", 22)]
def instr_266_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1908", 108), ("body:7", "ACT-V-1898", 109), ("body:7", "ACT-V-1908", 108), ("body:7", "ACT-V-1898", 109), ("body:7", "ACT-XLV-1860", 652), ("body:7", "ACT-V-1898", 109), ("body:7", "Banking Companies (Recovery of Loans, Advances, Credits or Finances) Act, 1997", 962), ("body:8", "ACT-IX-1908", 431), ("body:9", "ACT-XVIII-1891", 48), ("body:9", "ACT-V-1908", 108), ("body:9", "ACT-V-1908", 108), ("body:11", "ORD-LVII-1962", 49), ("body:14", "ACT-V-1908", 108), ("body:15", "ACT-XVI-1908", 770), ("body:15A", "ACT-XVI-1908", 770), ("body:16", "ACT-V-1908", 108), ("body:18", "PO-X-1984", 755), ("body:18", "PO-X-1984", 755), ("body:19", "ACT-V-1908", 108), ("body:19", "ACT-V-1908", 108), ("body:22", "ACT-V-1908", 108), ("body:24", "ACT-IX-1908", 431), ("body:24", "ACT-IX-1908", 431), ("body:29", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:29", "(Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962)]
def instr_266_defRefs : List (String × String × Nat) :=
  []
def instr_266 : Instr :=
  { code := "ORD-XLVI-2001",
    title := "Financial Institutions (Recovery of Finances) Ordinance, 2001",
    year := 2001,
    sections := instr_266_sections,
    defs := instr_266_defs,
    internalRefs := instr_266_internalRefs,
    externalRefs := instr_266_externalRefs,
    defRefs := instr_266_defRefs }
theorem instr_266_internal : internalFaults instr_266 = [] := by decide +kernel
theorem instr_266_omitted : omittedRefFaults instr_266 = [] := by decide +kernel
theorem instr_266_external : externalFaults statuteIndex instr_266 = [("body:7", "Banking Companies (Recovery of Loans, Advances, Credits or Finances) Act, 1997"), ("body:29", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:29", "(Recovery of Loans, Advances, Credits and Finances) Act, 1997")] := by decide +kernel
theorem instr_266_defrefs : defRefFaults instr_266 = [] := by decide +kernel

-- ACT-XXXI-2016: Financial Institutions (Secured Transactions) Act, 2016
def instr_267_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "cl:(ia)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(17)", "cl:(xa)", "cl:(xb)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(c)", "cl:(d)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)", "cl:(l)", "cl:(li)", "cl:(lii)", "cl:(liii)", "cl:(liv)", "ss:(2)", "def:account debtor", "def:acquisition security interest", "def:agricultural produce", "def:assignee", "def:assignment of receivables", "def:assignor", "def:collateral", "def:Companies Act", "def:control agreement", "def:deposit account", "def:depository bank", "def:entity", "def:exempted property", "def:financing statement", "def:Form 10", "def:Form 16", "def:immovable property", "def:modification statement", "def:movable property", "def:notification", "def:perfection", "def:possession", "def:possession of an electronic title document by a person", "def:prescribed", "def:proceeds", "def:receivables", "def:Recovery Ordinance", "def:register", "def:registrar", "def:Registry", "def:secured creditor", "def:security agreement", "def:security interest", "def:specified", "def:statement", "def:termination statement", "def:title document", "def:value", "def:vehicle registration number"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(ba)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := true, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "expl", "cl:(b)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "54", omitted := true, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "56A", omitted := false, subs := [] },
   { ctx := "body", label := "56B", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "65A", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_267_defs : List String :=
  ["account debtor", "acquisition security interest", "agricultural produce", "assignee", "assignment of receivables", "assignor", "collateral", "Companies Act", "control agreement", "deposit account", "depository bank", "entity", "exempted property", "financing statement", "Form 10", "Form 16", "immovable property", "modification statement", "movable property", "notification", "perfection", "possession", "possession of an electronic title document by a person", "prescribed", "proceeds", "receivables", "Recovery Ordinance", "register", "registrar", "Registry", "secured creditor", "security agreement", "security interest", "specified", "statement", "termination statement", "title document", "value", "vehicle registration number"]
def instr_267_internalRefs : List (String × String × Nat) :=
  [("body:1", "19", 18), ("body:2", "53", 52), ("body:2", "4", 3), ("body:2", "14", 13), ("body:2", "21", 20), ("body:2", "20", 19), ("body:2", "20", 19), ("body:2", "22", 21), ("body:2", "19", 18), ("body:2", "22", 21), ("body:5", "11", 10), ("body:5", "12", 11), ("body:6", "11", 10), ("body:6", "12", 11), ("body:20", "21", 20), ("body:21", "23", 22), ("body:21", "24", 23), ("body:21", "26", 25), ("body:21", "28", 27), ("body:21", "29", 28), ("body:21", "33", 32), ("body:21", "33", 32), ("body:21", "33", 32), ("body:21", "31", 30), ("body:30", "23", 22), ("body:30", "24", 23), ("body:30", "24", 23), ("body:31", "24", 23), ("body:31", "26", 25), ("body:32", "24", 23), ("body:32", "26", 25), ("body:32", "31", 30), ("body:35", "14", 13), ("body:47", "14", 13), ("body:57", "58", 59), ("body:57", "59", 60), ("body:66", "65A", 67), ("body:73", "19", 18)]
def instr_267_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-1997", 77), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ORD-LI-2002", 200), ("body:2", "ORD-XLVI-1961", 895), ("body:2", "ACT-VII-1925", 811), ("body:2", "ACT-XXI-1860", 819), ("body:2", "ACT-II-1882", 882), ("body:2", "ACT-V-1908", 108), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-X-1897", 287), ("body:2", "ACT-IV-1882", 875), ("body:2", "ACT-XVI-1908", 770), ("body:2", "ORD-LI-2002", 200), ("body:2", "ORD-XIX-1965", 738), ("body:2", "ACT-X-1897", 287), ("body:2", "ACT-IV-1882", 875), ("body:2", "ACT-XVI-1908", 770), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ORD-XIX-1965", 738), ("body:3", "ACT-III-1930", 795), ("body:3", "ACT-IX-1872", 122), ("body:3", "ORD-XXXII-1960", 98), ("body:3", "ORD-LII-2001", 637), ("body:10", "ACT-IX-1872", 122), ("body:12", "ACT-XXVI-1881", 548), ("body:18", "ACT-XIX-2017", 113), ("body:43", "ACT-IX-1872", 122), ("body:44", "ACT-III-1930", 795), ("body:45", "ACT-IX-1872", 122), ("body:49", "ACT-XXVI-1881", 548), ("body:53", "ACT-XIX-2017", 113), ("body:56", "ACT-IV-1882", 875), ("body:56", "ACT-IV-1882", 875), ("body:61", "ACT-XIX-2017", 113), ("body:61", "ACT-XIX-2017", 113), ("body:63", "ACT-IX-1872", 122), ("body:68", "ACT-XIX-2017", 113), ("body:68", "ACT-IX-1872", 122), ("body:68", "ACT-IV-1882", 875), ("body:68", "ACT-I-1877", 826), ("body:68", "ACT-III-1930", 795), ("body:68", "ACT-X-1897", 287), ("body:71", "ACT-XLV-1860", 652)]
def instr_267_defRefs : List (String × String × Nat) :=
  []
def instr_267 : Instr :=
  { code := "ACT-XXXI-2016",
    title := "Financial Institutions (Secured Transactions) Act, 2016",
    year := 2016,
    sections := instr_267_sections,
    defs := instr_267_defs,
    internalRefs := instr_267_internalRefs,
    externalRefs := instr_267_externalRefs,
    defRefs := instr_267_defRefs }
theorem instr_267_internal : internalFaults instr_267 = [] := by decide +kernel
theorem instr_267_omitted : omittedRefFaults instr_267 = [] := by decide +kernel
theorem instr_267_external : externalFaults statuteIndex instr_267 = [] := by decide +kernel
theorem instr_267_defrefs : defRefFaults instr_267 = [] := by decide +kernel

-- ACT-VI-2005: Fiscal Responsibility and Debt Limitation Act, 2005
def instr_268_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "expl", "cl:(p)", "cl:(q)", "def:annual budget statement", "def:debt reduction path", "def:debt-to-GDP ratio", "def:economic policy statements", "def:fiscal indicators", "def:guarantee", "def:Minister", "def:office", "def:prescribed", "def:principles of sound fiscal and debt management", "def:Federal fiscal deficit", "def:total expenditure", "def:total public debt", "def:total revenue", "def:total net revenue of Federal Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "expl", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov", "ss:(2)"] }]
def instr_268_defs : List String :=
  ["annual budget statement", "debt reduction path", "debt-to-GDP ratio", "economic policy statements", "fiscal indicators", "guarantee", "Minister", "office", "prescribed", "principles of sound fiscal and debt management", "Federal fiscal deficit", "total expenditure", "total public debt", "total revenue", "total net revenue of Federal Government"]
def instr_268_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "12", 12), ("body:2", "3", 2), ("body:4", "5", 4), ("body:4", "6", 5), ("body:4", "7", 6), ("body:5", "6", 5), ("body:6", "5", 4), ("body:9", "3", 2), ("body:10", "5", 4), ("body:10", "6", 5), ("body:10", "7", 6), ("body:10", "8", 8), ("body:10", "8", 8), ("body:14", "4", 3), ("body:17", "4", 3)]
def instr_268_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:12", "Fiscal Responsibility and Debt Limitation (Amendment) Act, 2022", 962)]
def instr_268_defRefs : List (String × String × Nat) :=
  []
def instr_268 : Instr :=
  { code := "ACT-VI-2005",
    title := "Fiscal Responsibility and Debt Limitation Act, 2005",
    year := 2005,
    sections := instr_268_sections,
    defs := instr_268_defs,
    internalRefs := instr_268_internalRefs,
    externalRefs := instr_268_externalRefs,
    defRefs := instr_268_defRefs }
theorem instr_268_internal : internalFaults instr_268 = [] := by decide +kernel
theorem instr_268_omitted : omittedRefFaults instr_268 = [] := by decide +kernel
theorem instr_268_external : externalFaults statuteIndex instr_268 = [("body:2", "the Constitution"), ("body:12", "Fiscal Responsibility and Debt Limitation (Amendment) Act, 2022")] := by decide +kernel
theorem instr_268_defrefs : defRefFaults instr_268 = [] := by decide +kernel

-- ACT-IV-1897: Fisheries Act, 1897
def instr_269_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "def:fish", "def:fixed engine", "def:private water"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] }]
def instr_269_defs : List String :=
  ["fish", "fixed engine", "private water"]
def instr_269_internalRefs : List (String × String × Nat) :=
  [("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5)]
def instr_269_externalRefs : List (String × String × Nat) :=
  [("body:2", "General Clauses Act, 1887", 962)]
def instr_269_defRefs : List (String × String × Nat) :=
  []
def instr_269 : Instr :=
  { code := "ACT-IV-1897",
    title := "Fisheries Act, 1897",
    year := 1897,
    sections := instr_269_sections,
    defs := instr_269_defs,
    internalRefs := instr_269_internalRefs,
    externalRefs := instr_269_externalRefs,
    defRefs := instr_269_defRefs }
theorem instr_269_internal : internalFaults instr_269 = [] := by decide +kernel
theorem instr_269_omitted : omittedRefFaults instr_269 = [] := by decide +kernel
theorem instr_269_external : externalFaults statuteIndex instr_269 = [("body:2", "General Clauses Act, 1887")] := by decide +kernel
theorem instr_269_defrefs : defRefFaults instr_269 = [] := by decide +kernel

-- ORD-XXIX-1977: Flour Milling Control and Development (Repeal) Ordinance, 1977
def instr_270_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "def:Present Value", "def:repealed Act"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_270_defs : List String :=
  ["Present Value", "repealed Act"]
def instr_270_internalRefs : List (String × String × Nat) :=
  [("body:5", "7", 6), ("body:8", "3", 2)]
def instr_270_externalRefs : List (String × String × Nat) :=
  [("body:2", "Flour Milling Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 431), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:14", "Flour Milling Control and Development Act, 1976", 962)]
def instr_270_defRefs : List (String × String × Nat) :=
  []
def instr_270 : Instr :=
  { code := "ORD-XXIX-1977",
    title := "Flour Milling Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_270_sections,
    defs := instr_270_defs,
    internalRefs := instr_270_internalRefs,
    externalRefs := instr_270_externalRefs,
    defRefs := instr_270_defRefs }
theorem instr_270_internal : internalFaults instr_270 = [] := by decide +kernel
theorem instr_270_omitted : omittedRefFaults instr_270 = [] := by decide +kernel
theorem instr_270_external : externalFaults statuteIndex instr_270 = [("body:2", "Flour Milling Control and Development Act, 1976"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:14", "Flour Milling Control and Development Act, 1976")] := by decide +kernel
theorem instr_270_defrefs : defRefFaults instr_270 = [] := by decide +kernel

-- ORD-XXVII-1978: Flying Clubs (Appointment of Administrators) Ordinance, 1978
def instr_271_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Club"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_271_defs : List String :=
  ["Club"]
def instr_271_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3)]
def instr_271_externalRefs : List (String × String × Nat) :=
  [("body:3", "Companies Act, 1913", 962)]
def instr_271_defRefs : List (String × String × Nat) :=
  []
def instr_271 : Instr :=
  { code := "ORD-XXVII-1978",
    title := "Flying Clubs (Appointment of Administrators) Ordinance, 1978",
    year := 1978,
    sections := instr_271_sections,
    defs := instr_271_defs,
    internalRefs := instr_271_internalRefs,
    externalRefs := instr_271_externalRefs,
    defRefs := instr_271_defRefs }
theorem instr_271_internal : internalFaults instr_271 = [] := by decide +kernel
theorem instr_271_omitted : omittedRefFaults instr_271 = [] := by decide +kernel
theorem instr_271_external : externalFaults statuteIndex instr_271 = [("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_271_defrefs : defRefFaults instr_271 = [] := by decide +kernel

-- ACT-XXX-2018: Foreign Assets (Declaration and Repatriation) Act, 2018
def instr_272_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "scl:(vi)", "expl", "scl:(vii)", "ss:(2)", "def:cost of acquisition of the mortgaged asset", "def:court of law", "def:declarant", "def:fair market value", "def:foreign assets", "def:government security", "def:liquid assets", "def:holder of public office", "def:Vice Chairman"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_272_defs : List String :=
  ["cost of acquisition of the mortgaged asset", "court of law", "declarant", "fair market value", "foreign assets", "government security", "liquid assets", "holder of public office", "Vice Chairman"]
def instr_272_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:4", "8", 7), ("body:5", "6", 5), ("body:5", "2", 1), ("body:5", "6", 5), ("body:6", "5", 4), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "5", 4), ("body:9", "5", 4), ("body:9", "8", 7), ("body:9", "6", 5), ("body:9", "8", 7), ("body:11", "8", 7), ("body:11", "5", 4), ("body:12", "7", 6), ("body:14", "5", 4), ("sch1:4", "5", 26)]
def instr_272_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1970", 80), ("body:2", "ORD-XLIX-2001", 333), ("body:8", "ORD-XLIX-2001", 333), ("body:11", "ORD-XLIX-2001", 333), ("body:13", "ORD-XLIX-2001", 333), ("body:13", "ACT-XXXIV-2017", 784), ("body:14", "ORD-XLIX-2001", 333)]
def instr_272_defRefs : List (String × String × Nat) :=
  []
def instr_272 : Instr :=
  { code := "ACT-XXX-2018",
    title := "Foreign Assets (Declaration and Repatriation) Act, 2018",
    year := 2018,
    sections := instr_272_sections,
    defs := instr_272_defs,
    internalRefs := instr_272_internalRefs,
    externalRefs := instr_272_externalRefs,
    defRefs := instr_272_defRefs }
theorem instr_272_internal : internalFaults instr_272 = [] := by decide +kernel
theorem instr_272_omitted : omittedRefFaults instr_272 = [] := by decide +kernel
theorem instr_272_external : externalFaults statuteIndex instr_272 = [] := by decide +kernel
theorem instr_272_defrefs : defRefFaults instr_272 = [] := by decide +kernel

-- ACT-LXXIX-1975: Foreign Cultural Associations (Regulation of Functioning) Act, 1975
def instr_273_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:foreign cultural association", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_273_defs : List String :=
  ["foreign cultural association", "prescribed"]
def instr_273_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:5", "3", 2), ("body:13", "3", 2)]
def instr_273_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIII-1956", 833)]
def instr_273_defRefs : List (String × String × Nat) :=
  []
def instr_273 : Instr :=
  { code := "ACT-LXXIX-1975",
    title := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975",
    year := 1975,
    sections := instr_273_sections,
    defs := instr_273_defs,
    internalRefs := instr_273_internalRefs,
    externalRefs := instr_273_externalRefs,
    defRefs := instr_273_defRefs }
theorem instr_273_internal : internalFaults instr_273 = [] := by decide +kernel
theorem instr_273_omitted : omittedRefFaults instr_273 = [] := by decide +kernel
theorem instr_273_external : externalFaults statuteIndex instr_273 = [] := by decide +kernel
theorem instr_273_defrefs : defRefFaults instr_273 = [] := by decide +kernel

-- ORD-L-2001: Foreign Currency Accounts (Protection) Ordinance, 2001
def instr_274_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:authorised dealer", "def:foreign currency", "def:foreign currency accounts", "def:State Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_274_defs : List String :=
  ["authorised dealer", "foreign currency", "foreign currency accounts", "State Bank"]
def instr_274_internalRefs : List (String × String × Nat) :=
  []
def instr_274_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1947", 276), ("body:2", "ACT-XXXIII-1956", 833), ("body:5", "ACT-VII-1947", 276), ("body:5", "ACT-IV-1969", 150), ("body:5", "Income Tax Ordinance, 1979", 962), ("body:5", "ACT-XII-1992", 730)]
def instr_274_defRefs : List (String × String × Nat) :=
  []
def instr_274 : Instr :=
  { code := "ORD-L-2001",
    title := "Foreign Currency Accounts (Protection) Ordinance, 2001",
    year := 2001,
    sections := instr_274_sections,
    defs := instr_274_defs,
    internalRefs := instr_274_internalRefs,
    externalRefs := instr_274_externalRefs,
    defRefs := instr_274_defRefs }
theorem instr_274_internal : internalFaults instr_274 = [] := by decide +kernel
theorem instr_274_omitted : omittedRefFaults instr_274 = [] := by decide +kernel
theorem instr_274_external : externalFaults statuteIndex instr_274 = [("body:5", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_274_defrefs : defRefFaults instr_274 = [] := by decide +kernel

-- ACT-XXII-1972: Foreign Exchange (Prevention of Payments) Act, 1972
def instr_275_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] }]
def instr_275_defs : List String :=
  []
def instr_275_internalRefs : List (String × String × Nat) :=
  []
def instr_275_externalRefs : List (String × String × Nat) :=
  [("body:2", "Foreign Exchange Repatriation Regulation, 1972", 962), ("body:6A", "Foreign Exchange (Repatriation) Regulation, 1972", 962)]
def instr_275_defRefs : List (String × String × Nat) :=
  []
def instr_275 : Instr :=
  { code := "ACT-XXII-1972",
    title := "Foreign Exchange (Prevention of Payments) Act, 1972",
    year := 1972,
    sections := instr_275_sections,
    defs := instr_275_defs,
    internalRefs := instr_275_internalRefs,
    externalRefs := instr_275_externalRefs,
    defRefs := instr_275_defRefs }
theorem instr_275_internal : internalFaults instr_275 = [] := by decide +kernel
theorem instr_275_omitted : omittedRefFaults instr_275 = [] := by decide +kernel
theorem instr_275_external : externalFaults statuteIndex instr_275 = [("body:2", "Foreign Exchange Repatriation Regulation, 1972"), ("body:6A", "Foreign Exchange (Repatriation) Regulation, 1972")] := by decide +kernel
theorem instr_275_defrefs : defRefFaults instr_275 = [] := by decide +kernel

-- ACT-IV-1998: Foreign Exchange (Temporary Restrictions) Act, 1998
def instr_276_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_276_defs : List String :=
  []
def instr_276_internalRefs : List (String × String × Nat) :=
  [("body:4", "2", 1), ("body:4", "2", 1)]
def instr_276_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XII-1992", 730), ("body:3", "ACT-XII-1992", 730), ("body:5", "Foreign Exchange (Temporary Restrictions) Ordinance, 1998", 962)]
def instr_276_defRefs : List (String × String × Nat) :=
  []
def instr_276 : Instr :=
  { code := "ACT-IV-1998",
    title := "Foreign Exchange (Temporary Restrictions) Act, 1998",
    year := 1998,
    sections := instr_276_sections,
    defs := instr_276_defs,
    internalRefs := instr_276_internalRefs,
    externalRefs := instr_276_externalRefs,
    defRefs := instr_276_defRefs }
theorem instr_276_internal : internalFaults instr_276 = [] := by decide +kernel
theorem instr_276_omitted : omittedRefFaults instr_276 = [] := by decide +kernel
theorem instr_276_external : externalFaults statuteIndex instr_276 = [("body:5", "Foreign Exchange (Temporary Restrictions) Ordinance, 1998")] := by decide +kernel
theorem instr_276_defrefs : defRefFaults instr_276 = [] := by decide +kernel

-- ACT-VII-1947: Foreign Exchange Regulation Act, 1947
def instr_277_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(ab)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:Appellate Board", "def:authorised dealer", "def:authorized money changer", "def:currency", "def:exchange company", "def:foreign currency", "def:foreign exchange", "def:foreign security", "def:gold", "def:prescribed", "def:security", "def:silver", "def:transfer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3AA", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)"] },
   { ctx := "body", label := "3B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "prov", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1A)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "expl", "ss:(3A)", "ss:(3B)", "ss:(4)"] },
   { ctx := "body", label := "19A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(3A)", "ss:(3B)", "ss:(4)"] },
   { ctx := "body", label := "23A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "23B", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(9)", "ss:(8)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "23C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "expl", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "23D", omitted := false, subs := [] },
   { ctx := "body", label := "23E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "23F", omitted := false, subs := [] },
   { ctx := "body", label := "23G", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23H", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23I", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "23J", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23K", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] }]
def instr_277_defs : List String :=
  ["Appellate Board", "authorised dealer", "authorized money changer", "currency", "exchange company", "foreign currency", "foreign exchange", "foreign security", "gold", "prescribed", "security", "silver", "transfer"]
def instr_277_internalRefs : List (String × String × Nat) :=
  [("body:2", "23C", 29), ("body:2", "3", 2), ("body:2", "3A", 3), ("body:2", "3AA", 4), ("body:5", "4", 6), ("body:6", "5", 7), ("body:8", "23", 26), ("body:19", "23", 26), ("body:19A", "19", 21), ("body:22", "19", 21), ("body:23", "3", 2), ("body:23", "3A", 3), ("body:23", "3AA", 4), ("body:23", "3B", 5), ("body:23", "4", 6), ("body:23", "10", 12), ("body:23", "12", 14), ("body:23", "20", 23), ("body:23", "3", 2), ("body:23", "3A", 3), ("body:23", "3AA", 4), ("body:23A", "23", 26), ("body:23B", "4", 6), ("body:23B", "10", 12), ("body:23B", "12", 14), ("body:23B", "20", 23), ("body:23B", "23C", 29), ("body:23C", "23B", 28), ("body:23G", "23B", 28), ("body:23H", "23B", 28), ("body:23J", "23C", 29), ("body:23K", "3", 2), ("body:23K", "3A", 3), ("body:23K", "3AA", 4), ("body:23K", "3B", 5), ("body:23K", "4", 6), ("body:23K", "20", 23), ("body:24", "5", 7), ("body:24", "9", 11)]
def instr_277_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 833), ("body:3AA", "Companies Ordinance, 1984", 962), ("body:8", "ACT-IV-1969", 150), ("body:19", "ACT-V-1898", 109), ("body:19", "Income Tax Ordinance, 1979", 962), ("body:21", "ACT-XXVI-1881", 548), ("body:23", "ACT-V-1898", 109), ("body:23", "ACT-V-1898", 109), ("body:23", "Income Tax Ordinance, 1979", 962), ("body:23", "ACT-XLV-1860", 652), ("body:23A", "ACT-V-1898", 109), ("body:23A", "ACT-V-1898", 109), ("body:23A", "ACT-XLV-1860", 652), ("body:23A", "ACT-V-1898", 109), ("body:23E", "ACT-V-1908", 108), ("body:23F", "ACT-XLV-1860", 652), ("body:23F", "ACT-V-1898", 109), ("body:23G", "Insolvency (Karachi Division) Act, 1909", 962), ("body:23G", "ACT-V-1920", 737), ("body:23J", "ORD-LVII-1962", 49), ("body:23J", "Companies Ordinance 1984", 962)]
def instr_277_defRefs : List (String × String × Nat) :=
  []
def instr_277 : Instr :=
  { code := "ACT-VII-1947",
    title := "Foreign Exchange Regulation Act, 1947",
    year := 1947,
    sections := instr_277_sections,
    defs := instr_277_defs,
    internalRefs := instr_277_internalRefs,
    externalRefs := instr_277_externalRefs,
    defRefs := instr_277_defRefs }
theorem instr_277_internal : internalFaults instr_277 = [] := by decide +kernel
theorem instr_277_omitted : omittedRefFaults instr_277 = [] := by decide +kernel
theorem instr_277_external : externalFaults statuteIndex instr_277 = [("body:3AA", "Companies Ordinance, 1984"), ("body:19", "Income Tax Ordinance, 1979"), ("body:23", "Income Tax Ordinance, 1979"), ("body:23G", "Insolvency (Karachi Division) Act, 1909"), ("body:23J", "Companies Ordinance 1984")] := by decide +kernel
theorem instr_277_defrefs : defRefFaults instr_277 = [] := by decide +kernel

-- ACT-XXXV-2022: Foreign Investment (Promotion and Protection) Act, 2022
def instr_278_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:concerned Government", "def:enterprise", "def:export processing zone", "def:Federal Government", "def:Federal Government entity", "def:financial institution", "def:Government servant", "def:ICT", "def:investment", "def:investment agreement", "def:investment incentive", "def:investor", "def:protected account", "def:protected benefit", "def:Provincial Government", "def:Provincial Government entity", "def:qualified investment", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "8A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "16A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partVII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partVII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partVII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partVII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partVII/c", omitted := false, subs := ["expl"] },
   { ctx := "sch2", label := "partVII/2", omitted := false, subs := ["prov"] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch3", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_278_defs : List String :=
  ["concerned Government", "enterprise", "export processing zone", "Federal Government", "Federal Government entity", "financial institution", "Government servant", "ICT", "investment", "investment agreement", "investment incentive", "investor", "protected account", "protected benefit", "Provincial Government", "Provincial Government entity", "qualified investment", "Schedule"]
def instr_278_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("sch2:8A", "3", 2), ("sch2:partVII/2", "6", 5)]
def instr_278_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-IV-1980", 236), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-LXXI-1973", 102), ("body:2", "ACT-XIX-2017", 113), ("body:4", "ORD-XLIX-2001", 333), ("body:4", "ACT-VII-1990", 796), ("body:4", "Finance Act, 2022", 962), ("body:4", "ACT-IV-1969", 150), ("body:4", "ORD-LVII-1962", 49), ("body:4", "Foreign Exchange Regulations Act, 1947", 962), ("body:4", "ORD-IV-1980", 236), ("body:12", "ACT-XIV-2013", 254), ("body:13", "ORD-V-2003", 121), ("sch2:8A", "ORD-XXXVI-1971", 957), ("sch2:8A", "ORD-XXXVI-1971", 957), ("sch2:16A", "ACT-IV-1969", 150), ("sch2:16A", "ACT-IV-1969", 150), ("sch2:16A", "ACT-IV-1969", 150), ("sch2:partVII/c", "ACT-IV-1969", 150), ("sch2:partVII/2", "ORD-XLIX-2001", 333), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015", 962), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015", 962), ("sch2:partVII/2", "ORD-XLIX-2001", 333), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch2:partVII/2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partVII/2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch2:partVII/2", "ORD-XLIX-2001", 333), ("sch2:partVII/2", "ORD-XLIX-2001", 333), ("sch3:1", "ORD-XLIX-2001", 333), ("sch3:1", "ORD-XLIX-2001", 333), ("sch3:1", "ORD-XLIX-2001", 333), ("sch3:1", "Applicability of the Foreign Exchange Regulations Act, 1947", 962), ("sch3:1", "ORD-LVII-1962", 49), ("sch3:1", "Export Processing Zones from Foreign Exchange Regulations Act, 1947", 962), ("sch3:1", "Export Processing Zones from the Insurance Act, 1938", 962), ("sch3:1", "Pakistan Insurance Corporation Act, 1957", 962), ("sch3:1", "ORD-IV-1980", 236), ("sch3:1", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch3:1", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch3:1", "WWF Ordinance, 1971", 962), ("sch3:1", "Balochistan Companies Profits (Workers Participation) Act, 2022", 962), ("sch3:1", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch3:1", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch3:1", "ACT-XXXI-1946", 279), ("sch3:1", "ACT-II-1899", 829), ("sch3:1", "ACT-XVI-1908", 770), ("sch3:1", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch3:1", "ACT-II-1899", 829), ("sch3:1", "Regulation of Mines and Oilfields and Mineral Development (Government Control) Act, 1948", 962), ("sch3:1", "Finance Act, 2022", 962), ("sch3:2", "ORD-XLIX-2001", 333), ("sch3:2", "Balochistan Sales Tax on Services Act, 2015", 962), ("sch3:2", "Sales Tax on Services Act, 2011", 962), ("sch3:3", "ORD-XLIX-2001", 333), ("sch3:3", "ACT-XII-1968", 114), ("sch3:4", "ORD-XLIX-2001", 333)]
def instr_278_externalRefs_1 : List (String × String × Nat) :=
  [("sch3:4", "ACT-II-1899", 829), ("sch3:5", "ORD-XLIX-2001", 333)]
def instr_278_externalRefs : List (String × String × Nat) :=
  instr_278_externalRefs_0 ++ (instr_278_externalRefs_1)
def instr_278_defRefs : List (String × String × Nat) :=
  []
def instr_278 : Instr :=
  { code := "ACT-XXXV-2022",
    title := "Foreign Investment (Promotion and Protection) Act, 2022",
    year := 2022,
    sections := instr_278_sections,
    defs := instr_278_defs,
    internalRefs := instr_278_internalRefs,
    externalRefs := instr_278_externalRefs,
    defRefs := instr_278_defRefs }
theorem instr_278_internal : internalFaults instr_278 = [] := by decide +kernel
theorem instr_278_omitted : omittedRefFaults instr_278 = [] := by decide +kernel
def instr_278_external_expected_0 : List (String × String) :=
  [("body:4", "Finance Act, 2022"), ("body:4", "Foreign Exchange Regulations Act, 1947"), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015"), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015"), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014"), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014"), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022"), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022"), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch3:1", "Applicability of the Foreign Exchange Regulations Act, 1947"), ("sch3:1", "Export Processing Zones from Foreign Exchange Regulations Act, 1947"), ("sch3:1", "Export Processing Zones from the Insurance Act, 1938"), ("sch3:1", "Pakistan Insurance Corporation Act, 1957"), ("sch3:1", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch3:1", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch3:1", "WWF Ordinance, 1971"), ("sch3:1", "Balochistan Companies Profits (Workers Participation) Act, 2022"), ("sch3:1", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch3:1", "Balochistan Workers Welfare Fund Act, 2022"), ("sch3:1", "Sindh Workers Welfare Fund Act, 2014"), ("sch3:1", "Regulation of Mines and Oilfields and Mineral Development (Government Control) Act, 1948"), ("sch3:1", "Finance Act, 2022"), ("sch3:2", "Balochistan Sales Tax on Services Act, 2015"), ("sch3:2", "Sales Tax on Services Act, 2011")]
theorem instr_278_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_278_externalRefs_0, []⟩ = instr_278_external_expected_0 := by decide +kernel
def instr_278_external_expected_1 : List (String × String) :=
  []
theorem instr_278_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_278_externalRefs_1, []⟩ = instr_278_external_expected_1 := by decide +kernel
theorem instr_278_external : externalFaults statuteIndex instr_278 = instr_278_external_expected_0 ++ (instr_278_external_expected_1) :=
  ((splitExternal statuteIndex instr_278 instr_278_externalRefs_0 (instr_278_externalRefs_1) rfl).trans
    (appEq instr_278_external_0 instr_278_external_1))
theorem instr_278_defrefs : defRefFaults instr_278 = [] := by decide +kernel

-- ACT-XLII-1976: Foreign Private Investment (Promotion and Protection) Act, 1976
def instr_279_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "def:foreign capital", "def:foreign private investment", "def:industrial undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := true, subs := [] }]
def instr_279_defs : List String :=
  ["foreign capital", "foreign private investment", "industrial undertaking"]
def instr_279_internalRefs : List (String × String × Nat) :=
  []
def instr_279_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:6", "ACT-VII-1947", 276)]
def instr_279_defRefs : List (String × String × Nat) :=
  []
def instr_279 : Instr :=
  { code := "ACT-XLII-1976",
    title := "Foreign Private Investment (Promotion and Protection) Act, 1976",
    year := 1976,
    sections := instr_279_sections,
    defs := instr_279_defs,
    internalRefs := instr_279_internalRefs,
    externalRefs := instr_279_externalRefs,
    defRefs := instr_279_defRefs }
theorem instr_279_internal : internalFaults instr_279 = [] := by decide +kernel
theorem instr_279_omitted : omittedRefFaults instr_279 = [] := by decide +kernel
theorem instr_279_external : externalFaults statuteIndex instr_279 = [("body:2", "Companies Act, 1913")] := by decide +kernel
theorem instr_279_defrefs : defRefFaults instr_279 = [] := by decide +kernel

-- ACT-XXXI-1946: Foreigners Act, 1946
def instr_280_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:foreigner", "def:prescribed", "def:specified"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13A", omitted := false, subs := [] },
   { ctx := "body", label := "13B", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "14B", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "14C", omitted := false, subs := [] },
   { ctx := "body", label := "14D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_280_defs : List String :=
  ["foreigner", "prescribed", "specified"]
def instr_280_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:9", "8", 7), ("body:13", "3", 2), ("body:14", "3", 2)]
def instr_280_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXV-1952", 802), ("body:9", "Evidence Act, 1872", 962), ("body:14A", "ACT-V-1898", 109), ("body:14D", "ORD-VIII-2000", 502), ("body:16", "ACT-XVI-1939", 771), ("body:16", "ACT-XX-1974", 675), ("body:17", "Alien Registration Authority (Composition and Functions) Order, 2001", 962), ("body:17", "ORD-VIII-2000", 502)]
def instr_280_defRefs : List (String × String × Nat) :=
  []
def instr_280 : Instr :=
  { code := "ACT-XXXI-1946",
    title := "Foreigners Act, 1946",
    year := 1946,
    sections := instr_280_sections,
    defs := instr_280_defs,
    internalRefs := instr_280_internalRefs,
    externalRefs := instr_280_externalRefs,
    defRefs := instr_280_defRefs }
theorem instr_280_internal : internalFaults instr_280 = [] := by decide +kernel
theorem instr_280_omitted : omittedRefFaults instr_280 = [] := by decide +kernel
theorem instr_280_external : externalFaults statuteIndex instr_280 = [("body:9", "Evidence Act, 1872"), ("body:17", "Alien Registration Authority (Composition and Functions) Order, 2001")] := by decide +kernel
theorem instr_280_defrefs : defRefFaults instr_280 = [] := by decide +kernel

-- ACT-XVI-1927: Forest Act, 1927
def instr_281_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4A)", "ss:(5)", "ss:(6)", "ss:(7)", "def:cattle", "def:Forest-officer", "def:forest-offence", "def:forest-produce", "def:owner", "def:river", "def:timber", "def:tree"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "41A", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "85A", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := true, subs := [] }]
def instr_281_defs : List String :=
  ["cattle", "Forest-officer", "forest-offence", "forest-produce", "owner", "river", "timber", "tree"]
def instr_281_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:6", "4", 3), ("body:6", "4", 3), ("body:7", "6", 5), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5), ("body:9", "7", 6), ("body:9", "20", 19), ("body:9", "6", 5), ("body:13", "12", 11), ("body:14", "12", 11), ("body:16", "15", 14), ("body:17", "11", 10), ("body:17", "12", 11), ("body:17", "15", 14), ("body:17", "16", 15), ("body:17", "11", 10), ("body:17", "12", 11), ("body:17", "15", 14), ("body:17", "16", 15), ("body:18", "17", 16), ("body:18", "17", 16), ("body:18", "17", 16), ("body:20", "6", 5), ("body:20", "9", 8), ("body:20", "17", 16), ("body:20", "11", 10), ("body:22", "15", 14), ("body:22", "18", 17), ("body:22", "20", 19), ("body:22", "15", 14), ("body:22", "18", 17), ("body:22", "15", 14), ("body:22", "18", 17), ("body:22", "15", 14), ("body:22", "12", 11), ("body:22", "16", 15), ("body:23", "20", 19), ("body:24", "23", 22), ("body:24", "15", 14), ("body:24", "14", 13), ("body:26", "5", 4), ("body:26", "15", 14), ("body:26", "23", 22), ("body:31", "30", 29), ("body:32", "30", 29), ("body:32", "30", 29), ("body:32", "29", 28), ("body:33", "30", 29), ("body:33", "32", 31), ("body:33", "30", 29), ("body:33", "30", 29), ("body:33", "30", 29), ("body:33", "30", 29), ("body:33", "32", 31), ("body:34", "32", 31), ("body:34", "30", 29), ("body:34", "33", 32), ("body:34", "29", 28), ("body:36", "35", 34), ("body:41A", "41", 40), ("body:41A", "41", 40), ("body:42", "41", 40), ("body:43", "41", 40), ("body:45", "41", 40), ("body:45", "51", 51), ("body:46", "45", 45), ("body:48", "46", 46), ("body:48", "47", 47), ("body:48", "47", 47), ("body:49", "45", 45), ("body:50", "51", 51), ("body:51", "45", 45), ("body:53", "52", 52), ("body:53", "52", 52), ("body:58", "52", 52), ("body:58", "52", 52), ("body:59", "55", 55), ("body:59", "56", 56), ("body:59", "57", 57), ("body:59", "52", 52), ("body:59", "55", 55), ("body:59", "56", 56), ("body:59", "57", 57), ("body:60", "55", 55), ("body:60", "57", 57), ("body:60", "59", 59), ("body:61", "52", 52), ("body:64", "30", 29), ("body:65", "64", 64), ("body:68", "62", 62), ("body:68", "63", 63), ("body:71", "70", 70)]
def instr_281_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-I-1894", 409), ("body:11", "ACT-I-1894", 409), ("body:20", "ACT-I-1894", 409), ("body:37", "ACT-I-1894", 409), ("body:63", "ACT-XLV-1860", 652), ("body:67", "ACT-V-1898", 109), ("body:70", "ACT-I-1871", 76), ("body:70", "ACT-I-1871", 76), ("body:71", "ACT-I-1871", 76), ("body:72", "ACT-V-1898", 109), ("body:73", "ACT-XLV-1860", 652), ("body:84", "ACT-I-1894", 409), ("body:84", "ACT-I-1894", 409), ("body:85", "ACT-IX-1872", 122)]
def instr_281_defRefs : List (String × String × Nat) :=
  []
def instr_281 : Instr :=
  { code := "ACT-XVI-1927",
    title := "Forest Act, 1927",
    year := 1927,
    sections := instr_281_sections,
    defs := instr_281_defs,
    internalRefs := instr_281_internalRefs,
    externalRefs := instr_281_externalRefs,
    defRefs := instr_281_defRefs }
theorem instr_281_internal : internalFaults instr_281 = [] := by decide +kernel
theorem instr_281_omitted : omittedRefFaults instr_281 = [] := by decide +kernel
theorem instr_281_external : externalFaults statuteIndex instr_281 = [] := by decide +kernel
theorem instr_281_defrefs : defRefFaults instr_281 = [] := by decide +kernel

-- ORD-LXXXVIII-2002: Foundation University Ordinance, 2002
def instr_282_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "def:Academic Council", "def:Affiliate Institution", "def:Authority", "def:Board of Governor", "def:Chairman", "def:Chancellor", "def:College", "def:President", "def:Committee", "def:Deans", "def:Director", "def:Faculty", "def:Head", "def:Patron", "def:Prescribed", "def:Principal", "def:Registrar", "def:Rector", "def:Rules", "def:Teaching Department", "def:HEC", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(d)", "ss:(2)", "ss:(3)", "cl:(e)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_282_defs : List String :=
  ["Academic Council", "Affiliate Institution", "Authority", "Board of Governor", "Chairman", "Chancellor", "College", "President", "Committee", "Deans", "Director", "Faculty", "Head", "Patron", "Prescribed", "Principal", "Registrar", "Rector", "Rules", "Teaching Department", "HEC", "University", "University Teacher"]
def instr_282_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6)]
def instr_282_externalRefs : List (String × String × Nat) :=
  [("body:6", "ORD-LIII-2002", 311)]
def instr_282_defRefs : List (String × String × Nat) :=
  []
def instr_282 : Instr :=
  { code := "ORD-LXXXVIII-2002",
    title := "Foundation University Ordinance, 2002",
    year := 2002,
    sections := instr_282_sections,
    defs := instr_282_defs,
    internalRefs := instr_282_internalRefs,
    externalRefs := instr_282_externalRefs,
    defRefs := instr_282_defRefs }
theorem instr_282_internal : internalFaults instr_282 = [] := by decide +kernel
theorem instr_282_omitted : omittedRefFaults instr_282 = [] := by decide +kernel
theorem instr_282_external : externalFaults statuteIndex instr_282 = [] := by decide +kernel
theorem instr_282_defrefs : defRefFaults instr_282 = [] := by decide +kernel

-- ORD-XXVI-1959: Frontier Corps Ordinance, 1959
def instr_283_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:active service", "def:Commandant", "def:custody", "def:Deputy Inspector General", "def:Frontier Corps", "def:Inspector General", "def:Junior Commissioned Officer", "def:member of the Frontier Corps", "def:officer", "def:Political Officer", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "scl:(i)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "27", omitted := true, subs := [] }]
def instr_283_defs : List String :=
  ["active service", "Commandant", "custody", "Deputy Inspector General", "Frontier Corps", "Inspector General", "Junior Commissioned Officer", "member of the Frontier Corps", "officer", "Political Officer", "prescribed"]
def instr_283_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "5", 4), ("body:2", "5", 4), ("body:6", "5", 4), ("body:8", "5", 4), ("body:8", "5", 4), ("body:9", "8", 7), ("body:10", "5", 4), ("body:12", "10", 9), ("body:12", "10", 9), ("body:16", "5", 4), ("body:26", "5", 4), ("body:26", "10", 9), ("body:26", "12", 11)]
def instr_283_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:17", "ACT-V-1898", 109), ("body:17", "ACT-V-1898", 109)]
def instr_283_defRefs : List (String × String × Nat) :=
  []
def instr_283 : Instr :=
  { code := "ORD-XXVI-1959",
    title := "Frontier Corps Ordinance, 1959",
    year := 1959,
    sections := instr_283_sections,
    defs := instr_283_defs,
    internalRefs := instr_283_internalRefs,
    externalRefs := instr_283_externalRefs,
    defRefs := instr_283_defRefs }
theorem instr_283_internal : internalFaults instr_283 = [] := by decide +kernel
theorem instr_283_omitted : omittedRefFaults instr_283 = [] := by decide +kernel
theorem instr_283_external : externalFaults statuteIndex instr_283 = [] := by decide +kernel
theorem instr_283_defrefs : defRefFaults instr_283 = [] := by decide +kernel

-- ACT-LX-1973: Funds Vesting in the President (Transfer) Act, 1973
def instr_284_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] }]
def instr_284_defs : List String :=
  []
def instr_284_internalRefs : List (String × String × Nat) :=
  []
def instr_284_externalRefs : List (String × String × Nat) :=
  []
def instr_284_defRefs : List (String × String × Nat) :=
  []
def instr_284 : Instr :=
  { code := "ACT-LX-1973",
    title := "Funds Vesting in the President (Transfer) Act, 1973",
    year := 1973,
    sections := instr_284_sections,
    defs := instr_284_defs,
    internalRefs := instr_284_internalRefs,
    externalRefs := instr_284_externalRefs,
    defRefs := instr_284_defRefs }
theorem instr_284_internal : internalFaults instr_284 = [] := by decide +kernel
theorem instr_284_omitted : omittedRefFaults instr_284 = [] := by decide +kernel
theorem instr_284_external : externalFaults statuteIndex instr_284 = [] := by decide +kernel
theorem instr_284_defrefs : defRefFaults instr_284 = [] := by decide +kernel

-- ACT-XIV-2016: Futures Market Act, 2016
def instr_285_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "expl", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "cl:(c)", "cl:(d)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "ss:(33)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)", "ss:(42)", "ss:(43)", "ss:(44)", "ss:(45)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(46)", "ss:(47)", "ss:(48)", "ss:(49)", "ss:(50)", "ss:(51)", "ss:(52)", "ss:(53)", "def:accredited", "def:bank", "def:clearing facility", "def:clearing house", "def:clearing member", "def:control", "def:Court", "def:customer", "def:customer assets", "def:customer money", "def:default proceedings", "def:default regulations", "def:derivative contract", "def:family", "def:financial instrument", "def:futures adviser", "def:futures broker", "def:futures contract", "def:futures exchange", "def:futures market", "def:licensed person", "def:majority shareholder", "def:margin", "def:market contract", "def:money", "def:prescribed", "def:quotation and trade reporting system", "def:record", "def:regulated activity", "def:regulated person", "def:regulations", "def:representative", "def:rules", "def:securities broker", "def:senior management officers", "def:securities exchange", "def:trading in futures contracts", "def:TRE certificate", "def:TRE certificate holder"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(c)", "cl:(d)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(xxx)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "def:central depository", "def:defaulter", "def:market charge", "def:market collateral"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "cl:(e)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(d)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "ss:(3)", "expl"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] }]
def instr_285_defs : List String :=
  ["accredited", "bank", "clearing facility", "clearing house", "clearing member", "control", "Court", "customer", "customer assets", "customer money", "default proceedings", "default regulations", "derivative contract", "family", "financial instrument", "futures adviser", "futures broker", "futures contract", "futures exchange", "futures market", "licensed person", "majority shareholder", "margin", "market contract", "money", "prescribed", "quotation and trade reporting system", "record", "regulated activity", "regulated person", "regulations", "representative", "rules", "securities broker", "senior management officers", "securities exchange", "trading in futures contracts", "TRE certificate", "TRE certificate holder", "central depository", "defaulter", "market charge", "market collateral"]
def instr_285_internalRefs : List (String × String × Nat) :=
  [("body:2", "50", 49), ("body:2", "24", 23), ("body:2", "5", 4), ("body:2", "46", 45), ("body:3", "5", 4), ("body:7", "5", 4), ("body:13", "16", 15), ("body:16", "4", 3), ("body:16", "5", 4), ("body:16", "12", 11), ("body:16", "13", 12), ("body:17", "16", 15), ("body:22", "24", 23), ("body:25", "26", 25), ("body:25", "27", 26), ("body:26", "24", 23), ("body:32", "13", 12), ("body:33", "24", 23), ("body:33", "23", 22), ("body:33", "31", 30), ("body:33", "32", 31), ("body:34", "33", 32), ("body:40", "38", 37), ("body:50", "55", 54), ("body:51", "95", 94), ("body:52", "51", 50), ("body:52", "95", 94), ("body:52", "51", 50), ("body:56", "55", 54), ("body:58", "114", 113), ("body:62", "114", 113), ("body:64", "114", 113), ("body:66", "70", 69), ("body:69", "62", 61), ("body:69", "63", 62), ("body:70", "68", 67), ("body:70", "69", 68), ("body:70", "62", 61), ("body:70", "63", 62), ("body:71", "73", 72), ("body:84", "82", 81), ("body:84", "83", 82), ("body:86", "87", 86), ("body:86", "88", 87), ("body:86", "89", 88), ("body:94", "98", 97), ("body:94", "98", 97), ("body:94", "98", 97), ("body:94", "98", 97), ("body:94", "95", 94), ("body:96", "98", 97), ("body:96", "49", 48), ("body:96", "54", 53), ("body:98", "94", 93), ("body:98", "96", 95), ("body:98", "94", 93), ("body:98", "96", 95), ("body:104", "72", 71), ("body:104", "76", 75), ("body:104", "77", 76), ("body:104", "78", 77), ("body:104", "79", 78), ("body:104", "80", 79), ("body:104", "3", 2), ("body:104", "22", 21), ("body:104", "47", 46), ("body:107", "106", 105)]
def instr_285_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-X-1961", 87), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ACT-XLII-1997", 801), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:4", "Securities and Exchange Ordinance 1969", 962), ("body:21", "ACT-XIX-1997", 77), ("body:21", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:47", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:85", "ACT-V-1908", 108), ("body:85", "ACT-XLV-1860", 652), ("body:92", "Companies Ordinance, 1984", 962), ("body:92", "Companies Ordinance, 1984", 962), ("body:106", "ACT-XLII-1997", 801), ("body:107", "ACT-XLII-1997", 801), ("body:107", "ACT-V-1908", 108), ("body:107", "ACT-V-1908", 108), ("body:108", "ACT-V-1898", 109), ("body:109", "ACT-V-1898", 109), ("body:109", "ACT-V-1898", 109), ("body:109", "ACT-V-1898", 109), ("body:113", "ACT-IX-1872", 122), ("body:113", "ACT-XXVI-1881", 548), ("body:113", "ACT-IV-1882", 875), ("body:113", "Companies Ordinance, 1984", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:124", "Securities and Exchange Ordinance, 1969", 962)]
def instr_285_defRefs : List (String × String × Nat) :=
  []
def instr_285 : Instr :=
  { code := "ACT-XIV-2016",
    title := "Futures Market Act, 2016",
    year := 2016,
    sections := instr_285_sections,
    defs := instr_285_defs,
    internalRefs := instr_285_internalRefs,
    externalRefs := instr_285_externalRefs,
    defRefs := instr_285_defRefs }
theorem instr_285_internal : internalFaults instr_285 = [] := by decide +kernel
theorem instr_285_omitted : omittedRefFaults instr_285 = [] := by decide +kernel
theorem instr_285_external : externalFaults statuteIndex instr_285 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:4", "Securities and Exchange Ordinance 1969"), ("body:21", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:47", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:92", "Companies Ordinance, 1984"), ("body:92", "Companies Ordinance, 1984"), ("body:113", "Companies Ordinance, 1984"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:124", "Securities and Exchange Ordinance, 1969")] := by decide +kernel
theorem instr_285_defrefs : defRefFaults instr_285 = [] := by decide +kernel

-- ACT-XI-2016: Gas (Theft Control and Recovery) Act. 2016
def instr_286_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "def:auxiliary pipeline", "def:consumer", "def:distribution pipeline", "def:domestic consumer", "def:gas", "def:gas pipeline", "def:gas sales agreement", "def:Gas Utility Company", "def:Gas Utility Court", "def:informer", "def:main pipeline", "def:meter", "def:person", "def:successor-in-interest", "def:sums due", "def:Sui Northern Gas Pipelines Limited", "def:Sui Southern Gas Company Limited", "def:tamper", "def:unauthorized use of gas"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_286_defs : List String :=
  ["auxiliary pipeline", "consumer", "distribution pipeline", "domestic consumer", "gas", "gas pipeline", "gas sales agreement", "Gas Utility Company", "Gas Utility Court", "informer", "main pipeline", "meter", "person", "successor-in-interest", "sums due", "Sui Northern Gas Pipelines Limited", "Sui Southern Gas Company Limited", "tamper", "unauthorized use of gas"]
def instr_286_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:8", "7", 6), ("body:8", "7", 6), ("body:10", "13", 12), ("body:20", "14", 13), ("body:20", "19", 18), ("body:21", "14", 13), ("body:21", "19", 18), ("body:22", "14", 13), ("body:22", "19", 18), ("body:25", "12", 11)]
def instr_286_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XVII-2002", 569), ("body:5", "ACT-V-1908", 108), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-V-1908", 108), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-XLV-1860", 652), ("body:5", "ACT-V-1898", 109), ("body:6", "ACT-V-1908", 108), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-V-1908", 108), ("body:10", "ACT-V-1908", 108), ("body:10", "ACT-V-1908", 108), ("body:13", "ACT-V-1908", 108), ("body:24", "ACT-V-1898", 109), ("body:27", "ACT-V-1898", 109)]
def instr_286_defRefs : List (String × String × Nat) :=
  []
def instr_286 : Instr :=
  { code := "ACT-XI-2016",
    title := "Gas (Theft Control and Recovery) Act. 2016",
    year := 2016,
    sections := instr_286_sections,
    defs := instr_286_defs,
    internalRefs := instr_286_internalRefs,
    externalRefs := instr_286_externalRefs,
    defRefs := instr_286_defRefs }
theorem instr_286_internal : internalFaults instr_286 = [] := by decide +kernel
theorem instr_286_omitted : omittedRefFaults instr_286 = [] := by decide +kernel
theorem instr_286_external : externalFaults statuteIndex instr_286 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_286_defrefs : defRefFaults instr_286 = [] := by decide +kernel

-- ACT-IV-2015: Gas Infrastructure Development Cess Act, 2015
def instr_287_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:cess", "def:company", "def:natural gas", "def:prescribed", "def:rules", "def:sale price", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] }]
def instr_287_defs : List String :=
  ["cess", "company", "natural gas", "prescribed", "rules", "sale price", "Schedule"]
def instr_287_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_287_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-2002", 569), ("body:3", "Gas Infrastructure Development Cess (Amendment) Act, 2018", 962), ("body:5", "ORD-XLIX-2001", 333), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess (Amendment) Act, 2018", 962), ("body:10", "Gas Infrastructure Development Cess Act, 2011", 962)]
def instr_287_defRefs : List (String × String × Nat) :=
  []
def instr_287 : Instr :=
  { code := "ACT-IV-2015",
    title := "Gas Infrastructure Development Cess Act, 2015",
    year := 2015,
    sections := instr_287_sections,
    defs := instr_287_defs,
    internalRefs := instr_287_internalRefs,
    externalRefs := instr_287_externalRefs,
    defRefs := instr_287_defRefs }
theorem instr_287_internal : internalFaults instr_287 = [] := by decide +kernel
theorem instr_287_omitted : omittedRefFaults instr_287 = [] := by decide +kernel
theorem instr_287_external : externalFaults statuteIndex instr_287 = [("body:3", "Gas Infrastructure Development Cess (Amendment) Act, 2018"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess (Amendment) Act, 2018"), ("body:10", "Gas Infrastructure Development Cess Act, 2011")] := by decide +kernel
theorem instr_287_defrefs : defRefFaults instr_287 = [] := by decide +kernel

-- ACT-X-1897: General Clauses Act, 1897
def instr_288_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(3c)", "ss:(4)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "ss:(9)", "ss:(9a)", "ss:(10)", "ss:(12)", "ss:(13a)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(31)", "ss:(32)", "ss:(33)", "ss:(34)", "ss:(34a)", "ss:(36)", "ss:(37)", "ss:(37a)", "ss:(37b)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(43a)", "cl:(aa)", "cl:(aaa)", "cl:(aaaa)", "ss:(44)", "ss:(45)", "ss:(46)", "ss:(47)", "ss:(48)", "ss:(49)", "ss:(50)", "ss:(51)", "ss:(52)", "ss:(53)", "ss:(54)", "ss:(55)", "ss:(55a)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(56)", "ss:(57)", "ss:(58)", "ss:(59)", "def:affidavit", "def:Baluchistan", "def:barrister", "def:British India", "def:British possession", "def:Central Act", "def:Central Legislature", "def:Chapter", "def:Chief Revenue Authority", "def:Constitution", "def:Consular officer", "def:District Judge", "def:document", "def:enactment", "def:financial year", "def:the Government", "def:immoveable property", "def:imprisonment", "def:India", "def:local authority", "def:Magistrate", "def:month", "def:moveable property", "def:North-West Frontier", "def:North-West Frontier Province Act", "def:oath", "def:offence", "def:Gazette", "def:Pakistan law", "def:Part", "def:person", "def:Provincial Act", "def:public nuisance", "def:Regulation", "def:rule", "def:schedule", "def:Scheduled District", "def:section", "def:ship", "def:sub-section", "def:vessel", "def:will", "def:year"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13A", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "24A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(50)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_288_defs : List String :=
  ["affidavit", "Baluchistan", "barrister", "British India", "British possession", "Central Act", "Central Legislature", "Chapter", "Chief Revenue Authority", "Constitution", "Consular officer", "District Judge", "document", "enactment", "financial year", "the Government", "immoveable property", "imprisonment", "India", "local authority", "Magistrate", "month", "moveable property", "North-West Frontier", "North-West Frontier Province Act", "oath", "offence", "Gazette", "Pakistan law", "Part", "person", "Provincial Act", "public nuisance", "Regulation", "rule", "schedule", "Scheduled District", "section", "ship", "sub-section", "vessel", "will", "year"]
def instr_288_internalRefs : List (String × String × Nat) :=
  [("body:3", "5", 5), ("body:30", "5", 5), ("body:30", "3", 2), ("body:30", "25", 30)]
def instr_288_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Government of India Act, 1833", 962), ("body:3", "Government of India Act, 1853", 962), ("body:3", "Indian Councils Act, 1861", 962), ("body:3", "Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-V-1898", 109), ("body:3", "Province of West-Pakistan (Dissolution) Order, 1970", 962), ("body:3", "Indian Councils Acts or the Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "ACT-XLV-1860", 652), ("body:3", "Government of India Act, 1870", 962), ("body:3", "Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "Scheduled Districts Act, 1874", 962), ("body:3", "Establishment of West Pakistan Act, 1955", 962), ("body:10", "ACT-IX-1908", 431), ("body:25", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1898", 109), ("body:30", "Indian Councils Act, 1861", 962), ("body:30", "Government of India Act, 1915", 962), ("body:30", "Government of India Act, 1935", 962), ("body:31", "Amending Act, 1903", 962)]
def instr_288_defRefs : List (String × String × Nat) :=
  []
def instr_288 : Instr :=
  { code := "ACT-X-1897",
    title := "General Clauses Act, 1897",
    year := 1897,
    sections := instr_288_sections,
    defs := instr_288_defs,
    internalRefs := instr_288_internalRefs,
    externalRefs := instr_288_externalRefs,
    defRefs := instr_288_defRefs }
theorem instr_288_internal : internalFaults instr_288 = [] := by decide +kernel
theorem instr_288_omitted : omittedRefFaults instr_288 = [] := by decide +kernel
theorem instr_288_external : externalFaults statuteIndex instr_288 = [("body:3", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Government of India Act, 1833"), ("body:3", "Government of India Act, 1853"), ("body:3", "Indian Councils Act, 1861"), ("body:3", "Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "Province of West-Pakistan (Dissolution) Order, 1970"), ("body:3", "Indian Councils Acts or the Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Government of India Act, 1870"), ("body:3", "Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "Scheduled Districts Act, 1874"), ("body:3", "Establishment of West Pakistan Act, 1955"), ("body:30", "Indian Councils Act, 1861"), ("body:30", "Government of India Act, 1915"), ("body:30", "Government of India Act, 1935"), ("body:31", "Amending Act, 1903")] := by decide +kernel
theorem instr_288_defrefs : defRefFaults instr_288 = [] := by decide +kernel

-- ACT-XIV-2011: General Statistics (Recorganization) Act, 2011
def instr_289_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:appropriate Government", "def:Bureau", "def:census", "def:census officer", "def:Chairman", "def:Chief Statistician", "def:company", "def:competent authority", "def:functional member", "def:Governing Council", "def:house", "def:Institute", "def:local council", "def:member", "def:prescribed", "def:Provincial Census Commissioner", "def:regulations", "def:rules", "def:statistical agent", "def:Statistical Authority", "def:Statistics Fund", "def:Users Council"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] }]
def instr_289_defs : List String :=
  ["appropriate Government", "Bureau", "census", "census officer", "Chairman", "Chief Statistician", "company", "competent authority", "functional member", "Governing Council", "house", "Institute", "local council", "member", "prescribed", "Provincial Census Commissioner", "regulations", "rules", "statistical agent", "Statistical Authority", "Statistics Fund", "Users Council"]
def instr_289_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "31", 30), ("body:2", "37", 36), ("body:2", "39", 38), ("body:2", "32", 31), ("body:2", "6", 5), ("body:2", "14", 13), ("body:2", "21", 20), ("body:2", "18", 17), ("body:2", "6", 5), ("body:2", "22", 21), ("body:2", "19", 18), ("body:2", "40", 39), ("body:2", "12", 11), ("body:8", "5", 4), ("body:8", "4", 3), ("body:8", "62", 61), ("body:8", "11", 10), ("body:17", "56", 55), ("body:18", "56", 55), ("body:25", "24", 23), ("body:26", "28", 27), ("body:30", "28", 27), ("body:34", "32", 31), ("body:34", "28", 27), ("body:38", "37", 36), ("body:40", "42", 41), ("body:46", "25", 24), ("body:47", "46", 45), ("body:49", "33", 32), ("body:50", "61", 60), ("body:55", "60", 59), ("body:55", "60", 59), ("body:60", "55", 54)]
def instr_289_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance 1984", 962), ("body:2", "ACT-II-1924", 65), ("body:49", "ACT-XLV-1860", 652), ("body:52", "ACT-V-1898", 109), ("body:52", "ACT-V-1898", 109), ("body:54", "ACT-XLV-1860", 652), ("body:55", "ACT-LXXI-1973", 102), ("body:55", "ACT-LXXI-1973", 102), ("body:60", "ACT-LXXI-1973", 102), ("body:63", "General Statistics Act, 1975", 962), ("body:63", "Agricultural Census Act, 1958", 962), ("body:63", "Census Ordinance, 1959", 962)]
def instr_289_defRefs : List (String × String × Nat) :=
  []
def instr_289 : Instr :=
  { code := "ACT-XIV-2011",
    title := "General Statistics (Recorganization) Act, 2011",
    year := 2011,
    sections := instr_289_sections,
    defs := instr_289_defs,
    internalRefs := instr_289_internalRefs,
    externalRefs := instr_289_externalRefs,
    defRefs := instr_289_defRefs }
theorem instr_289_internal : internalFaults instr_289 = [] := by decide +kernel
theorem instr_289_omitted : omittedRefFaults instr_289 = [] := by decide +kernel
theorem instr_289_external : externalFaults statuteIndex instr_289 = [("body:2", "Companies Ordinance 1984"), ("body:63", "General Statistics Act, 1975"), ("body:63", "Agricultural Census Act, 1958"), ("body:63", "Census Ordinance, 1959")] := by decide +kernel
theorem instr_289_defrefs : defRefFaults instr_289 = [] := by decide +kernel

-- ACT-XIV-1936: Geneva Convention Implementing Act, 1936
def instr_290_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov", "expl", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_290_defs : List String :=
  []
def instr_290_internalRefs : List (String × String × Nat) :=
  [("body:4", "2", 1), ("body:4", "3", 2)]
def instr_290_externalRefs : List (String × String × Nat) :=
  []
def instr_290_defRefs : List (String × String × Nat) :=
  []
def instr_290 : Instr :=
  { code := "ACT-XIV-1936",
    title := "Geneva Convention Implementing Act, 1936",
    year := 1936,
    sections := instr_290_sections,
    defs := instr_290_defs,
    internalRefs := instr_290_internalRefs,
    externalRefs := instr_290_externalRefs,
    defRefs := instr_290_defRefs }
theorem instr_290_internal : internalFaults instr_290 = [] := by decide +kernel
theorem instr_290_omitted : omittedRefFaults instr_290 = [] := by decide +kernel
theorem instr_290_external : externalFaults statuteIndex instr_290 = [] := by decide +kernel
theorem instr_290_defrefs : defRefFaults instr_290 = [] := by decide +kernel

-- ACT-XVIII-2020: Geographical Indications (Registration and Protection) Act, 2020
def instr_291_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(xxix)", "cl:(d)", "cl:(xxv)", "cl:(xxvi)", "scl:(xxx)", "cl:(xxxi)", "ss:(2)", "def:Applicant", "def:authorized user", "def:book of specifications", "def:certification body", "def:deceptively similar", "def:Director General", "def:geographical origin", "def:foreign geographical indication", "def:generic name or indication", "def:goods", "def:indication", "def:IPO-Pakistan", "def:name", "def:operator", "def:organization", "def:Pakistan geographical indication", "def:Paris Convention", "def:package", "def:Policy Board", "def:prescribed", "def:qualifying country", "def:register", "def:registered geographical indication", "def:registrant", "def:Registrar", "def:Registry", "def:IP Tribunal", "def:use of a geographical indication"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(l)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(l)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_291_defs : List String :=
  ["Applicant", "authorized user", "book of specifications", "certification body", "deceptively similar", "Director General", "geographical origin", "foreign geographical indication", "generic name or indication", "goods", "indication", "IPO-Pakistan", "name", "operator", "organization", "Pakistan geographical indication", "Paris Convention", "package", "Policy Board", "prescribed", "qualifying country", "register", "registered geographical indication", "registrant", "Registrar", "Registry", "IP Tribunal", "use of a geographical indication"]
def instr_291_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "4", 3), ("body:2", "3", 2), ("body:8", "2", 1), ("body:47", "5", 4), ("body:53", "8", 7)]
def instr_291_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXII-2012", 348), ("body:2", "ACT-XXII-2012", 348), ("body:2", "Property Organization Act, 2012", 962), ("body:2", "ACT-XXII-2012", 348), ("body:2", "ORD-XIX-2001", 866), ("body:3", "ORD-XIX-2001", 866), ("body:4", "ORD-XIX-2001", 866), ("body:50", "ACT-V-1908", 108), ("body:51", "ORD-XIX-2001", 866), ("body:51", "ORD-XIX-2001", 866), ("body:58", "ORD-XIX-2001", 866)]
def instr_291_defRefs : List (String × String × Nat) :=
  []
def instr_291 : Instr :=
  { code := "ACT-XVIII-2020",
    title := "Geographical Indications (Registration and Protection) Act, 2020",
    year := 2020,
    sections := instr_291_sections,
    defs := instr_291_defs,
    internalRefs := instr_291_internalRefs,
    externalRefs := instr_291_externalRefs,
    defRefs := instr_291_defRefs }
theorem instr_291_internal : internalFaults instr_291 = [] := by decide +kernel
theorem instr_291_omitted : omittedRefFaults instr_291 = [] := by decide +kernel
theorem instr_291_external : externalFaults statuteIndex instr_291 = [("body:2", "Property Organization Act, 2012")] := by decide +kernel
theorem instr_291_defrefs : defRefFaults instr_291 = [] := by decide +kernel

-- ACT-XVI-2026: Ghurki Institute of Science and Technology Act, 2026
def instr_292_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Institute Teacher", "def:Officer", "def:Patron", "def:prescribed", "def:Principal", "def:Pro-Rector", "def:Rector", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Rules", "def:teachers", "def:Trust"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "scl:(ii)", "scl:(iii)", "cl:(q)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] }]
def instr_292_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Commission", "constituent college", "Dean", "department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Institute Teacher", "Officer", "Patron", "prescribed", "Principal", "Pro-Rector", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Rules", "teachers", "Trust"]
def instr_292_internalRefs : List (String × String × Nat) :=
  [("body:2", "22", 21), ("body:2", "8", 7), ("body:2", "30", 28), ("body:3", "22", 21), ("body:23", "30", 28), ("body:24", "32", 31), ("body:24", "33", 32), ("body:26", "30", 28), ("body:29", "23", 22), ("body:29", "26", 25), ("body:29", "28", 27), ("body:33", "7", 6)]
def instr_292_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:2", "ACT-XXI-1860", 819), ("body:3", "Act and the Higher Education Commission Act, 2002", 962)]
def instr_292_defRefs : List (String × String × Nat) :=
  []
def instr_292 : Instr :=
  { code := "ACT-XVI-2026",
    title := "Ghurki Institute of Science and Technology Act, 2026",
    year := 2026,
    sections := instr_292_sections,
    defs := instr_292_defs,
    internalRefs := instr_292_internalRefs,
    externalRefs := instr_292_externalRefs,
    defRefs := instr_292_defRefs }
theorem instr_292_internal : internalFaults instr_292 = [] := by decide +kernel
theorem instr_292_omitted : omittedRefFaults instr_292 = [] := by decide +kernel
theorem instr_292_external : externalFaults statuteIndex instr_292 = [("body:2", "Higher Education Commission Act, 2002"), ("body:3", "Act and the Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_292_defrefs : defRefFaults instr_292 = [] := by decide +kernel

-- ACT-XIII-1899: Glanders and Farcy Act,1899
def instr_293_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "def:diseased"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] }]
def instr_293_defs : List String :=
  ["diseased"]
def instr_293_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3", "2", 1), ("body:13", "9", 8), ("body:13", "11", 10), ("body:13", "9", 8), ("body:13", "11", 10), ("body:14", "8", 7), ("body:14", "11", 10)]
def instr_293_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 652)]
def instr_293_defRefs : List (String × String × Nat) :=
  []
def instr_293 : Instr :=
  { code := "ACT-XIII-1899",
    title := "Glanders and Farcy Act,1899",
    year := 1899,
    sections := instr_293_sections,
    defs := instr_293_defs,
    internalRefs := instr_293_internalRefs,
    externalRefs := instr_293_externalRefs,
    defRefs := instr_293_defRefs }
theorem instr_293_internal : internalFaults instr_293 = [] := by decide +kernel
theorem instr_293_omitted : omittedRefFaults instr_293 = [] := by decide +kernel
theorem instr_293_external : externalFaults statuteIndex instr_293 = [] := by decide +kernel
theorem instr_293_defrefs : defRefFaults instr_293 = [] := by decide +kernel

-- ACT-XVII-2013: Global Climate-Change Impact Studies Centre Act, 2013
def instr_294_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Board", "def:Centre", "def:Chairman", "def:employees", "def:Executive Director", "def:Fund", "def:prescribed", "def:research studies"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "cl:(hb)", "cl:(hc)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_294_defs : List String :=
  ["Board", "Centre", "Chairman", "employees", "Executive Director", "Fund", "prescribed", "research studies"]
def instr_294_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "9", 8), ("body:2", "10", 9)]
def instr_294_externalRefs : List (String × String × Nat) :=
  []
def instr_294_defRefs : List (String × String × Nat) :=
  []
def instr_294 : Instr :=
  { code := "ACT-XVII-2013",
    title := "Global Climate-Change Impact Studies Centre Act, 2013",
    year := 2013,
    sections := instr_294_sections,
    defs := instr_294_defs,
    internalRefs := instr_294_internalRefs,
    externalRefs := instr_294_externalRefs,
    defRefs := instr_294_defRefs }
theorem instr_294_internal : internalFaults instr_294 = [] := by decide +kernel
theorem instr_294_omitted : omittedRefFaults instr_294 = [] := by decide +kernel
theorem instr_294_external : externalFaults statuteIndex instr_294 = [] := by decide +kernel
theorem instr_294_defrefs : defRefFaults instr_294 = [] := by decide +kernel

-- ACT-IV-1899: Government Buildings Act,1899
def instr_295_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] }]
def instr_295_defs : List String :=
  []
def instr_295_internalRefs : List (String × String × Nat) :=
  []
def instr_295_externalRefs : List (String × String × Nat) :=
  []
def instr_295_defRefs : List (String × String × Nat) :=
  []
def instr_295 : Instr :=
  { code := "ACT-IV-1899",
    title := "Government Buildings Act,1899",
    year := 1899,
    sections := instr_295_sections,
    defs := instr_295_defs,
    internalRefs := instr_295_internalRefs,
    externalRefs := instr_295_externalRefs,
    defRefs := instr_295_defRefs }
theorem instr_295_internal : internalFaults instr_295 = [] := by decide +kernel
theorem instr_295_omitted : omittedRefFaults instr_295 = [] := by decide +kernel
theorem instr_295_external : externalFaults statuteIndex instr_295 = [] := by decide +kernel
theorem instr_295_defrefs : defRefFaults instr_295 = [] := by decide +kernel

end PkLaw.Gen
