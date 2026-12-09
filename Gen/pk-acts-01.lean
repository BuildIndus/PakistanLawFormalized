-- shard-weight: 88826 heavy=false
-- Generated shard pk-acts-01 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XX-1975, ACT-XXI-2013, ACT-VII-1996, PO-12-1961, ACT-XL-2022, ORD-L-1980, ACT-III-1913, ORD-XLII-1980, ORD-CXIV-2002, ORD-LX-2002, ORD-II-1971, ACT-I-1937, ACT-XXVII-1940, ACT-XII-1884, ORD-CVII-2002, ORD-XII-1965, ACT-LXXVII-1975, ACT-XVII-2026, ACT-XLVIII-2021, ACT-XXXIX-1974, ACT-IX-2022, ORD-LXV-1962, ACT-XX-2017, ACT-VII-1909, ACT-III-1997, ACT-XXVII-1997, ACT-XIV-2015, ACT-VII-2010, ACT-XXX-2021, ACT-VII-1976, ACT-XXI-2024, ACT-I-2018, ACT-IX-2011, ACT-X-1940, ACT-XLVI-1975, ACT-XLV-1975, ACT-XV-1947, ORD-CXXII-2002, ACT-XI-1878, ACT-XIX-1937, ACT-XXXVIII-2025, ORD-IX-1971, ACT-V-2019, ACT-VII-1975, ORD-LXXX-2002, ORD-XXIII-2001, ORD-XXII-1979, ORD-V-2000, ACT-XVIII-1891, ORD-LVII-1962, ACT-V-1994, ACT-XIX-1974, ACT-XI-1974, ACT-V-2017, ACT-XVIII-2010, ACT-IX-1856, ACT-II-2026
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

-- ACT-XX-1975: Abandoned Properties (Management) Act, 1975
def instr_1_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:abandoned property", "def:Administrator", "def:Board", "def:prescribed", "def:rules", "def:specified person"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_1_defs : List String :=
  ["abandoned property", "Administrator", "Board", "prescribed", "rules", "specified person"]
def instr_1_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "4", 3), ("body:7", "13", 12), ("body:18", "14", 13), ("body:30", "16", 15), ("body:30", "13", 12), ("body:30", "14", 13), ("body:30", "13", 12)]
def instr_1_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies (Shifting of Registered Office) Ordinance, 1972", 962), ("body:20", "ACT-V-1908", 108), ("body:20", "ACT-XLV-1860", 652), ("body:20", "ACT-V-1898", 109)]
def instr_1_defRefs : List (String × String × Nat) :=
  []
def instr_1 : Instr :=
  { code := "ACT-XX-1975",
    title := "Abandoned Properties (Management) Act, 1975",
    year := 1975,
    sections := instr_1_sections,
    defs := instr_1_defs,
    internalRefs := instr_1_internalRefs,
    externalRefs := instr_1_externalRefs,
    defRefs := instr_1_defRefs }
theorem instr_1_internal : internalFaults instr_1 = [] := by decide +kernel
theorem instr_1_omitted : omittedRefFaults instr_1 = [] := by decide +kernel
theorem instr_1_external : externalFaults statuteIndex instr_1 = [("body:2", "Companies (Shifting of Registered Office) Ordinance, 1972")] := by decide +kernel
theorem instr_1_defrefs : defRefFaults instr_1 = [] := by decide +kernel

-- ACT-XXI-2013: Abolition of the Discretionary Quotas in Housing Schemes Act, 2013
def instr_2_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:discretionary quota in housing schemes", "def:housing scheme in the public sector", "def:person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_2_defs : List String :=
  ["discretionary quota in housing schemes", "housing scheme in the public sector", "person"]
def instr_2_internalRefs : List (String × String × Nat) :=
  []
def instr_2_externalRefs : List (String × String × Nat) :=
  []
def instr_2_defRefs : List (String × String × Nat) :=
  []
def instr_2 : Instr :=
  { code := "ACT-XXI-2013",
    title := "Abolition of the Discretionary Quotas in Housing Schemes Act, 2013",
    year := 2013,
    sections := instr_2_sections,
    defs := instr_2_defs,
    internalRefs := instr_2_internalRefs,
    externalRefs := instr_2_externalRefs,
    defRefs := instr_2_defRefs }
theorem instr_2_internal : internalFaults instr_2 = [] := by decide +kernel
theorem instr_2_omitted : omittedRefFaults instr_2 = [] := by decide +kernel
theorem instr_2_external : externalFaults statuteIndex instr_2 = [] := by decide +kernel
theorem instr_2_defrefs : defRefFaults instr_2 = [] := by decide +kernel

-- ACT-VII-1996: Abolition of the Punishment of Whipping Act, 1996
def instr_3_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:had"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_3_defs : List String :=
  ["had"]
def instr_3_internalRefs : List (String × String × Nat) :=
  []
def instr_3_externalRefs : List (String × String × Nat) :=
  [("body:4", "Whipping Act, 1909", 962)]
def instr_3_defRefs : List (String × String × Nat) :=
  []
def instr_3 : Instr :=
  { code := "ACT-VII-1996",
    title := "Abolition of the Punishment of Whipping Act, 1996",
    year := 1996,
    sections := instr_3_sections,
    defs := instr_3_defs,
    internalRefs := instr_3_internalRefs,
    externalRefs := instr_3_externalRefs,
    defRefs := instr_3_defRefs }
theorem instr_3_internal : internalFaults instr_3 = [] := by decide +kernel
theorem instr_3_omitted : omittedRefFaults instr_3 = [] := by decide +kernel
theorem instr_3_external : externalFaults statuteIndex instr_3 = [("body:4", "Whipping Act, 1909")] := by decide +kernel
theorem instr_3_defrefs : defRefFaults instr_3 = [] := by decide +kernel

-- PO-12-1961: Acceding State (Property) Order, 1961
def instr_4_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_4_defs : List String :=
  []
def instr_4_internalRefs : List (String × String × Nat) :=
  []
def instr_4_externalRefs : List (String × String × Nat) :=
  [("body:2", "Rulers (Recognition of Successors) Order, 1960", 962)]
def instr_4_defRefs : List (String × String × Nat) :=
  []
def instr_4 : Instr :=
  { code := "PO-12-1961",
    title := "Acceding State (Property) Order, 1961",
    year := 1961,
    sections := instr_4_sections,
    defs := instr_4_defs,
    internalRefs := instr_4_internalRefs,
    externalRefs := instr_4_externalRefs,
    defRefs := instr_4_defRefs }
theorem instr_4_internal : internalFaults instr_4 = [] := by decide +kernel
theorem instr_4_omitted : omittedRefFaults instr_4 = [] := by decide +kernel
theorem instr_4_external : externalFaults statuteIndex instr_4 = [("body:2", "Rulers (Recognition of Successors) Order, 1960")] := by decide +kernel
theorem instr_4_defrefs : defRefFaults instr_4 = [] := by decide +kernel

-- ACT-XL-2022: Access to the Media (Deaf) Persons Act, 2022
def instr_5_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "def:Authority", "def:Board", "def:broadcast media", "def:Cable TV", "def:channel", "def:Division concerned", "def:electronic media", "def:Government", "def:media", "def:member", "def:national broadcaster", "def:prescribed", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_5_defs : List String :=
  ["Authority", "Board", "broadcast media", "Cable TV", "channel", "Division concerned", "electronic media", "Government", "media", "member", "national broadcaster", "prescribed", "regulations", "rules"]
def instr_5_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4)]
def instr_5_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIII-2002", 605), ("body:2", "ORD-XIII-2002", 605)]
def instr_5_defRefs : List (String × String × Nat) :=
  []
def instr_5 : Instr :=
  { code := "ACT-XL-2022",
    title := "Access to the Media (Deaf) Persons Act, 2022",
    year := 2022,
    sections := instr_5_sections,
    defs := instr_5_defs,
    internalRefs := instr_5_internalRefs,
    externalRefs := instr_5_externalRefs,
    defRefs := instr_5_defRefs }
theorem instr_5_internal : internalFaults instr_5 = [] := by decide +kernel
theorem instr_5_omitted : omittedRefFaults instr_5 = [] := by decide +kernel
theorem instr_5_external : externalFaults statuteIndex instr_5 = [] := by decide +kernel
theorem instr_5_defrefs : defRefFaults instr_5 = [] := by decide +kernel

-- ORD-L-1980: Acting as Agents of Moallims (Prohibition) Ordinance, 1980
def instr_6_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:intending pilgrim", "def:Moallim"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_6_defs : List String :=
  ["intending pilgrim", "Moallim"]
def instr_6_internalRefs : List (String × String × Nat) :=
  []
def instr_6_externalRefs : List (String × String × Nat) :=
  []
def instr_6_defRefs : List (String × String × Nat) :=
  []
def instr_6 : Instr :=
  { code := "ORD-L-1980",
    title := "Acting as Agents of Moallims (Prohibition) Ordinance, 1980",
    year := 1980,
    sections := instr_6_sections,
    defs := instr_6_defs,
    internalRefs := instr_6_internalRefs,
    externalRefs := instr_6_externalRefs,
    defRefs := instr_6_defRefs }
theorem instr_6_internal : internalFaults instr_6 = [] := by decide +kernel
theorem instr_6_omitted : omittedRefFaults instr_6 = [] := by decide +kernel
theorem instr_6_external : externalFaults statuteIndex instr_6 = [] := by decide +kernel
theorem instr_6_defrefs : defRefFaults instr_6 = [] := by decide +kernel

-- ACT-III-1913: Administrator General's Act, 1913
def instr_7_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "def:assets", "def:exempted person", "def:the Government", "def:Pakistani Christian", "def:letters of administration", "def:next-of-kin", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(f)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := true, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "59A", omitted := true, subs := [] },
   { ctx := "body", label := "60", omitted := true, subs := [] }]
def instr_7_defs : List String :=
  ["assets", "exempted person", "the Government", "Pakistani Christian", "letters of administration", "next-of-kin", "prescribed"]
def instr_7_internalRefs : List (String × String × Nat) :=
  [("body:12", "9", 8), ("body:12", "10", 9), ("body:12", "11", 10), ("body:12", "9", 8), ("body:12", "10", 9), ("body:12", "11", 10), ("body:13", "9", 8), ("body:13", "10", 9), ("body:13", "11", 10), ("body:19", "11", 10), ("body:32", "31", 30), ("body:32", "31", 30), ("body:33", "31", 30), ("body:33", "32", 31), ("body:34", "31", 30), ("body:34", "32", 31), ("body:34", "32", 31), ("body:35", "31", 30), ("body:35", "32", 31), ("body:36", "35", 34), ("body:37", "31", 30), ("body:37", "32", 31), ("body:37", "35", 34), ("body:38", "31", 30), ("body:38", "32", 31), ("body:38", "31", 30), ("body:38", "32", 31), ("body:43", "42", 41), ("body:50", "46", 45)]
def instr_7_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1925", 838), ("body:27", "ACT-II-1913", 566), ("body:31", "ACT-XIX-1925", 734), ("body:31", "ACT-XIX-1925", 734), ("body:41", "ACT-V-1908", 108), ("body:42", "Administrator General's Act, 1874", 962), ("body:46", "ACT-V-1908", 108), ("body:46", "ACT-XLV-1860", 652), ("body:54", "ACT-XXXIX-1925", 838), ("body:54", "ACT-XXXIX-1925", 838), ("body:55", "ACT-XXXIX-1925", 838), ("body:55", "Companies Act, 1913", 962), ("body:59", "ACT-XVI-1908", 770), ("body:59", "ACT-XVI-1908", 770)]
def instr_7_defRefs : List (String × String × Nat) :=
  []
def instr_7 : Instr :=
  { code := "ACT-III-1913",
    title := "Administrator General's Act, 1913",
    year := 1913,
    sections := instr_7_sections,
    defs := instr_7_defs,
    internalRefs := instr_7_internalRefs,
    externalRefs := instr_7_externalRefs,
    defRefs := instr_7_defRefs }
theorem instr_7_internal : internalFaults instr_7 = [] := by decide +kernel
theorem instr_7_omitted : omittedRefFaults instr_7 = [] := by decide +kernel
theorem instr_7_external : externalFaults statuteIndex instr_7 = [("body:42", "Administrator General's Act, 1874"), ("body:55", "Companies Act, 1913")] := by decide +kernel
theorem instr_7_defrefs : defRefFaults instr_7 = [] := by decide +kernel

-- ORD-XLII-1980: Admiralty Jurisdiction of High Courts Ordinance, 1980
def instr_8_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:aircraft", "def:cause", "def:goods", "def:internal waters", "def:master", "def:Merchant Shipping Acts", "def:party", "def:port", "def:limits of a port", "def:proceedings", "def:ship", "def:territorial waters"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_8_defs : List String :=
  ["aircraft", "cause", "goods", "internal waters", "master", "Merchant Shipping Acts", "party", "port", "limits of a port", "proceedings", "ship", "territorial waters"]
def instr_8_internalRefs : List (String × String × Nat) :=
  [("body:4", "5", 4), ("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2)]
def instr_8_externalRefs : List (String × String × Nat) :=
  [("body:2", "Merchant Shipping Act, 1894", 962), ("body:3", "ORD-XXXII-1960", 98), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1973", 962), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1923", 962), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1923", 962), ("body:5", "Merchant Shipping Act, 1923", 962), ("body:9", "Courts of Admiralty (Pakistan) Act, 1891", 962), ("body:9", "Admiralty Court Act, 1840", 962), ("body:9", "Admiralty Court Act, 1861", 962)]
def instr_8_defRefs : List (String × String × Nat) :=
  []
def instr_8 : Instr :=
  { code := "ORD-XLII-1980",
    title := "Admiralty Jurisdiction of High Courts Ordinance, 1980",
    year := 1980,
    sections := instr_8_sections,
    defs := instr_8_defs,
    internalRefs := instr_8_internalRefs,
    externalRefs := instr_8_externalRefs,
    defRefs := instr_8_defRefs }
theorem instr_8_internal : internalFaults instr_8 = [] := by decide +kernel
theorem instr_8_omitted : omittedRefFaults instr_8 = [] := by decide +kernel
theorem instr_8_external : externalFaults statuteIndex instr_8 = [("body:2", "Merchant Shipping Act, 1894"), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1973"), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1923"), ("body:3", "Merchant Shipping Acts or the Merchant Shipping Act, 1923"), ("body:5", "Merchant Shipping Act, 1923"), ("body:9", "Courts of Admiralty (Pakistan) Act, 1891"), ("body:9", "Admiralty Court Act, 1840"), ("body:9", "Admiralty Court Act, 1861")] := by decide +kernel
theorem instr_8_defrefs : defRefFaults instr_8 = [] := by decide +kernel

-- ORD-CXIV-2002: Agha Khan University Examination Board Ordinance, 2002
def instr_9_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "def:Board of Trustees", "def:Certificate", "def:Certification", "def:Examinations", "def:Examination Board", "def:Prescribed", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_9_defs : List String :=
  ["Board of Trustees", "Certificate", "Certification", "Examinations", "Examination Board", "Prescribed", "University"]
def instr_9_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9)]
def instr_9_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agha Khan University Order, 1983", 962), ("body:2", "Agha Khan University Order, 1983", 962)]
def instr_9_defRefs : List (String × String × Nat) :=
  []
def instr_9 : Instr :=
  { code := "ORD-CXIV-2002",
    title := "Agha Khan University Examination Board Ordinance, 2002",
    year := 2002,
    sections := instr_9_sections,
    defs := instr_9_defs,
    internalRefs := instr_9_internalRefs,
    externalRefs := instr_9_externalRefs,
    defRefs := instr_9_defRefs }
theorem instr_9_internal : internalFaults instr_9 = [] := by decide +kernel
theorem instr_9_omitted : omittedRefFaults instr_9 = [] := by decide +kernel
theorem instr_9_external : externalFaults statuteIndex instr_9 = [("body:2", "Agha Khan University Order, 1983"), ("body:2", "Agha Khan University Order, 1983")] := by decide +kernel
theorem instr_9_defrefs : defRefFaults instr_9 = [] := by decide +kernel

-- ORD-LX-2002: Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002
def instr_10_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "def:ADBP", "def:assets", "def:Company", "def:contracts", "def:deposits", "def:effective date", "def:liabilities", "def:Order", "def:proceedings", "def:transfer", "def:undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_10_defs : List String :=
  ["ADBP", "assets", "Company", "contracts", "deposits", "effective date", "liabilities", "Order", "proceedings", "transfer", "undertaking"]
def instr_10_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "4", 3)]
def instr_10_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Development Bank Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:4", "ACT-II-1899", 829), ("body:4", "Companies Ordinance, 1984", 962), ("body:7", "Agricultural Development Bank Ordinance, 1961", 962), ("body:12", "Agricultural Development Bank Ordinance, 1961", 962)]
def instr_10_defRefs : List (String × String × Nat) :=
  []
def instr_10 : Instr :=
  { code := "ORD-LX-2002",
    title := "Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002",
    year := 2002,
    sections := instr_10_sections,
    defs := instr_10_defs,
    internalRefs := instr_10_internalRefs,
    externalRefs := instr_10_externalRefs,
    defRefs := instr_10_defRefs }
theorem instr_10_internal : internalFaults instr_10 = [] := by decide +kernel
theorem instr_10_omitted : omittedRefFaults instr_10 = [] := by decide +kernel
theorem instr_10_external : externalFaults statuteIndex instr_10 = [("body:2", "Agricultural Development Bank Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:7", "Agricultural Development Bank Ordinance, 1961"), ("body:12", "Agricultural Development Bank Ordinance, 1961")] := by decide +kernel
theorem instr_10_defrefs : defRefFaults instr_10 = [] := by decide +kernel

-- ORD-II-1971: Agricultural Pesticides Ordinance, 1971
def instr_11_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(rr)", "cl:(s)", "def:advertise", "def:Committee", "def:formulation", "def:fungi", "def:Government Analyst", "def:guarantee", "def:Inspector", "def:ingredient", "def:insect", "def:label", "def:package", "def:pesticide", "def:prescribed", "def:registered", "def:registration number", "def:rules", "def:weed"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26A", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_11_defs : List String :=
  ["advertise", "Committee", "formulation", "fungi", "Government Analyst", "guarantee", "Inspector", "ingredient", "insect", "label", "package", "pesticide", "prescribed", "registered", "registration number", "rules", "weed"]
def instr_11_internalRefs : List (String × String × Nat) :=
  [("body:17", "16", 15), ("body:18", "17", 16), ("body:19", "18", 17), ("body:21A", "2", 1), ("body:22", "21", 20)]
def instr_11_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pension Act, 1919", 962), ("body:3", "Drug Act, 1976", 962), ("body:26", "ACT-V-1898", 109), ("body:27", "ACT-V-1898", 109)]
def instr_11_defRefs : List (String × String × Nat) :=
  []
def instr_11 : Instr :=
  { code := "ORD-II-1971",
    title := "Agricultural Pesticides Ordinance, 1971",
    year := 1971,
    sections := instr_11_sections,
    defs := instr_11_defs,
    internalRefs := instr_11_internalRefs,
    externalRefs := instr_11_externalRefs,
    defRefs := instr_11_defRefs }
theorem instr_11_internal : internalFaults instr_11 = [] := by decide +kernel
theorem instr_11_omitted : omittedRefFaults instr_11 = [] := by decide +kernel
theorem instr_11_external : externalFaults statuteIndex instr_11 = [("body:2", "Pension Act, 1919"), ("body:3", "Drug Act, 1976")] := by decide +kernel
theorem instr_11_defrefs : defRefFaults instr_11 = [] := by decide +kernel

-- ACT-I-1937: Agricultural Produce (Grading and Marketing) Act, 1937
def instr_12_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "28", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] }]
def instr_12_defs : List String :=
  []
def instr_12_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_12_externalRefs : List (String × String × Nat) :=
  []
def instr_12_defRefs : List (String × String × Nat) :=
  []
def instr_12 : Instr :=
  { code := "ACT-I-1937",
    title := "Agricultural Produce (Grading and Marketing) Act, 1937",
    year := 1937,
    sections := instr_12_sections,
    defs := instr_12_defs,
    internalRefs := instr_12_internalRefs,
    externalRefs := instr_12_externalRefs,
    defRefs := instr_12_defRefs }
theorem instr_12_internal : internalFaults instr_12 = [] := by decide +kernel
theorem instr_12_omitted : omittedRefFaults instr_12 = [] := by decide +kernel
theorem instr_12_external : externalFaults statuteIndex instr_12 = [] := by decide +kernel
theorem instr_12_defrefs : defRefFaults instr_12 = [] := by decide +kernel

-- ACT-XXVII-1940: Agricultural Produce Cess Act, 1940
def instr_13_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5A", omitted := true, subs := [] },
   { ctx := "body", label := "5B", omitted := true, subs := [] },
   { ctx := "body", label := "5C", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "6A", omitted := true, subs := [] },
   { ctx := "body", label := "6B", omitted := true, subs := [] },
   { ctx := "body", label := "6C", omitted := true, subs := [] },
   { ctx := "body", label := "6D", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "21", omitted := false, subs := [] }]
def instr_13_defs : List String :=
  []
def instr_13_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:12", "10", 16)]
def instr_13_externalRefs : List (String × String × Nat) :=
  []
def instr_13_defRefs : List (String × String × Nat) :=
  []
def instr_13 : Instr :=
  { code := "ACT-XXVII-1940",
    title := "Agricultural Produce Cess Act, 1940",
    year := 1940,
    sections := instr_13_sections,
    defs := instr_13_defs,
    internalRefs := instr_13_internalRefs,
    externalRefs := instr_13_externalRefs,
    defRefs := instr_13_defRefs }
theorem instr_13_internal : internalFaults instr_13 = [] := by decide +kernel
theorem instr_13_omitted : omittedRefFaults instr_13 = [] := by decide +kernel
theorem instr_13_external : externalFaults statuteIndex instr_13 = [] := by decide +kernel
theorem instr_13_defrefs : defRefFaults instr_13 = [] := by decide +kernel

-- ACT-XII-1884: Agriculturists Loans Act, 1884
def instr_14_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_14_defs : List String :=
  []
def instr_14_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_14_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XIX-1883", 411)]
def instr_14_defRefs : List (String × String × Nat) :=
  []
def instr_14 : Instr :=
  { code := "ACT-XII-1884",
    title := "Agriculturists Loans Act, 1884",
    year := 1884,
    sections := instr_14_sections,
    defs := instr_14_defs,
    internalRefs := instr_14_internalRefs,
    externalRefs := instr_14_externalRefs,
    defRefs := instr_14_defRefs }
theorem instr_14_internal : internalFaults instr_14 = [] := by decide +kernel
theorem instr_14_omitted : omittedRefFaults instr_14 = [("body:2", "3")] := by decide +kernel
theorem instr_14_external : externalFaults statuteIndex instr_14 = [] := by decide +kernel
theorem instr_14_defrefs : defRefFaults instr_14 = [] := by decide +kernel

-- ORD-CVII-2002: Air University Ordinance, 2002
def instr_15_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(h)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Academic Council", "def:affiliated institutions", "def:Authority", "def:Board", "def:Chancellor", "def:Committee", "def:constituent units", "def:Director Academic Affairs", "def:Director Examinations", "def:Director Finance", "def:Director Research and Development", "def:Head", "def:Institute", "def:prescribed", "def:Pro-Chancellor", "def:Registrar", "def:University", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(m)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_15_defs : List String :=
  ["Academic Council", "affiliated institutions", "Authority", "Board", "Chancellor", "Committee", "constituent units", "Director Academic Affairs", "Director Examinations", "Director Finance", "Director Research and Development", "Head", "Institute", "prescribed", "Pro-Chancellor", "Registrar", "University", "Vice-Chancellor"]
def instr_15_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 23), ("body:2", "18", 17), ("body:2", "19", 18), ("body:2", "23", 22), ("body:2", "12", 11), ("body:2", "13", 12), ("body:2", "14", 13), ("body:2", "9", 8), ("body:2", "10", 9)]
def instr_15_externalRefs : List (String × String × Nat) :=
  [("body:39", "ACT-XIX-1925", 734)]
def instr_15_defRefs : List (String × String × Nat) :=
  []
def instr_15 : Instr :=
  { code := "ORD-CVII-2002",
    title := "Air University Ordinance, 2002",
    year := 2002,
    sections := instr_15_sections,
    defs := instr_15_defs,
    internalRefs := instr_15_internalRefs,
    externalRefs := instr_15_externalRefs,
    defRefs := instr_15_defRefs }
theorem instr_15_internal : internalFaults instr_15 = [] := by decide +kernel
theorem instr_15_omitted : omittedRefFaults instr_15 = [] := by decide +kernel
theorem instr_15_external : externalFaults statuteIndex instr_15 = [] := by decide +kernel
theorem instr_15_defrefs : defRefFaults instr_15 = [] := by decide +kernel

-- ORD-XII-1965: AirCraft (Removal of Danger to Safety) Ordinance, 1965
def instr_16_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:airfield", "def:specified area"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_16_defs : List String :=
  ["airfield", "specified area"]
def instr_16_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_16_externalRefs : List (String × String × Nat) :=
  []
def instr_16_defRefs : List (String × String × Nat) :=
  []
def instr_16 : Instr :=
  { code := "ORD-XII-1965",
    title := "AirCraft (Removal of Danger to Safety) Ordinance, 1965",
    year := 1965,
    sections := instr_16_sections,
    defs := instr_16_defs,
    internalRefs := instr_16_internalRefs,
    externalRefs := instr_16_externalRefs,
    defRefs := instr_16_defRefs }
theorem instr_16_internal : internalFaults instr_16 = [] := by decide +kernel
theorem instr_16_omitted : omittedRefFaults instr_16 = [] := by decide +kernel
theorem instr_16_external : externalFaults statuteIndex instr_16 = [] := by decide +kernel
theorem instr_16_defrefs : defRefFaults instr_16 = [] := by decide +kernel

-- ACT-LXXVII-1975: Airports Security Force Act, 1975
def instr_17_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(h)", "scl:(i)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:aerodrome", "def:aircraft", "def:airport", "def:air service", "def:air side", "def:competent authority", "def:Force", "def:member", "def:officer", "def:operator", "def:prescribed", "def:purposes of civil aviation", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7B", omitted := false, subs := [] },
   { ctx := "body", label := "7C", omitted := false, subs := [] },
   { ctx := "body", label := "7D", omitted := false, subs := [] },
   { ctx := "body", label := "7E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7F", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7G", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] }]
def instr_17_defs : List String :=
  ["aerodrome", "aircraft", "airport", "air service", "air side", "competent authority", "Force", "member", "officer", "operator", "prescribed", "purposes of civil aviation", "regulations", "rules"]
def instr_17_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:7A", "7F", 12), ("body:9", "11", 17)]
def instr_17_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-IV-1969", 150), ("body:6", "PO-22-2002", 691), ("body:6", "ACT-V-1898", 109), ("body:7A", "ACT-XXXIX-1952", 584), ("body:7A", "ACT-XXXIX-1952", 584), ("body:7A", "ACT-XXXIX-1952", 584)]
def instr_17_defRefs : List (String × String × Nat) :=
  []
def instr_17 : Instr :=
  { code := "ACT-LXXVII-1975",
    title := "Airports Security Force Act, 1975",
    year := 1975,
    sections := instr_17_sections,
    defs := instr_17_defs,
    internalRefs := instr_17_internalRefs,
    externalRefs := instr_17_externalRefs,
    defRefs := instr_17_defRefs }
theorem instr_17_internal : internalFaults instr_17 = [] := by decide +kernel
theorem instr_17_omitted : omittedRefFaults instr_17 = [] := by decide +kernel
theorem instr_17_external : externalFaults statuteIndex instr_17 = [] := by decide +kernel
theorem instr_17_defrefs : defRefFaults instr_17 = [] := by decide +kernel

-- ACT-XVII-2026: Akhuwat Institute Kasur Act, 2026
def instr_18_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "scl:(x)", "cl:(y)", "def:Academic Council", "def:Authority", "def:Board of Directors", "def:Board of Governors", "def:Chancellor", "def:Commission", "def:Constituent College", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:Institute", "def:Institute Teacher", "def:Patron", "def:Prescribed", "def:Rector", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Schedule", "def:Society", "def:Teachers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(4)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(2)", "prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_18_defs : List String :=
  ["Academic Council", "Authority", "Board of Directors", "Board of Governors", "Chancellor", "Commission", "Constituent College", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute Teacher", "Patron", "Prescribed", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Society", "Teachers"]
def instr_18_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 23), ("body:2", "32", 31), ("body:3", "7", 6), ("body:26", "31", 30), ("body:26", "32", 31), ("body:28", "32", 31), ("body:30", "28", 27), ("body:32", "25", 24), ("body:32", "25", 24), ("body:32", "28", 27), ("body:35", "6", 5), ("body:48", "34", 33), ("body:48", "35", 34)]
def instr_18_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:2", "ACT-XXI-1860", 819), ("body:3", "Act and the Higher Education Commission Act, 2002", 962), ("body:29", "ACT-II-1882", 882)]
def instr_18_defRefs : List (String × String × Nat) :=
  []
def instr_18 : Instr :=
  { code := "ACT-XVII-2026",
    title := "Akhuwat Institute Kasur Act, 2026",
    year := 2026,
    sections := instr_18_sections,
    defs := instr_18_defs,
    internalRefs := instr_18_internalRefs,
    externalRefs := instr_18_externalRefs,
    defRefs := instr_18_defRefs }
theorem instr_18_internal : internalFaults instr_18 = [] := by decide +kernel
theorem instr_18_omitted : omittedRefFaults instr_18 = [] := by decide +kernel
theorem instr_18_external : externalFaults statuteIndex instr_18 = [("body:3", "Act and the Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_18_defrefs : defRefFaults instr_18 = [] := by decide +kernel

-- ACT-XLVIII-2021: Al-Karam International Institute Act, 2021
def instr_19_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "def:Academic Council", "def:Anjuman", "def:Authority", "def:Chancellor", "def:college or school", "def:Commission", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:Principal", "def:Professor Emeritus", "def:Representation Committees", "def:Review Pannel", "def:Senate", "def:Schedule", "def:Search Committee", "def:Syndicate", "def:Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "cl:(p)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_19_defs : List String :=
  ["Academic Council", "Anjuman", "Authority", "Chancellor", "college or school", "Commission", "Dean", "department", "Director", "Faculty", "Government", "Institute", "prescribed", "Principal", "Professor Emeritus", "Representation Committees", "Review Pannel", "Senate", "Schedule", "Search Committee", "Syndicate", "Teacher", "Vice-Chancellor"]
def instr_19_internalRefs : List (String × String × Nat) :=
  [("body:10", "19", 18), ("body:41", "26", 25)]
def instr_19_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882)]
def instr_19_defRefs : List (String × String × Nat) :=
  []
def instr_19 : Instr :=
  { code := "ACT-XLVIII-2021",
    title := "Al-Karam International Institute Act, 2021",
    year := 2021,
    sections := instr_19_sections,
    defs := instr_19_defs,
    internalRefs := instr_19_internalRefs,
    externalRefs := instr_19_externalRefs,
    defRefs := instr_19_defRefs }
theorem instr_19_internal : internalFaults instr_19 = [] := by decide +kernel
theorem instr_19_omitted : omittedRefFaults instr_19 = [] := by decide +kernel
theorem instr_19_external : externalFaults statuteIndex instr_19 = [] := by decide +kernel
theorem instr_19_defrefs : defRefFaults instr_19 = [] := by decide +kernel

-- ACT-XXXIX-1974: Allama Iqbal Open University Act, 1974
def instr_20_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(jj)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Academic Council", "def:Audience level regional centre", "def:Authority", "def:Chancellor", "def:Committee of Courses", "def:Dean", "def:Department", "def:Executive Council", "def:Faculty", "def:Government", "def:Institute", "def:Prescribed", "def:Pro-Chancellor", "def:Registered Graduate", "def:Rules", "def:Teachers", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(va)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "prov", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(va)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "33A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] }]
def instr_20_defs : List String :=
  ["Academic Council", "Audience level regional centre", "Authority", "Chancellor", "Committee of Courses", "Dean", "Department", "Executive Council", "Faculty", "Government", "Institute", "Prescribed", "Pro-Chancellor", "Registered Graduate", "Rules", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_20_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:38", "24", 23)]
def instr_20_externalRefs : List (String × String × Nat) :=
  [("body:3", "People's Open University (Amendment) Ordinance, 1977", 962), ("body:19", "Trusts Act, 1882", 962), ("body:32", "ACT-XIX-1925", 734), ("body:38", "ACT-XXVIII-1973", 756)]
def instr_20_defRefs : List (String × String × Nat) :=
  []
def instr_20 : Instr :=
  { code := "ACT-XXXIX-1974",
    title := "Allama Iqbal Open University Act, 1974",
    year := 1974,
    sections := instr_20_sections,
    defs := instr_20_defs,
    internalRefs := instr_20_internalRefs,
    externalRefs := instr_20_externalRefs,
    defRefs := instr_20_defRefs }
theorem instr_20_internal : internalFaults instr_20 = [] := by decide +kernel
theorem instr_20_omitted : omittedRefFaults instr_20 = [] := by decide +kernel
theorem instr_20_external : externalFaults statuteIndex instr_20 = [("body:3", "People's Open University (Amendment) Ordinance, 1977"), ("body:19", "Trusts Act, 1882")] := by decide +kernel
theorem instr_20_defrefs : defRefFaults instr_20 = [] := by decide +kernel

-- ACT-IX-2022: Allied Health Professionals Council Act, 2022
def instr_21_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "scl:(iii)", "cl:(u)", "ss:(2)", "def:AHP", "def:bachelor degree", "def:basic qualification", "def:certificate", "def:continuous professional development", "def:continuous professional development opportunity provider", "def:diploma", "def:doctorate degree", "def:eligible", "def:Ex-officio member", "def:healthcare establishment", "def:Higher qualification", "def:institution", "def:masters degree", "def:Member", "def:M. Phil", "def:National Medical Authority", "def:Prescribed", "def:Recognized Qualification"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "25", omitted := false, subs := [] }]
def instr_21_defs : List String :=
  ["AHP", "bachelor degree", "basic qualification", "certificate", "continuous professional development", "continuous professional development opportunity provider", "diploma", "doctorate degree", "eligible", "Ex-officio member", "healthcare establishment", "Higher qualification", "institution", "masters degree", "Member", "M. Phil", "National Medical Authority", "Prescribed", "Recognized Qualification"]
def instr_21_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:13", "16", 15), ("body:39", "28", 27), ("body:39", "29", 28)]
def instr_21_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-2020", 636), ("body:11", "ACT-XLV-1860", 652), ("body:22", "ACT-V-1908", 108)]
def instr_21_defRefs : List (String × String × Nat) :=
  []
def instr_21 : Instr :=
  { code := "ACT-IX-2022",
    title := "Allied Health Professionals Council Act, 2022",
    year := 2022,
    sections := instr_21_sections,
    defs := instr_21_defs,
    internalRefs := instr_21_internalRefs,
    externalRefs := instr_21_externalRefs,
    defRefs := instr_21_defRefs }
theorem instr_21_internal : internalFaults instr_21 = [] := by decide +kernel
theorem instr_21_omitted : omittedRefFaults instr_21 = [] := by decide +kernel
theorem instr_21_external : externalFaults statuteIndex instr_21 = [] := by decide +kernel
theorem instr_21_defrefs : defRefFaults instr_21 = [] := by decide +kernel

-- ORD-LXV-1962: Allopathic System (Prevention of Misuse) Ordinance, 1962
def instr_22_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:registered medical practitioner"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_22_defs : List String :=
  ["registered medical practitioner"]
def instr_22_internalRefs : List (String × String × Nat) :=
  [("body:9", "3", 2), ("body:9", "4", 3), ("body:9", "5", 4), ("body:9", "6", 5), ("body:9", "7", 6), ("body:11", "10", 9)]
def instr_22_externalRefs : List (String × String × Nat) :=
  [("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:4", "Medical and Dental Council Ordinance, 1962", 962), ("body:10", "ACT-XXXI-1976", 191), ("body:10", "ACT-V-1898", 109)]
def instr_22_defRefs : List (String × String × Nat) :=
  []
def instr_22 : Instr :=
  { code := "ORD-LXV-1962",
    title := "Allopathic System (Prevention of Misuse) Ordinance, 1962",
    year := 1962,
    sections := instr_22_sections,
    defs := instr_22_defs,
    internalRefs := instr_22_internalRefs,
    externalRefs := instr_22_externalRefs,
    defRefs := instr_22_defRefs }
theorem instr_22_internal : internalFaults instr_22 = [] := by decide +kernel
theorem instr_22_omitted : omittedRefFaults instr_22 = [] := by decide +kernel
theorem instr_22_external : externalFaults statuteIndex instr_22 = [("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:4", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_22_defrefs : defRefFaults instr_22 = [] := by decide +kernel

-- ACT-XX-2017: Alternative Dispute Resolution Act, 2017
def instr_23_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:ADR Centre", "def:arbitration", "def:award", "def:conciliation", "def:Court", "def:Government", "def:High Court", "def:mediation", "def:Neutral", "def:panel", "def:prescribed", "def:rules", "def:Schedule", "def:settlement"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "21", omitted := false, subs := [] }]
def instr_23_defs : List String :=
  ["ADR Centre", "arbitration", "award", "conciliation", "Court", "Government", "High Court", "mediation", "Neutral", "panel", "prescribed", "rules", "Schedule", "settlement"]
def instr_23_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:21", "20", 19)]
def instr_23_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:20", "ACT-X-1873", 558), ("body:20", "ACT-IX-1908", 431), ("body:20", "ACT-X-1940", 33), ("body:20", "ACT-X-1940", 33), ("body:20", "ACT-V-1898", 109), ("body:20", "ACT-V-1908", 108), ("body:20", "PO-X-1984", 755), ("body:27", "ACT-V-1908", 108), ("sch1:4", "ORD-XXVI-2002", 817)]
def instr_23_defRefs : List (String × String × Nat) :=
  []
def instr_23 : Instr :=
  { code := "ACT-XX-2017",
    title := "Alternative Dispute Resolution Act, 2017",
    year := 2017,
    sections := instr_23_sections,
    defs := instr_23_defs,
    internalRefs := instr_23_internalRefs,
    externalRefs := instr_23_externalRefs,
    defRefs := instr_23_defRefs }
theorem instr_23_internal : internalFaults instr_23 = [] := by decide +kernel
theorem instr_23_omitted : omittedRefFaults instr_23 = [] := by decide +kernel
theorem instr_23_external : externalFaults statuteIndex instr_23 = [] := by decide +kernel
theorem instr_23_defrefs : defRefFaults instr_23 = [] := by decide +kernel

-- ACT-VII-1909: Anand Marriage Act, 1909
def instr_24_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_24_defs : List String :=
  []
def instr_24_internalRefs : List (String × String × Nat) :=
  []
def instr_24_externalRefs : List (String × String × Nat) :=
  []
def instr_24_defRefs : List (String × String × Nat) :=
  []
def instr_24 : Instr :=
  { code := "ACT-VII-1909",
    title := "Anand Marriage Act, 1909",
    year := 1909,
    sections := instr_24_sections,
    defs := instr_24_defs,
    internalRefs := instr_24_internalRefs,
    externalRefs := instr_24_externalRefs,
    defRefs := instr_24_defRefs }
theorem instr_24_internal : internalFaults instr_24 = [] := by decide +kernel
theorem instr_24_omitted : omittedRefFaults instr_24 = [] := by decide +kernel
theorem instr_24_external : externalFaults statuteIndex instr_24 = [] := by decide +kernel
theorem instr_24_defrefs : defRefFaults instr_24 = [] := by decide +kernel

-- ACT-III-1997: Anti Narcotics Force Act (ANF 1997)
def instr_25_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "def:Code", "def:Director-General", "def:Force", "def:narcotics", "def:police", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] }]
def instr_25_defs : List String :=
  ["Code", "Director-General", "Force", "narcotics", "police", "prescribed", "rules"]
def instr_25_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:6", "5", 4), ("body:6", "5", 4), ("body:9", "8", 7), ("body:10", "8", 7)]
def instr_25_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:2", "ACT-V-1861", 689), ("body:2", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994", 962), ("body:3", "ACT-X-1897", 287), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994", 962), ("body:4", "ACT-V-1861", 689), ("body:4", "ACT-XXXIX-1952", 584), ("body:4", "ACT-VI-1953", 578), ("body:4", "ORD-XXXV-1961", 646), ("body:5", "Control of Narcotics Substances Ordinance, 1996", 962), ("body:5", "PO-4-1979", 726), ("body:12", "ACT-LXXI-1973", 102)]
def instr_25_defRefs : List (String × String × Nat) :=
  []
def instr_25 : Instr :=
  { code := "ACT-III-1997",
    title := "Anti Narcotics Force Act (ANF 1997)",
    year := 1997,
    sections := instr_25_sections,
    defs := instr_25_defs,
    internalRefs := instr_25_internalRefs,
    externalRefs := instr_25_externalRefs,
    defRefs := instr_25_defRefs }
theorem instr_25_internal : internalFaults instr_25 = [] := by decide +kernel
theorem instr_25_omitted : omittedRefFaults instr_25 = [] := by decide +kernel
theorem instr_25_external : externalFaults statuteIndex instr_25 = [("body:2", "Control of Narcotic Substances Ordinance, 1996"), ("body:2", "Control of Narcotic Substances Ordinance, 1996"), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994"), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994"), ("body:5", "Control of Narcotics Substances Ordinance, 1996")] := by decide +kernel
theorem instr_25_defrefs : defRefFaults instr_25 = [] := by decide +kernel

-- ACT-XXVII-1997: Anti Terrorism Act (ATA),1997
def instr_26_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(oa)", "cl:(p)", "cl:(pa)", "cl:(paa)", "cl:(q)", "cl:(qa)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(va)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "scl:(ii)", "cl:(bb)", "cl:(cc)", "def:armed forces", "def:civil armed forces", "def:Code", "def:child", "def:court", "def:explosives", "def:firearms", "def:fine", "def:freeze", "def:Government", "def:High Court", "def:hijacking", "def:hostage taking", "def:kidnapping for ransom", "def:meeting", "def:money", "def:organization", "def:person", "def:property", "def:proscribed organization", "def:proscribed person", "def:Schedule", "def:Scheduled offence", "def:sectarian", "def:sectarian hatred", "def:seize", "def:serious", "def:terrorist investigation", "def:terrorist property", "def:weapons"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(2)"] },
   { ctx := "body", label := "11C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11CC", omitted := false, subs := [] },
   { ctx := "body", label := "11D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "11EE", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(1A)", "ss:(2)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(d)", "scl:(v)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "11EEE", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11EEEE", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11EEEEE", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11F", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11G", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11H", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11I", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11J", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11K", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "11L", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11M", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11N", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "11O", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11OO", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11OOO", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11P", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "11Q", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(6A)", "ss:(7)"] },
   { ctx := "body", label := "11R", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11S", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11T", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11U", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "11V", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11W", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11WW", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11X", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "ss:(1B)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(8a)", "ss:(8b)", "ss:(9)", "ss:(10)", "expl", "ss:(11)", "ss:(11A)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "19B", omitted := false, subs := [] },
   { ctx := "body", label := "19C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "21AA", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "21B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)"] },
   { ctx := "body", label := "21C", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(8)"] },
   { ctx := "body", label := "21D", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "21E", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21EE", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21F", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21G", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21H", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21I", omitted := false, subs := [] },
   { ctx := "body", label := "21J", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21K", omitted := false, subs := [] },
   { ctx := "body", label := "21L", omitted := false, subs := [] },
   { ctx := "body", label := "21M", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(4B)", "ss:(5)", "ss:(6)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27A", omitted := false, subs := [] },
   { ctx := "body", label := "27AA", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28A", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "39A", omitted := false, subs := [] },
   { ctx := "body", label := "39B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] }]
def instr_26_defs : List String :=
  ["armed forces", "civil armed forces", "Code", "child", "court", "explosives", "firearms", "fine", "freeze", "Government", "High Court", "hijacking", "hostage taking", "kidnapping for ransom", "meeting", "money", "organization", "person", "property", "proscribed organization", "proscribed person", "Schedule", "Scheduled offence", "sectarian", "sectarian hatred", "seize", "serious", "terrorist investigation", "terrorist property", "weapons"]
def instr_26_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 44), ("body:2", "11B", 12), ("body:2", "11EE", 17), ("body:2", "6", 5), ("body:7", "6", 5), ("body:7", "6", 5), ("body:7", "6", 5), ("body:7", "6", 5), ("body:9", "8", 7), ("body:9", "8", 7), ("body:10", "8", 7), ("body:11", "9", 8), ("body:11C", "11B", 12), ("body:11CC", "11C", 13), ("body:11CC", "11EE", 17), ("body:11EE", "11D", 15), ("body:11EE", "11B", 12), ("body:11EEE", "11EE", 17), ("body:11EEEE", "4", 3), ("body:11M", "11H", 23), ("body:11M", "11K", 26), ("body:11M", "11H", 23), ("body:11M", "11K", 26), ("body:11M", "11H", 23), ("body:11M", "11J", 25), ("body:11N", "11H", 23), ("body:11N", "11K", 26), ("body:11N", "11H", 23), ("body:11N", "11K", 26), ("body:11N", "11H", 23), ("body:11N", "11K", 26), ("body:11O", "11B", 12), ("body:11O", "11EE", 17), ("body:11OOO", "11OOO", 32), ("body:11Q", "11H", 23), ("body:11Q", "11", 10), ("body:11Q", "11H", 23), ("body:11Q", "11I", 24), ("body:11Q", "11H", 23), ("body:11Q", "11J", 25), ("body:11Q", "11K", 26), ("body:11Q", "11H", 23), ("body:11Q", "11K", 26), ("body:11R", "11Q", 34), ("body:11R", "11Q", 34), ("body:11S", "11Q", 34), ("body:11T", "11R", 35), ("body:11T", "11S", 36), ("body:11T", "11S", 36), ("body:11T", "11S", 36), ("body:13", "28", 80), ("body:19", "4", 3), ("body:19", "5", 4), ("body:19", "5", 4), ("body:19", "12", 43), ("body:21EE", "4", 3), ("body:21EE", "5", 4), ("sch3:1", "34", 87)]
def instr_26_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-IV-1884", 233), ("body:2", "Arms Ordinance, 1965", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XXI-1991", 849), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:11E", "ORD-XX-1965", 583), ("body:11EE", "ORD-XX-1965", 583), ("body:11EEE", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:11EEEE", "the Constitution", 962), ("body:11EEEE", "ACT-VIII-1975", 251), ("body:11EEEE", "Anti-Terrorism (Amendment) Act, 2025", 962), ("body:11EEEE", "Shariah Nizam-e- Adl Regulation, 2009", 962), ("body:11OOO", "ACT-XIV-1948", 886), ("body:14", "(Second Amendment) Ordinance, 2002", 962), ("body:16", "the Constitution", 962), ("body:19", "ACT-VI-1908", 232), ("body:21", "PO-X-1984", 755), ("body:21E", "Shariah Nizam-e-Adl Regulation, 2009", 962), ("body:21G", "Shariah Nizam-e- Adl Regulation, 2009", 962), ("body:21H", "PO-X-1984", 755), ("body:21J", "ACT-XLV-1860", 652), ("body:21M", "ACT-V-1898", 109), ("body:27B", "PO-X-1984", 755), ("body:27B", "PO-X-1984", 755), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "(Amendment) Ordinance, 2001", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act 1975", 962), ("body:39B", "Act or the Suppression of Terrorists Activities (Special Courts) Act, 1975", 962), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001", 962), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001", 962), ("body:39B", "ACT-V-1898", 109)]
def instr_26_defRefs : List (String × String × Nat) :=
  []
def instr_26 : Instr :=
  { code := "ACT-XXVII-1997",
    title := "Anti Terrorism Act (ATA),1997",
    year := 1997,
    sections := instr_26_sections,
    defs := instr_26_defs,
    internalRefs := instr_26_internalRefs,
    externalRefs := instr_26_externalRefs,
    defRefs := instr_26_defRefs }
theorem instr_26_internal : internalFaults instr_26 = [] := by decide +kernel
theorem instr_26_omitted : omittedRefFaults instr_26 = [] := by decide +kernel
theorem instr_26_external : externalFaults statuteIndex instr_26 = [("body:2", "Arms Ordinance, 1965"), ("body:11EEE", "the Constitution of the Islamic Republic of Pakistan"), ("body:11EEEE", "the Constitution"), ("body:11EEEE", "Anti-Terrorism (Amendment) Act, 2025"), ("body:11EEEE", "Shariah Nizam-e- Adl Regulation, 2009"), ("body:14", "(Second Amendment) Ordinance, 2002"), ("body:16", "the Constitution"), ("body:21E", "Shariah Nizam-e-Adl Regulation, 2009"), ("body:21G", "Shariah Nizam-e- Adl Regulation, 2009"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "(Amendment) Ordinance, 2001"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act 1975"), ("body:39B", "Act or the Suppression of Terrorists Activities (Special Courts) Act, 1975"), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001"), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001")] := by decide +kernel
theorem instr_26_defrefs : defRefFaults instr_26 = [] := by decide +kernel

-- ACT-XIV-2015: Anti-Dumping Duties Act, 2015
def instr_27_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "cl:(j)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Appellate Tribunal", "def:Commission", "def:Country", "def:Domestic industry", "def:Domestic like product", "def:Export price", "def:Exporting country", "def:foreign grant-in-aid projects", "def:Injury", "def:interested party", "def:investigated product", "def:investigation", "def:like product", "def:Normal value", "def:prescribed", "def:WTO"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(2)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "78", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] }]
def instr_27_defs : List String :=
  ["Appellate Tribunal", "Commission", "Country", "Domestic industry", "Domestic like product", "Export price", "Exporting country", "foreign grant-in-aid projects", "Injury", "interested party", "investigated product", "investigation", "like product", "Normal value", "prescribed", "WTO"]
def instr_27_internalRefs : List (String × String × Nat) :=
  [("body:2", "64", 63), ("body:2", "5", 4), ("body:5", "6", 5), ("body:8", "6", 5), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "7", 6), ("body:10", "5", 4), ("body:11", "10", 9), ("body:12", "11", 10), ("body:13", "11", 10), ("body:13", "12", 11), ("body:15", "2", 1), ("body:16", "41", 40), ("body:16", "41", 40), ("body:18", "15", 14), ("body:18", "17", 16), ("body:20", "24", 23), ("body:20", "25", 24), ("body:21", "20", 19), ("body:21", "24", 23), ("body:22", "20", 19), ("body:22", "20", 19), ("body:23", "24", 23), ("body:23", "20", 19), ("body:23", "20", 19), ("body:23", "20", 19), ("body:24", "20", 19), ("body:24", "23", 22), ("body:24", "20", 19), ("body:28", "31", 30), ("body:28", "20", 19), ("body:28", "20", 19), ("body:31", "72", 71), ("body:34", "27", 26), ("body:37", "31", 30), ("body:39", "37", 36), ("body:39", "31", 30), ("body:40", "20", 19), ("body:42", "31", 30), ("body:42", "40", 39), ("body:42", "41", 40), ("body:43", "51", 50), ("body:43", "52", 51), ("body:44", "37", 36), ("body:46", "37", 36), ("body:47", "34", 33), ("body:47", "31", 30), ("body:47", "48", 47), ("body:47", "34", 33), ("body:51", "14", 13), ("body:51", "41", 40), ("body:51", "32", 31), ("body:51", "14", 13), ("body:51", "32", 31), ("body:51", "32", 31), ("body:52", "10", 9), ("body:55", "37", 36), ("body:56", "49", 48), ("body:56", "54", 53), ("body:56", "55", 54), ("body:58", "59", 58), ("body:60", "51", 50), ("body:61", "57", 56), ("body:61", "58", 57), ("body:61", "59", 58), ("body:62", "27", 26), ("body:62", "31", 30), ("body:62", "32", 31), ("body:62", "33", 32), ("body:62", "35", 34), ("body:62", "39", 38), ("body:62", "46", 45), ("body:62", "58", 57), ("body:62", "59", 58), ("body:63", "39", 38), ("body:70", "23", 22), ("body:70", "37", 36), ("body:70", "39", 38), ("body:70", "41", 40), ("body:70", "52", 51), ("body:80", "79", 78)]
def instr_27_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-2019-2", 743), ("body:51", "ACT-IV-1969", 150), ("body:51", "ACT-IV-1969", 150), ("body:51", "Anti-Dumping Duties (Amendment) Act, 2022", 962), ("body:67", "Anti-Dumping Duties Ordinance, 2000", 962), ("body:72", "ACT-V-1908", 108)]
def instr_27_defRefs : List (String × String × Nat) :=
  []
def instr_27 : Instr :=
  { code := "ACT-XIV-2015",
    title := "Anti-Dumping Duties Act, 2015",
    year := 2015,
    sections := instr_27_sections,
    defs := instr_27_defs,
    internalRefs := instr_27_internalRefs,
    externalRefs := instr_27_externalRefs,
    defRefs := instr_27_defRefs }
theorem instr_27_internal : internalFaults instr_27 = [] := by decide +kernel
theorem instr_27_omitted : omittedRefFaults instr_27 = [] := by decide +kernel
theorem instr_27_external : externalFaults statuteIndex instr_27 = [("body:51", "Anti-Dumping Duties (Amendment) Act, 2022"), ("body:67", "Anti-Dumping Duties Ordinance, 2000")] := by decide +kernel
theorem instr_27_defrefs : defRefFaults instr_27 = [] := by decide +kernel

-- ACT-VII-2010: Anti-Money Laundering (AML) Act, 2010
def instr_28_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(xiii)", "cl:(xiv)", "cl:(f)", "cl:(g)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "def:AML/CFT", "def:AML/CFT regulatory authority", "def:attachment", "def:beneficial owner", "def:business relationship", "def:CDD", "def:company", "def:competent authorities", "def:corporate group", "def:Court", "def:CTR", "def:DNFBPs", "def:Director General", "def:financial institution", "def:FMU", "def:foreign serious offence", "def:investigating officer", "def:investigating or prosecuting agency", "def:legal arrangements", "def:legal person", "def:National Executive Committee", "def:occasional transactions", "def:oversight body for SRP", "def:person", "def:predicate offence", "def:prescribed", "def:proceeds of crime", "def:proliferation financing", "def:property", "def:property involved in money laundering", "def:record", "def:regulator", "def:reporting entity", "def:risk", "def:SBP", "def:Schedule", "def:SECP", "def:SRB", "def:Suspicious Transaction Report", "def:targeted financial sanctions", "def:transfer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "6B", omitted := false, subs := [] },
   { ctx := "body", label := "6C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "7B", omitted := false, subs := [] },
   { ctx := "body", label := "7C", omitted := false, subs := [] },
   { ctx := "body", label := "7D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7E", omitted := false, subs := [] },
   { ctx := "body", label := "7F", omitted := false, subs := [] },
   { ctx := "body", label := "7G", omitted := false, subs := [] },
   { ctx := "body", label := "7H", omitted := false, subs := [] },
   { ctx := "body", label := "7I", omitted := false, subs := [] },
   { ctx := "body", label := "7J", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "scl:(i)", "scl:(ii)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/109", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/111", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/112", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/113", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/115", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/116", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/117", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/118", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/119", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/120", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/120B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/121", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/121A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/122", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/161", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/162", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/163", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/164", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/165", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/165A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/302", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/316", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/327", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/336A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/f", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch1", label := "sectionI/337K", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/343", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/344", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/345", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/346", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/347", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/348", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/363", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/364", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/364A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/364A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/365A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/365B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/366", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/366A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/366B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/367", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/367A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/368", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/369", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/370", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/371", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/371A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/371B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/374", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/376", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/379", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/380", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/381", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/381A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/382", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/384", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/385", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/392", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/395", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/402", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/402B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/406", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/411", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/412", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/413", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/414", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/417", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/421", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/422", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/423", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/424", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/465", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/467", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/468", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/471", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/474", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/475", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/467", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/476", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/477", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/477A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/482", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/483", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/484", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/485", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/486", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/487", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/488", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489B", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489C", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489D", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/489E", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/493A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/496A", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionI/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV/66", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV/67", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV/68", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV/69", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionIV/70", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionV", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionV/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVII", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVII/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/41", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionVIII/42", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionX", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionX/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "sectionXI", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch4", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] }]
def instr_28_defs : List String :=
  ["AML/CFT", "AML/CFT regulatory authority", "attachment", "beneficial owner", "business relationship", "CDD", "company", "competent authorities", "corporate group", "Court", "CTR", "DNFBPs", "Director General", "financial institution", "FMU", "foreign serious offence", "investigating officer", "investigating or prosecuting agency", "legal arrangements", "legal person", "National Executive Committee", "occasional transactions", "oversight body for SRP", "person", "predicate offence", "prescribed", "proceeds of crime", "proliferation financing", "property", "property involved in money laundering", "record", "regulator", "reporting entity", "risk", "SBP", "Schedule", "SECP", "SRB", "Suspicious Transaction Report", "targeted financial sanctions", "transfer"]
def instr_28_internalRefs : List (String × String × Nat) :=
  [("body:2", "6A", 6), ("body:2", "8", 20), ("body:2", "7A", 10), ("body:2", "20", 33), ("body:2", "6", 5), ("body:2", "6", 5), ("body:2", "24", 37), ("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "7", 9), ("body:5", "6A", 6), ("body:5", "6C", 8), ("body:5", "6A", 6), ("body:5", "6C", 8), ("body:6A", "7A", 10), ("body:6A", "7H", 17), ("body:6A", "7A", 10), ("body:6A", "7H", 17), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7A", 10), ("body:6A", "7H", 17), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7A", 10), ("body:6A", "7H", 17), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7", 9), ("body:6A", "7A", 10), ("body:6A", "7H", 17), ("body:7", "12", 25), ("body:7I", "7", 9), ("body:7I", "7", 9), ("body:7I", "7", 9), ("body:7I", "7A", 10), ("body:7I", "7H", 17), ("body:7I", "6A", 6), ("body:8", "9", 21), ("body:9", "8", 20), ("body:9", "14", 27), ("body:9", "15", 28), ("body:9", "8", 20), ("body:9", "14", 27), ("body:9", "15", 28), ("body:9", "8", 20), ("body:9", "14", 27), ("body:9", "15", 28), ("body:9", "8", 20), ("body:9", "14", 27), ("body:9", "15", 28), ("body:9", "8", 20), ("body:10", "9", 21), ("body:10", "8", 20), ("body:11", "9", 21), ("body:11", "10", 23), ("body:12", "7", 9), ("body:14", "13", 26), ("body:17", "14", 27), ("body:17", "15", 28), ("body:17", "9", 21), ("body:17", "9", 21), ("body:18", "14", 27), ("body:18", "15", 28), ("body:18", "9", 21), ("body:21", "4", 3), ("body:21", "33", 46), ("body:26", "3", 2), ("body:29", "4", 3), ("body:29", "16", 29), ("body:29", "14", 27), ("body:29", "15", 28), ("body:30", "8", 20), ("body:30", "9", 21), ("body:30", "3", 2), ("body:30", "27", 40), ("body:30", "28", 41), ("body:33", "7", 9), ("body:38", "23", 36), ("body:38", "23", 36)]
def instr_28_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 833), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ACT-XIV-1948", 886), ("body:2", "ACT-XXVII-1997", 25), ("body:3", "PO-X-1984", 755), ("body:20", "ACT-V-1898", 109), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:27", "ACT-V-1898", 109), ("body:38", "Insolvency (Karachi Division) Act, 1909", 962), ("body:38", "ACT-V-1920", 737), ("body:39", "Anti- Narcotics Force Act, 1997", 962), ("body:39", "ACT-XXVII-1997", 25), ("body:39", "ORD-XVIII-1999", 484), ("body:40", "ACT-XLV-1860", 652), ("body:41", "ACT-VII-1990", 796), ("body:41", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:41", "ACT-VII-1990", 796), ("body:41", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch1:sectionI", "ACT-XLV-1860", 652), ("sch1:sectionI/496A", "ACT-XI-1878", 38), ("sch1:sectionIII", "ACT-XXXI-1946", 279), ("sch1:sectionIV", "ORD-XXXIV-1962", 128), ("sch1:sectionV", "ORD-XX-1965", 583), ("sch1:sectionVI", "Securities and Exchange Ordinance, 1969", 962), ("sch1:sectionVII", "ORD-XVIII-1979", 202), ("sch1:sectionVIII", "ACT-XXV-1997", 124), ("sch1:sectionVIII/42", "ACT-XXVII-1997", 25), ("sch1:sectionX", "ORD-XVIII-1999", 484), ("sch1:sectionXI", "ORD-XLV-2000", 768), ("sch4:2", "ORD-X-1961", 87), ("sch4:2", "ACT-XIV-1966", 133)]
def instr_28_defRefs : List (String × String × Nat) :=
  []
def instr_28 : Instr :=
  { code := "ACT-VII-2010",
    title := "Anti-Money Laundering (AML) Act, 2010",
    year := 2010,
    sections := instr_28_sections,
    defs := instr_28_defs,
    internalRefs := instr_28_internalRefs,
    externalRefs := instr_28_externalRefs,
    defRefs := instr_28_defRefs }
theorem instr_28_internal : internalFaults instr_28 = [] := by decide +kernel
theorem instr_28_omitted : omittedRefFaults instr_28 = [("body:29", "16")] := by decide +kernel
theorem instr_28_external : externalFaults statuteIndex instr_28 = [("body:38", "Insolvency (Karachi Division) Act, 1909"), ("body:39", "Anti- Narcotics Force Act, 1997"), ("sch1:sectionVI", "Securities and Exchange Ordinance, 1969")] := by decide +kernel
theorem instr_28_defrefs : defRefFaults instr_28 = [] := by decide +kernel

-- ACT-XXX-2021: Anti-Rape (Investigation and Trial) Act, 2021
def instr_29_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "expl", "ss:(2)", "def:child", "def:Code", "def:Government", "def:independent support adviser", "def:Schedule", "def:scheduled offences", "def:sex offender", "def:special committee", "def:Special Court", "def:victim"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["expl"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["expl"] }]
def instr_29_defs : List String :=
  ["child", "Code", "Government", "independent support adviser", "Schedule", "scheduled offences", "sex offender", "special committee", "Special Court", "victim"]
def instr_29_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "11", 10), ("body:2", "15", 14), ("body:2", "3", 2), ("body:10", "9", 8)]
def instr_29_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XL-2016", 708), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:2", "Qanoon-e-Shahadat Order, 1984", 962), ("body:6", "ACT-XVI-2020", 421), ("body:6", "ACT-XVI-2020", 421), ("body:16", "ACT-XXVII-1997", 25), ("body:26", "ACT-XLV-1860", 652), ("sch1:1", "ACT-XLV-1860", 652), ("sch1:2", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XL-2016", 708), ("sch1:4", "ACT-XXVII-1997", 25), ("sch1:4", "ACT-XLV-1860", 652), ("sch1:4", "ACT-XLV-1860", 652), ("sch2:1", "ACT-XLV-1860", 652), ("sch2:2", "ACT-XLV-1860", 652), ("sch2:3", "ACT-XXVII-1997", 25), ("sch2:3", "ACT-XLV-1860", 652), ("sch2:3", "ACT-XLV-1860", 652)]
def instr_29_defRefs : List (String × String × Nat) :=
  []
def instr_29 : Instr :=
  { code := "ACT-XXX-2021",
    title := "Anti-Rape (Investigation and Trial) Act, 2021",
    year := 2021,
    sections := instr_29_sections,
    defs := instr_29_defs,
    internalRefs := instr_29_internalRefs,
    externalRefs := instr_29_externalRefs,
    defRefs := instr_29_defRefs }
theorem instr_29_internal : internalFaults instr_29 = [] := by decide +kernel
theorem instr_29_omitted : omittedRefFaults instr_29 = [] := by decide +kernel
theorem instr_29_external : externalFaults statuteIndex instr_29 = [("body:2", "Qanoon-e-Shahadat Order, 1984")] := by decide +kernel
theorem instr_29_defrefs : defRefFaults instr_29 = [] := by decide +kernel

-- ACT-VII-1976: Antiquities Act, 1975.
def instr_30_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(h)", "cl:(j)", "cl:(k)", "def:Advisory Committee", "def:antiquity", "def:dealer", "def:deal in antiquities", "def:export", "def:immovable antiquity", "def:national monument", "def:owner", "def:protected antiquity", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(l)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "13A", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := true, subs := [] }]
def instr_30_defs : List String :=
  ["Advisory Committee", "antiquity", "dealer", "deal in antiquities", "export", "immovable antiquity", "national monument", "owner", "protected antiquity", "rules"]
def instr_30_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "10", 10), ("body:11", "10", 10), ("body:13", "12", 12), ("body:14", "12", 12), ("body:15", "12", 12), ("body:17", "12", 12), ("body:34", "5A", 5), ("body:34", "19", 20), ("body:34", "25", 26), ("body:34", "26", 27), ("body:34", "27", 28), ("body:34", "29", 30), ("body:37", "16", 17)]
def instr_30_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-I-1894", 409), ("body:10", "Antiquities Act, 1968", 962), ("body:15", "ACT-I-1894", 409), ("body:26", "ACT-IV-1969", 150)]
def instr_30_defRefs : List (String × String × Nat) :=
  []
def instr_30 : Instr :=
  { code := "ACT-VII-1976",
    title := "Antiquities Act, 1975.",
    year := 1975,
    sections := instr_30_sections,
    defs := instr_30_defs,
    internalRefs := instr_30_internalRefs,
    externalRefs := instr_30_externalRefs,
    defRefs := instr_30_defRefs }
theorem instr_30_internal : internalFaults instr_30 = [] := by decide +kernel
theorem instr_30_omitted : omittedRefFaults instr_30 = [] := by decide +kernel
theorem instr_30_external : externalFaults statuteIndex instr_30 = [("body:10", "Antiquities Act, 1968")] := by decide +kernel
theorem instr_30_defrefs : defRefFaults instr_30 = [] := by decide +kernel

-- ACT-XXI-2024: Apostille Act, 2024
def instr_31_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "def:certification", "def:competent authority", "def:Apostille Convention", "def:Convention State", "def:apostille certificate"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_31_defs : List String :=
  ["certification", "competent authority", "Apostille Convention", "Convention State", "apostille certificate"]
def instr_31_internalRefs : List (String × String × Nat) :=
  [("body:8", "2", 1), ("body:8", "3", 2)]
def instr_31_externalRefs : List (String × String × Nat) :=
  []
def instr_31_defRefs : List (String × String × Nat) :=
  []
def instr_31 : Instr :=
  { code := "ACT-XXI-2024",
    title := "Apostille Act, 2024",
    year := 2024,
    sections := instr_31_sections,
    defs := instr_31_defs,
    internalRefs := instr_31_internalRefs,
    externalRefs := instr_31_externalRefs,
    defRefs := instr_31_defRefs }
theorem instr_31_internal : internalFaults instr_31 = [] := by decide +kernel
theorem instr_31_omitted : omittedRefFaults instr_31 = [] := by decide +kernel
theorem instr_31_external : externalFaults statuteIndex instr_31 = [] := by decide +kernel
theorem instr_31_defrefs : defRefFaults instr_31 = [] := by decide +kernel

-- ACT-I-2018: Apprenticeship Act 2018
def instr_32_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "def:apprentice", "def:apprenticeship", "def:apprenticeship fund", "def:authority", "def:Board", "def:competent authority", "def:designated trade", "def:employer", "def:establishment", "def:informal apprenticeship", "def:NVQF", "def:prescribed", "def:rules", "def:stipend"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_32_defs : List String :=
  ["apprentice", "apprenticeship", "apprenticeship fund", "authority", "Board", "competent authority", "designated trade", "employer", "establishment", "informal apprenticeship", "NVQF", "prescribed", "rules", "stipend"]
def instr_32_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5)]
def instr_32_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-2011", 541), ("body:18", "Apprenticeship Ordinance, 1962", 962)]
def instr_32_defRefs : List (String × String × Nat) :=
  []
def instr_32 : Instr :=
  { code := "ACT-I-2018",
    title := "Apprenticeship Act 2018",
    year := 2018,
    sections := instr_32_sections,
    defs := instr_32_defs,
    internalRefs := instr_32_internalRefs,
    externalRefs := instr_32_externalRefs,
    defRefs := instr_32_defRefs }
theorem instr_32_internal : internalFaults instr_32 = [] := by decide +kernel
theorem instr_32_omitted : omittedRefFaults instr_32 = [] := by decide +kernel
theorem instr_32_external : externalFaults statuteIndex instr_32 = [("body:18", "Apprenticeship Ordinance, 1962")] := by decide +kernel
theorem instr_32_defrefs : defRefFaults instr_32 = [] := by decide +kernel

-- ACT-IX-2011: Arbitration (International Investment Disputes) Act, 2011
def instr_33_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:award", "def:Centre", "def:Convention", "def:Government", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "prov", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(6)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_33_defs : List String :=
  ["award", "Centre", "Convention", "Government", "Schedule"]
def instr_33_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3), ("body:5", "3", 2), ("body:5", "4", 3), ("sch1:36", "3", 2), ("sch1:36", "4", 3), ("sch1:36", "5", 4), ("sch1:36", "6", 5)]
def instr_33_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-X-1940", 33)]
def instr_33_defRefs : List (String × String × Nat) :=
  []
def instr_33 : Instr :=
  { code := "ACT-IX-2011",
    title := "Arbitration (International Investment Disputes) Act, 2011",
    year := 2011,
    sections := instr_33_sections,
    defs := instr_33_defs,
    internalRefs := instr_33_internalRefs,
    externalRefs := instr_33_externalRefs,
    defRefs := instr_33_defRefs }
theorem instr_33_internal : internalFaults instr_33 = [] := by decide +kernel
theorem instr_33_omitted : omittedRefFaults instr_33 = [] := by decide +kernel
theorem instr_33_external : externalFaults statuteIndex instr_33 = [] := by decide +kernel
theorem instr_33_defrefs : defRefFaults instr_33 = [] := by decide +kernel

-- ACT-X-1940: Arbitration Act, 1940
def instr_34_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:arbitration agreement", "def:award", "def:Court", "def:legal representative", "def:reference"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := true, subs := [] },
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
   { ctx := "sch2", label := "5", omitted := true, subs := [] }]
def instr_34_defs : List String :=
  ["arbitration agreement", "award", "Court", "legal representative", "reference"]
def instr_34_internalRefs : List (String × String × Nat) :=
  [("body:2", "21", 20), ("body:9", "8", 7), ("body:14", "13", 12), ("body:18", "17", 16), ("body:19", "16", 15), ("body:24", "21", 20), ("body:25", "8", 7), ("body:25", "10", 9), ("body:25", "11", 10), ("body:25", "12", 11), ("body:25", "19", 18), ("body:30", "35", 35), ("body:35", "34", 34), ("body:40", "21", 20), ("body:46", "6", 5), ("body:46", "7", 6), ("body:46", "12", 11), ("body:47", "46", 46)]
def instr_34_externalRefs : List (String × String × Nat) :=
  [("body:37", "ACT-IX-1908", 431), ("body:37", "ACT-IX-1908", 431), ("body:37", "ACT-IX-1908", 431), ("body:42", "Chapter VI of the Post Officer Act, 1898", 962)]
def instr_34_defRefs : List (String × String × Nat) :=
  []
def instr_34 : Instr :=
  { code := "ACT-X-1940",
    title := "Arbitration Act, 1940",
    year := 1940,
    sections := instr_34_sections,
    defs := instr_34_defs,
    internalRefs := instr_34_internalRefs,
    externalRefs := instr_34_externalRefs,
    defRefs := instr_34_defRefs }
theorem instr_34_internal : internalFaults instr_34 = [] := by decide +kernel
theorem instr_34_omitted : omittedRefFaults instr_34 = [] := by decide +kernel
theorem instr_34_external : externalFaults statuteIndex instr_34 = [("body:42", "Chapter VI of the Post Officer Act, 1898")] := by decide +kernel
theorem instr_34_defrefs : defRefFaults instr_34 = [] := by decide +kernel

-- ACT-XLVI-1975: Archival Material (Preservation and Export Control) Act, 1975
def instr_35_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "def:Advisory Committee", "def:archival material", "def:Director", "def:export"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_35_defs : List String :=
  ["Advisory Committee", "archival material", "Director", "export"]
def instr_35_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4)]
def instr_35_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-IV-1969", 150)]
def instr_35_defRefs : List (String × String × Nat) :=
  []
def instr_35 : Instr :=
  { code := "ACT-XLVI-1975",
    title := "Archival Material (Preservation and Export Control) Act, 1975",
    year := 1975,
    sections := instr_35_sections,
    defs := instr_35_defs,
    internalRefs := instr_35_internalRefs,
    externalRefs := instr_35_externalRefs,
    defRefs := instr_35_defRefs }
theorem instr_35_internal : internalFaults instr_35 = [] := by decide +kernel
theorem instr_35_omitted : omittedRefFaults instr_35 = [] := by decide +kernel
theorem instr_35_external : externalFaults statuteIndex instr_35 = [] := by decide +kernel
theorem instr_35_defrefs : defRefFaults instr_35 = [] := by decide +kernel

-- ACT-XLV-1975: Area Study centres Act, 1975
def instr_36_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Board", "def:Centre", "def:Commission", "def:Director", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_36_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "regulations", "rules"]
def instr_36_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "11", 10), ("body:2", "10", 9)]
def instr_36_externalRefs : List (String × String × Nat) :=
  []
def instr_36_defRefs : List (String × String × Nat) :=
  []
def instr_36 : Instr :=
  { code := "ACT-XLV-1975",
    title := "Area Study centres Act, 1975",
    year := 1975,
    sections := instr_36_sections,
    defs := instr_36_defs,
    internalRefs := instr_36_internalRefs,
    externalRefs := instr_36_externalRefs,
    defRefs := instr_36_defRefs }
theorem instr_36_internal : internalFaults instr_36 = [] := by decide +kernel
theorem instr_36_omitted : omittedRefFaults instr_36 = [] := by decide +kernel
theorem instr_36_external : externalFaults statuteIndex instr_36 = [] := by decide +kernel
theorem instr_36_defrefs : defRefFaults instr_36 = [] := by decide +kernel

-- ACT-XV-1947: Armed Forces (Emergency Duties) Act, 1947
def instr_37_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_37_defs : List String :=
  []
def instr_37_internalRefs : List (String × String × Nat) :=
  []
def instr_37_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "ORD-XXXV-1961", 646)]
def instr_37_defRefs : List (String × String × Nat) :=
  []
def instr_37 : Instr :=
  { code := "ACT-XV-1947",
    title := "Armed Forces (Emergency Duties) Act, 1947",
    year := 1947,
    sections := instr_37_sections,
    defs := instr_37_defs,
    internalRefs := instr_37_internalRefs,
    externalRefs := instr_37_externalRefs,
    defRefs := instr_37_defRefs }
theorem instr_37_internal : internalFaults instr_37 = [] := by decide +kernel
theorem instr_37_omitted : omittedRefFaults instr_37 = [] := by decide +kernel
theorem instr_37_external : externalFaults statuteIndex instr_37 = [] := by decide +kernel
theorem instr_37_defrefs : defRefFaults instr_37 = [] := by decide +kernel

-- ORD-CXXII-2002: Armed Forces Civil General Transport Companies and Requisition of Civil Transport Ordinance, 2002
def instr_38_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Armed Forces", "def:Civil transport", "def:Prescribed Authority"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_38_defs : List String :=
  ["Armed Forces", "Civil transport", "Prescribed Authority"]
def instr_38_internalRefs : List (String × String × Nat) :=
  []
def instr_38_externalRefs : List (String × String × Nat) :=
  []
def instr_38_defRefs : List (String × String × Nat) :=
  []
def instr_38 : Instr :=
  { code := "ORD-CXXII-2002",
    title := "Armed Forces Civil General Transport Companies and Requisition of Civil Transport Ordinance, 2002",
    year := 2002,
    sections := instr_38_sections,
    defs := instr_38_defs,
    internalRefs := instr_38_internalRefs,
    externalRefs := instr_38_externalRefs,
    defRefs := instr_38_defRefs }
theorem instr_38_internal : internalFaults instr_38 = [] := by decide +kernel
theorem instr_38_omitted : omittedRefFaults instr_38 = [] := by decide +kernel
theorem instr_38_external : externalFaults statuteIndex instr_38 = [] := by decide +kernel
theorem instr_38_defrefs : defRefFaults instr_38 = [] := by decide +kernel

-- ACT-XI-1878: Arms Act, 1878
def instr_39_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:cannon", "def:appropriate Government", "def:arms", "def:ammunition", "def:license"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := true, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] }]
def instr_39_defs : List String :=
  ["cannon", "appropriate Government", "arms", "ammunition", "license"]
def instr_39_internalRefs : List (String × String × Nat) :=
  [("body:17", "5", 4), ("body:17", "6", 5), ("body:19", "5", 4), ("body:19", "6", 5), ("body:19", "10", 9), ("body:19", "13", 12), ("body:19", "17", 16), ("body:19", "5", 4), ("body:19", "6", 5), ("body:19", "17", 16), ("body:19", "17", 16), ("body:20", "5", 4), ("body:20", "6", 5), ("body:20", "19", 18), ("body:21", "19", 18), ("body:21", "20", 19)]
def instr_39_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-L-1950", 666), ("body:7", "ACT-IV-1969", 150), ("body:20", "ACT-XLV-1860", 652)]
def instr_39_defRefs : List (String × String × Nat) :=
  []
def instr_39 : Instr :=
  { code := "ACT-XI-1878",
    title := "Arms Act, 1878",
    year := 1878,
    sections := instr_39_sections,
    defs := instr_39_defs,
    internalRefs := instr_39_internalRefs,
    externalRefs := instr_39_externalRefs,
    defRefs := instr_39_defRefs }
theorem instr_39_internal : internalFaults instr_39 = [] := by decide +kernel
theorem instr_39_omitted : omittedRefFaults instr_39 = [("body:19", "10"), ("body:19", "13")] := by decide +kernel
theorem instr_39_external : externalFaults statuteIndex instr_39 = [] := by decide +kernel
theorem instr_39_defrefs : defRefFaults instr_39 = [] := by decide +kernel

-- ACT-XIX-1937: Arya Marriage Validation Act, 1937
def instr_40_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_40_defs : List String :=
  []
def instr_40_internalRefs : List (String × String × Nat) :=
  []
def instr_40_externalRefs : List (String × String × Nat) :=
  []
def instr_40_defRefs : List (String × String × Nat) :=
  []
def instr_40 : Instr :=
  { code := "ACT-XIX-1937",
    title := "Arya Marriage Validation Act, 1937",
    year := 1937,
    sections := instr_40_sections,
    defs := instr_40_defs,
    internalRefs := instr_40_internalRefs,
    externalRefs := instr_40_externalRefs,
    defRefs := instr_40_defRefs }
theorem instr_40_internal : internalFaults instr_40 = [] := by decide +kernel
theorem instr_40_omitted : omittedRefFaults instr_40 = [] := by decide +kernel
theorem instr_40_external : externalFaults statuteIndex instr_40 = [] := by decide +kernel
theorem instr_40_defrefs : defRefFaults instr_40 = [] := by decide +kernel

-- ACT-XXXVIII-2025: Asaan Karobar Act, 2025
def instr_41_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(iii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:BOI", "def:burden", "def:business", "def:Cabinet Committee", "def:electronic document", "def:Government Agency", "def:Portal", "def:prescribed", "def:Registry", "def:RIA", "def:RMS", "def:RLCO", "def:Schedule", "def:Secretary", "def:System", "def:Unit"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_41_defs : List String :=
  ["BOI", "burden", "business", "Cabinet Committee", "electronic document", "Government Agency", "Portal", "prescribed", "Registry", "RIA", "RMS", "RLCO", "Schedule", "Secretary", "System", "Unit"]
def instr_41_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 12), ("body:2", "7", 6), ("body:2", "5", 4), ("body:6", "8", 7), ("body:6", "5", 4), ("body:11", "10", 9), ("body:11", "8", 7), ("body:12", "9", 8), ("body:12", "10", 9), ("body:12", "11", 10), ("body:14", "13", 12), ("body:14", "13", 12), ("body:15", "9", 8), ("body:15", "10", 9), ("body:15", "11", 10), ("body:15", "12", 11), ("body:15", "13", 12), ("body:15", "14", 13), ("body:15", "12", 11), ("body:15", "8", 7), ("body:21", "4", 3)]
def instr_41_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XV-2001", 58), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "the Constitution", 962), ("body:16", "ORD-LI-2002", 200), ("body:16", "ACT-XL-2016", 708), ("body:18", "ACT-V-2019-2", 743)]
def instr_41_defRefs : List (String × String × Nat) :=
  []
def instr_41 : Instr :=
  { code := "ACT-XXXVIII-2025",
    title := "Asaan Karobar Act, 2025",
    year := 2025,
    sections := instr_41_sections,
    defs := instr_41_defs,
    internalRefs := instr_41_internalRefs,
    externalRefs := instr_41_externalRefs,
    defRefs := instr_41_defRefs }
theorem instr_41_internal : internalFaults instr_41 = [] := by decide +kernel
theorem instr_41_omitted : omittedRefFaults instr_41 = [] := by decide +kernel
theorem instr_41_external : externalFaults statuteIndex instr_41 = [("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "the Constitution")] := by decide +kernel
theorem instr_41_defrefs : defRefFaults instr_41 = [] := by decide +kernel

-- ORD-IX-1971: Asian Development Bank Ordinance, 1971
def instr_42_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Agreement", "def:Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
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
def instr_42_defs : List String :=
  ["Agreement", "Bank"]
def instr_42_internalRefs : List (String × String × Nat) :=
  []
def instr_42_externalRefs : List (String × String × Nat) :=
  []
def instr_42_defRefs : List (String × String × Nat) :=
  []
def instr_42 : Instr :=
  { code := "ORD-IX-1971",
    title := "Asian Development Bank Ordinance, 1971",
    year := 1971,
    sections := instr_42_sections,
    defs := instr_42_defs,
    internalRefs := instr_42_internalRefs,
    externalRefs := instr_42_externalRefs,
    defRefs := instr_42_defRefs }
theorem instr_42_internal : internalFaults instr_42 = [] := by decide +kernel
theorem instr_42_omitted : omittedRefFaults instr_42 = [] := by decide +kernel
theorem instr_42_external : externalFaults statuteIndex instr_42 = [] := by decide +kernel
theorem instr_42_defrefs : defRefFaults instr_42 = [] := by decide +kernel

-- ACT-V-2019: Assets Declaration Act, 2019
def instr_43_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "def:court of law", "def:declarant", "def:holder of public office", "def:undisclosed assets", "def:undisclosed expenditure", "def:undisclosed sales"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(2)", "ss:(1)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] }]
def instr_43_defs : List String :=
  ["court of law", "declarant", "holder of public office", "undisclosed assets", "undisclosed expenditure", "undisclosed sales"]
def instr_43_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "5", 4), ("body:6", "9", 8), ("body:6", "11", 10), ("body:7", "6", 5), ("body:8", "3", 2), ("body:18", "3", 2)]
def instr_43_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-XXX-2018-2", 894), ("body:2", "ACT-V-2017", 53), ("body:2", "ACT-V-2017", 53), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-VII-1990", 796), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-VII-1990", 796), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:2", "ACT-V-2017", 53), ("body:3", "ORD-XLIX-2001", 333), ("body:3", "ACT-VII-1990", 796), ("body:3", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:5", "ORD-XLIX-2001", 333), ("body:5", "ORD-XLIX-2001", 333), ("body:5", "ORD-XLIX-2001", 333), ("body:5", "ACT-XXX-2018-2", 894), ("body:5", "ORD-XLIX-2001", 333), ("body:5", "ACT-XXX-2018-2", 894), ("body:6", "ACT-VII-1990", 796), ("body:6", "ORD-XLIX-2001", 333), ("body:6", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:6", "ORD-XLIX-2001", 333), ("body:6", "ACT-VII-1990", 796), ("body:6", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:11", "ORD-XLIX-2001", 333), ("body:13", "ACT-XXX-2018", 271), ("body:13", "ACT-XXX-2018-2", 894), ("body:14", "ACT-XXXIV-2017", 784), ("body:14", "ORD-XLIX-2001", 333), ("body:14", "ORD-XLIX-2001", 333), ("body:19", "Assets Declaration Ordinance, 2019", 962)]
def instr_43_defRefs : List (String × String × Nat) :=
  []
def instr_43 : Instr :=
  { code := "ACT-V-2019",
    title := "Assets Declaration Act, 2019",
    year := 2019,
    sections := instr_43_sections,
    defs := instr_43_defs,
    internalRefs := instr_43_internalRefs,
    externalRefs := instr_43_externalRefs,
    defRefs := instr_43_defRefs }
theorem instr_43_internal : internalFaults instr_43 = [] := by decide +kernel
theorem instr_43_omitted : omittedRefFaults instr_43 = [] := by decide +kernel
theorem instr_43_external : externalFaults statuteIndex instr_43 = [("body:19", "Assets Declaration Ordinance, 2019")] := by decide +kernel
theorem instr_43_defrefs : defRefFaults instr_43 = [] := by decide +kernel

-- ACT-VII-1975: Associated Cement (Vesting) Act, 1974
def instr_44_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Associated Cement", "def:commencing day", "def:Corporation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := true, subs := [] }]
def instr_44_defs : List String :=
  ["Associated Cement", "commencing day", "Corporation"]
def instr_44_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3), ("body:6", "4", 3), ("body:6", "4", 3)]
def instr_44_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:5", "Companies Act, 1913", 962)]
def instr_44_defRefs : List (String × String × Nat) :=
  []
def instr_44 : Instr :=
  { code := "ACT-VII-1975",
    title := "Associated Cement (Vesting) Act, 1974",
    year := 1974,
    sections := instr_44_sections,
    defs := instr_44_defs,
    internalRefs := instr_44_internalRefs,
    externalRefs := instr_44_externalRefs,
    defRefs := instr_44_defRefs }
theorem instr_44_internal : internalFaults instr_44 = [] := by decide +kernel
theorem instr_44_omitted : omittedRefFaults instr_44 = [] := by decide +kernel
theorem instr_44_external : externalFaults statuteIndex instr_44 = [("body:2", "Companies Act, 1913"), ("body:5", "Companies Act, 1913")] := by decide +kernel
theorem instr_44_defrefs : defRefFaults instr_44 = [] := by decide +kernel

-- ORD-LXXX-2002: Associated Press of Pakistan Corporation Ordinance, 2002
def instr_45_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:Board", "def:Bureau", "def:Chairman", "def:Corporation", "def:division concerned", "def:Managing Director", "def:member", "def:Minister", "def:prescribed", "def:regulations", "def:rules", "def:subscriber"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_45_defs : List String :=
  ["Board", "Bureau", "Chairman", "Corporation", "division concerned", "Managing Director", "member", "Minister", "prescribed", "regulations", "rules", "subscriber"]
def instr_45_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_45_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 652), ("body:16", "ORD-X-1961", 87), ("body:23", "Associated Press of Pakistan (Taking over) Ordinance, 1961", 962)]
def instr_45_defRefs : List (String × String × Nat) :=
  []
def instr_45 : Instr :=
  { code := "ORD-LXXX-2002",
    title := "Associated Press of Pakistan Corporation Ordinance, 2002",
    year := 2002,
    sections := instr_45_sections,
    defs := instr_45_defs,
    internalRefs := instr_45_internalRefs,
    externalRefs := instr_45_externalRefs,
    defRefs := instr_45_defRefs }
theorem instr_45_internal : internalFaults instr_45 = [] := by decide +kernel
theorem instr_45_omitted : omittedRefFaults instr_45 = [] := by decide +kernel
theorem instr_45_external : externalFaults statuteIndex instr_45 = [("body:23", "Associated Press of Pakistan (Taking over) Ordinance, 1961")] := by decide +kernel
theorem instr_45_defrefs : defRefFaults instr_45 = [] := by decide +kernel

-- ORD-XXIII-2001: Auditor General´s (Functions, Powers, Terms and Conditions of Service) Ordinance, 2001
def instr_46_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Auditor-General", "def:Controller General of Accounts", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_46_defs : List String :=
  ["Auditor-General", "Controller General of Accounts", "regulations", "rules"]
def instr_46_internalRefs : List (String × String × Nat) :=
  [("body:16", "11", 10)]
def instr_46_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ORD-XXIV-2001", 125), ("body:4", "the Constitution", 962), ("body:15", "Companies Ordinance, 1984", 962), ("body:23", "Pakistan (Audit and Accounts) Order, 1973", 962)]
def instr_46_defRefs : List (String × String × Nat) :=
  []
def instr_46 : Instr :=
  { code := "ORD-XXIII-2001",
    title := "Auditor General´s (Functions, Powers, Terms and Conditions of Service) Ordinance, 2001",
    year := 2001,
    sections := instr_46_sections,
    defs := instr_46_defs,
    internalRefs := instr_46_internalRefs,
    externalRefs := instr_46_externalRefs,
    defRefs := instr_46_defRefs }
theorem instr_46_internal : internalFaults instr_46 = [] := by decide +kernel
theorem instr_46_omitted : omittedRefFaults instr_46 = [] := by decide +kernel
theorem instr_46_external : externalFaults statuteIndex instr_46 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "the Constitution"), ("body:15", "Companies Ordinance, 1984"), ("body:23", "Pakistan (Audit and Accounts) Order, 1973")] := by decide +kernel
theorem instr_46_defrefs : defRefFaults instr_46 = [] := by decide +kernel

-- ORD-XXII-1979: Auqaf (Federal Control) (Repeal) Ordinance, 1979
def instr_47_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] }]
def instr_47_defs : List String :=
  []
def instr_47_internalRefs : List (String × String × Nat) :=
  []
def instr_47_externalRefs : List (String × String × Nat) :=
  [("body:2", "Auqaf (Federal Control) Act, 1976", 962)]
def instr_47_defRefs : List (String × String × Nat) :=
  []
def instr_47 : Instr :=
  { code := "ORD-XXII-1979",
    title := "Auqaf (Federal Control) (Repeal) Ordinance, 1979",
    year := 1979,
    sections := instr_47_sections,
    defs := instr_47_defs,
    internalRefs := instr_47_internalRefs,
    externalRefs := instr_47_externalRefs,
    defRefs := instr_47_defRefs }
theorem instr_47_internal : internalFaults instr_47 = [] := by decide +kernel
theorem instr_47_omitted : omittedRefFaults instr_47 = [] := by decide +kernel
theorem instr_47_external : externalFaults statuteIndex instr_47 = [("body:2", "Auqaf (Federal Control) Act, 1976")] := by decide +kernel
theorem instr_47_defrefs : defRefFaults instr_47 = [] := by decide +kernel

-- ORD-V-2000: Bahria University Ordinance, 2000
def instr_48_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Academic Council", "def:affiliated institution", "def:authority", "def:Board", "def:Chancellor", "def:Constituent Units", "def:Committee", "def:head", "def:institute", "def:prescribed", "def:Pro-Chancellor", "def:Rector", "def:Registrar", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(k)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(l)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] }]
def instr_48_defs : List String :=
  ["Academic Council", "affiliated institution", "authority", "Board", "Chancellor", "Constituent Units", "Committee", "head", "institute", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "University"]
def instr_48_internalRefs : List (String × String × Nat) :=
  [("body:2", "19", 18), ("body:2", "15", 14), ("body:2", "16", 15), ("body:2", "18", 17), ("body:2", "8", 7), ("body:2", "9", 8), ("body:9", "4", 3)]
def instr_48_externalRefs : List (String × String × Nat) :=
  [("body:31", "ACT-XIX-1925", 734)]
def instr_48_defRefs : List (String × String × Nat) :=
  []
def instr_48 : Instr :=
  { code := "ORD-V-2000",
    title := "Bahria University Ordinance, 2000",
    year := 2000,
    sections := instr_48_sections,
    defs := instr_48_defs,
    internalRefs := instr_48_internalRefs,
    externalRefs := instr_48_externalRefs,
    defRefs := instr_48_defRefs }
theorem instr_48_internal : internalFaults instr_48 = [] := by decide +kernel
theorem instr_48_omitted : omittedRefFaults instr_48 = [] := by decide +kernel
theorem instr_48_external : externalFaults statuteIndex instr_48 = [] := by decide +kernel
theorem instr_48_defrefs : defRefFaults instr_48 = [] := by decide +kernel

-- ACT-XVIII-1891: Bankers' Books Evidence Act, 1891
def instr_49_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "def:company", "def:banker", "def:bankers' books", "def:legal proceeding", "def:the Court", "def:Judge", "def:trial", "def:certified copy"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] }]
def instr_49_defs : List String :=
  ["company", "banker", "bankers' books", "legal proceeding", "the Court", "Judge", "trial", "certified copy"]
def instr_49_internalRefs : List (String × String × Nat) :=
  []
def instr_49_externalRefs : List (String × String × Nat) :=
  []
def instr_49_defRefs : List (String × String × Nat) :=
  []
def instr_49 : Instr :=
  { code := "ACT-XVIII-1891",
    title := "Bankers' Books Evidence Act, 1891",
    year := 1891,
    sections := instr_49_sections,
    defs := instr_49_defs,
    internalRefs := instr_49_internalRefs,
    externalRefs := instr_49_externalRefs,
    defRefs := instr_49_defRefs }
theorem instr_49_internal : internalFaults instr_49 = [] := by decide +kernel
theorem instr_49_omitted : omittedRefFaults instr_49 = [] := by decide +kernel
theorem instr_49_external : externalFaults statuteIndex instr_49 = [] := by decide +kernel
theorem instr_49_defrefs : defRefFaults instr_49 = [] := by decide +kernel

-- ORD-LVII-1962: Banking Companies Ordinance, 1962
def instr_50_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "expl", "cl:(ca)", "cl:(d)", "cl:(da)", "cl:(dd)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(fa)", "cl:(ff)", "cl:(ffa)", "cl:(g)", "cl:(gg)", "cl:(h)", "cl:(ha)", "cl:(j)", "cl:(k)", "cl:(ka)", "cl:(l)", "cl:(m)", "cl:(mm)", "cl:(mma)", "cl:(n)", "cl:(o)", "scl:(iii)", "def:approved securities", "def:banking", "def:banking company", "def:banking company under Resolution", "def:bridge bank", "def:creditor", "def:company", "def:debtor", "def:demand liabilities", "def:time liabilities", "def:Executive Committee", "def:foreign banking company", "def:gold", "def:Minister-in-charge", "def:prescribed", "def:secured loan or advance", "def:unsecured loan or advance", "def:securities", "def:sponsor shares", "def:State Bank", "def:person", "def:undertaking"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "cl:(c)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15A", omitted := false, subs := [] },
   { ctx := "body", label := "15B", omitted := true, subs := [] },
   { ctx := "body", label := "15C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(ddd)", "cl:(e)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "expl", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)"] },
   { ctx := "body", label := "25AA", omitted := true, subs := [] },
   { ctx := "body", label := "25B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "27A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "27B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(15A)", "ss:(15B)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "33B", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "39A", omitted := false, subs := [] },
   { ctx := "body", label := "39B", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(iv)", "scl:(v)", "def:Islamic banking institution", "def:Islamic Deposit Account", "def:Islamic Deposit Account Holder", "def:Investment Account", "def:Unrestricted Investment Account", "def:Restricted Investment Account", "def:Investment Account Holder", "def:Ordinance", "def:Shariah", "def:Islamic financial institution", "def:Principles of Shariah"] },
   { ctx := "body", label := "39C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "39D", omitted := false, subs := [] },
   { ctx := "body", label := "39E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "cl:(c)"] },
   { ctx := "body", label := "39F", omitted := false, subs := [] },
   { ctx := "body", label := "39G", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39H", omitted := false, subs := [] },
   { ctx := "body", label := "39I", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "39J", omitted := false, subs := [] },
   { ctx := "body", label := "39K", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39L", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "40A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "41A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "41B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41D", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(3)"] },
   { ctx := "body", label := "42A", omitted := false, subs := [] },
   { ctx := "body", label := "42B", omitted := false, subs := [] },
   { ctx := "body", label := "42C", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42D", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "42E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "42F", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42G", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(3)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "42H", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)", "cl:(c)", "ss:(10)"] },
   { ctx := "body", label := "42I", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "cl:(f)", "cl:(g)", "prov", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "43AA", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "43B", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43C", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "43D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "43E", omitted := false, subs := [] },
   { ctx := "body", label := "43F", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := true, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(aa)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(bb)", "cl:(f)", "ss:(11)", "prov", "ss:(12)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "82A", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "82B", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "82C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "82D", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "82E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "82F", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)"] },
   { ctx := "body", label := "82G", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(1B)", "ss:(1C)", "ss:(1D)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "ss:(5B)", "expl", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)", "ss:(8)", "prov", "ss:(9)"] },
   { ctx := "body", label := "83A", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "91A", omitted := false, subs := [] },
   { ctx := "body", label := "91B", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "93A", omitted := false, subs := [] },
   { ctx := "body", label := "93B", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "93C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93CA", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "93D", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "95", omitted := true, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["cl:(d)", "scl:(i)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch3", label := "7", omitted := false, subs := ["cl:(b)", "scl:(i)"] },
   { ctx := "sch3", label := "8", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch3", label := "9", omitted := false, subs := ["scl:(iii)", "scl:(iv)"] },
   { ctx := "sch3", label := "10", omitted := false, subs := ["cl:(c)", "scl:(vi)", "scl:(vii)", "cl:(e)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch3", label := "6", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := ["cl:(f)"] },
   { ctx := "sch3", label := "9", omitted := false, subs := ["cl:(f)"] },
   { ctx := "sch3", label := "10", omitted := false, subs := ["cl:(g)"] },
   { ctx := "sch3", label := "11", omitted := false, subs := ["cl:(h)"] },
   { ctx := "sch3", label := "12", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "scl:(v)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] }]
def instr_50_defs : List String :=
  ["approved securities", "banking", "banking company", "banking company under Resolution", "bridge bank", "creditor", "company", "debtor", "demand liabilities", "time liabilities", "Executive Committee", "foreign banking company", "gold", "Minister-in-charge", "prescribed", "secured loan or advance", "unsecured loan or advance", "securities", "sponsor shares", "State Bank", "person", "undertaking", "Islamic banking institution", "Islamic Deposit Account", "Islamic Deposit Account Holder", "Investment Account", "Unrestricted Investment Account", "Restricted Investment Account", "Investment Account Holder", "Ordinance", "Shariah", "Islamic financial institution", "Principles of Shariah"]
def instr_50_internalRefs_0 : List (String × String × Nat) :=
  [("body:3A", "6", 6), ("body:3A", "13", 13), ("body:3A", "41C", 68), ("body:3A", "42", 70), ("body:3A", "42A", 71), ("body:3A", "42B", 72), ("body:3A", "42C", 73), ("body:3A", "42D", 74), ("body:3A", "42E", 75), ("body:3A", "42F", 76), ("body:3A", "42G", 77), ("body:3A", "42H", 78), ("body:3A", "42I", 79), ("body:5", "13", 13), ("body:5", "29", 38), ("body:5", "42D", 74), ("body:5", "40", 63), ("body:5", "7", 7), ("body:5", "42H", 78), ("body:5", "42E", 75), ("body:8", "23", 26), ("body:9", "7", 7), ("body:9", "7", 7), ("body:10", "7", 7), ("body:13", "83", 134), ("body:18", "7", 7), ("body:21", "34", 45), ("body:23", "7", 7), ("body:28", "40", 63), ("body:29", "13", 13), ("body:35", "34", 45), ("body:36", "34", 45), ("body:37", "36", 47), ("body:38", "34", 45), ("body:39A", "39B", 52), ("body:39A", "39B", 52), ("body:39A", "26A", 33), ("body:39B", "3A", 3), ("body:39C", "7", 7), ("body:39K", "26A", 33), ("body:40", "27A", 35), ("body:40", "27A", 35), ("body:40A", "40", 63), ("body:41", "3A", 3), ("body:41B", "41A", 66), ("body:41B", "41A", 66), ("body:41C", "41A", 66), ("body:41C", "41B", 67), ("body:41C", "42", 70), ("body:41C", "42C", 73), ("body:41C", "42D", 74), ("body:41C", "42E", 75), ("body:41C", "41A", 66), ("body:41C", "41B", 67), ("body:41C", "42", 70), ("body:41C", "42D", 74), ("body:41C", "41A", 66), ("body:41C", "41B", 67), ("body:41D", "41A", 66), ("body:41D", "42E", 75), ("body:42", "41", 65), ("body:42A", "3A", 3), ("body:42C", "42B", 72), ("body:42D", "42", 70), ("body:42D", "42", 70), ("body:42D", "40A", 64), ("body:42E", "42D", 74), ("body:42E", "42F", 76), ("body:42E", "42G", 77), ("body:42E", "42H", 78), ("body:42E", "27", 34), ("body:42E", "49", 93), ("body:42E", "42D", 74), ("body:42E", "42E", 75), ("body:42E", "42D", 74), ("body:42E", "58", 102), ("body:42E", "42D", 74), ("body:42E", "42H", 78), ("body:42F", "42D", 74), ("body:42G", "42D", 74), ("body:42G", "42D", 74), ("body:42G", "42D", 74), ("body:42G", "42E", 75), ("body:42G", "42B", 72), ("body:42G", "42I", 79), ("body:42G", "3A", 3), ("body:42H", "5", 5), ("body:42H", "42E", 75), ("body:42H", "42I", 79), ("body:42H", "42G", 77), ("body:42H", "59", 103), ("body:42H", "49", 93), ("body:42I", "42D", 74), ("body:42I", "42E", 75), ("body:42I", "42G", 77), ("body:42I", "42D", 74), ("body:43", "13", 13), ("body:43", "14", 14), ("body:43", "21", 24), ("body:43", "22", 25), ("body:43", "29", 38), ("body:43", "30", 39), ("body:43", "27", 34), ("body:43", "27", 34), ("body:43A", "27", 34), ("body:43A", "27A", 35), ("body:43A", "40", 63), ("body:43AA", "43A", 81), ("body:43AA", "43B", 83), ("body:43AA", "43F", 87), ("body:43B", "43A", 81), ("body:43B", "27", 34), ("body:43B", "27A", 35), ("body:43B", "43AA", 82), ("body:43B", "43D", 85), ("body:43B", "43E", 86), ("body:43C", "43B", 83), ("body:43C", "43B", 83), ("body:43C", "43D", 85), ("body:43C", "43E", 86), ("body:43C", "43F", 87), ("body:43C", "43B", 83), ("body:43D", "43C", 84), ("body:43D", "43B", 83), ("body:43D", "43B", 83), ("body:43D", "43F", 87), ("body:43D", "43B", 83), ("body:43D", "43B", 83), ("body:43E", "43B", 83), ("body:43F", "43B", 83), ("body:43F", "45", 89), ("body:43F", "49", 93), ("body:43F", "59", 103), ("body:43F", "43B", 83), ("body:45", "42D", 74), ("body:45", "42E", 75), ("body:48", "3A", 3), ("body:49", "45", 89), ("body:49", "59", 103), ("body:49", "13", 13), ("body:49", "27", 34), ("body:49", "26A", 33), ("body:49", "13", 13), ("body:49", "42D", 74), ("body:49", "42G", 77), ("body:49", "42H", 78), ("body:49", "42B", 72), ("body:52", "50", 94), ("body:52", "51", 95), ("body:54", "58", 102), ("body:54", "58", 102), ("body:58", "42I", 79), ("body:58", "3A", 3), ("body:61", "62", 106), ("body:62", "79", 123), ("body:63", "92", 146), ("body:63", "79", 123), ("body:67", "70", 114), ("body:70", "66", 110), ("body:70", "47", 91), ("body:70", "47", 91), ("body:70", "48", 92), ("body:70", "47", 91), ("body:70", "47", 91), ("body:71", "63", 107), ("body:72", "69", 113), ("body:76", "75", 119), ("body:77", "45", 89), ("body:79", "92", 146), ("body:82", "61", 105), ("body:82D", "82C", 129), ("body:83", "27", 34), ("body:83", "43A", 81), ("body:83", "43AA", 82), ("body:83", "43C", 84), ("body:83", "43D", 85), ("body:83", "43E", 86), ("body:83", "27A", 35), ("body:83", "24", 27), ("body:83", "40", 63), ("body:83", "26A", 33), ("body:83", "41D", 69), ("body:83", "29", 38), ("body:83", "13", 13), ("body:83", "25", 28), ("body:84", "83", 134), ("body:90", "11", 11), ("body:90", "15", 15), ("body:91", "11", 11), ("body:91A", "5", 5), ("body:91A", "13", 13), ("body:91A", "15A", 16), ("body:91A", "15B", 17), ("body:91A", "15C", 18), ("body:91A", "21", 24), ("body:91A", "24", 27), ("body:91A", "25", 28), ("body:91A", "25A", 29), ("body:91A", "25B", 31), ("body:91A", "26A", 33)]
def instr_50_internalRefs_1 : List (String × String × Nat) :=
  [("body:91A", "91", 143), ("body:93A", "5", 5), ("body:93D", "93A", 148), ("body:93D", "93B", 149), ("body:93D", "93C", 150), ("body:93D", "93D", 152)]
def instr_50_internalRefs : List (String × String × Nat) :=
  instr_50_internalRefs_0 ++ (instr_50_internalRefs_1)
def instr_50_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:3A", "ORD-LV-2001", 467), ("body:3A", "ORD-LV-2001", 467), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Banking Tribunals Ordinance 1984", 962), ("body:5", "ACT-XXXIII-1956", 833), ("body:5", "Banking Tribunals Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "ACT-XXXIII-1956", 833), ("body:7", "Banking Tribunals Ordinance, 1984", 962), ("body:7", "ORD-XXXI-1980", 473), ("body:8", "Companies Ordinance 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:13", "ACT-XXXIII-1956", 833), ("body:14", "ACT-XIX-2017", 113), ("body:15A", "Companies Ordinance, 1984", 962), ("body:16", "Companies Ordinance, 1984", 962), ("body:19", "Companies Ordinance, 1984", 962), ("body:19", "Companies Ordinance, 1984", 962), ("body:22", "ACT-XXVI-1881", 548), ("body:23", "ORD-XXXI-1980", 473), ("body:23", "ORD-LV-2001", 467), ("body:25B", "ACT-I-1890", 781), ("body:29", "ACT-XXXIII-1956", 833), ("body:29", "ACT-XXVI-1881", 548), ("body:29", "ACT-XXXIII-1956", 833), ("body:30", "ACT-XXVI-1881", 548), ("body:31", "ACT-IX-1908", 431), ("body:31", "ACT-V-1908", 108), ("body:31", "ACT-XLV-1860", 652), ("body:31", "ACT-V-1898", 109), ("body:34", "ACT-XIX-2017", 113), ("body:35", "ORD-X-1961", 87), ("body:35", "Companies Act, 1913", 962), ("body:37", "Companies Ordinance, 1984", 962), ("body:40", "Companies Ordinance, 1984", 962), ("body:42", "ACT-XIX-2017", 113), ("body:42", "ACT-III-2015", 800), ("body:42", "ACT-III-2015", 800), ("body:42D", "ACT-XIX-2017", 113), ("body:42D", "ACT-III-2015", 800), ("body:42D", "Securities & Exchange Commission of Pakistan Act, 1997", 962), ("body:42E", "ACT-XXXIII-1956", 833), ("body:42E", "ACT-XXXIII-1956", 833), ("body:42E", "ACT-XXXVII-2016", 167), ("body:42G", "Industrial Relations Ordinance, 1969", 962), ("body:42G", "Industrial Relations Ordinance, 1969", 962), ("body:42G", "Industrial Disputes Ordinance, 1959", 962), ("body:42G", "ACT-XXXVII-2016", 167), ("body:42G", "ACT-XXXVII-2016", 167), ("body:42H", "ACT-XXXVII-2016", 167), ("body:42H", "ACT-XIX-2017", 113), ("body:42I", "ACT-XXXVII-2016", 167), ("body:43C", "Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("body:43D", "ACT-XIX-1974", 51), ("body:43D", "ACT-IX-1908", 431), ("body:43D", "Banking Companies (Amendment) Ordinance, 1979", 962), ("body:43F", "Part IX of the Companies Ordinance, 1984", 962), ("body:43F", "ACT-V-1920", 737), ("body:43F", "ACT-V-1920", 737)]
def instr_50_externalRefs_1 : List (String × String × Nat) :=
  [("body:46", "ACT-XIX-2017", 113), ("body:49", "ACT-XIX-2017", 113), ("body:49", "ACT-XIX-2017", 113), ("body:49", "ACT-XIX-2017", 113), ("body:50", "Companies Ordinance, 1984", 962), ("body:50", "Companies Ordinance, 1984", 962), ("body:51", "ACT-XIX-2017", 113), ("body:52", "ACT-XIX-2017", 113), ("body:53", "Companies Ordinance, 1984", 962), ("body:54", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:56", "Companies Ordinance, 1984", 962), ("body:57", "Companies Ordinance, 1984", 962), ("body:58", "ACT-XXXVII-2016", 167), ("body:58", "ACT-XXXVII-2016", 167), ("body:58", "ACT-XXXVII-2016", 167), ("body:58", "ACT-XIX-2017", 113), ("body:58", "ACT-XIX-2017", 113), ("body:59", "ACT-XIX-2017", 113), ("body:60", "Companies Ordinance, 1984", 962), ("body:60", "ACT-V-1908", 108), ("body:60", "ACT-V-1898", 109), ("body:61", "Companies Ordinance, 1984", 962), ("body:64", "Companies Ordinance, 1984", 962), ("body:64", "Companies Ordinance, 1984", 962), ("body:65", "Evidence Act, 1872", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "ACT-V-1908", 108), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:69", "Companies Ordinance, 1984", 962), ("body:69", "ACT-V-1898", 109), ("body:69", "ACT-V-1898", 109), ("body:69", "ACT-V-1898", 109), ("body:69", "Companies Ordinance, 1984", 962), ("body:69", "ACT-V-1898", 109), ("body:69", "ACT-V-1898", 109), ("body:70", "Companies Ordinance, 1984", 962), ("body:70", "Companies Ordinance, 1984", 962), ("body:70", "Companies Ordinance, 1984", 962), ("body:71", "Companies Ordinance, 1984", 962), ("body:73", "ACT-IX-1908", 431), ("body:73", "ACT-IX-1908", 431), ("body:73", "Companies Ordinance, 1984", 962), ("body:78", "ACT-V-1908", 108), ("body:84", "ACT-V-1898", 109), ("body:86", "Companies Ordinance, 1984", 962), ("body:88", "Companies Ordinance, 1984", 962), ("body:89", "Companies Ordinance, 1984", 962), ("body:92", "ACT-X-1897", 287), ("body:93D", "Banking Tribunals Ordinance, 1984", 962)]
def instr_50_externalRefs : List (String × String × Nat) :=
  instr_50_externalRefs_0 ++ (instr_50_externalRefs_1)
def instr_50_defRefs : List (String × String × Nat) :=
  [("body:70", "State Bank", 19), ("body:70", "State Bank", 19), ("body:70", "State Bank", 19)]
def instr_50 : Instr :=
  { code := "ORD-LVII-1962",
    title := "Banking Companies Ordinance, 1962",
    year := 1962,
    sections := instr_50_sections,
    defs := instr_50_defs,
    internalRefs := instr_50_internalRefs,
    externalRefs := instr_50_externalRefs,
    defRefs := instr_50_defRefs }
def instr_50_internal_expected_0 : List (String × String) :=
  []
theorem instr_50_internal_0 : internalFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_internal_expected_0 := by decide +kernel
def instr_50_internal_expected_1 : List (String × String) :=
  []
theorem instr_50_internal_1 : internalFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_internal_expected_1 := by decide +kernel
theorem instr_50_internal : internalFaults instr_50 = instr_50_internal_expected_0 ++ (instr_50_internal_expected_1) :=
  ((splitInternal instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1) rfl rfl).trans
    (appEq instr_50_internal_0 instr_50_internal_1))
def instr_50_omitted_expected_0 : List (String × String) :=
  [("body:70", "47"), ("body:70", "47"), ("body:70", "47"), ("body:70", "47"), ("body:91A", "15B")]
theorem instr_50_omitted_0 : omittedRefFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_omitted_expected_0 := by decide +kernel
def instr_50_omitted_expected_1 : List (String × String) :=
  []
theorem instr_50_omitted_1 : omittedRefFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_omitted_expected_1 := by decide +kernel
theorem instr_50_omitted : omittedRefFaults instr_50 = instr_50_omitted_expected_0 ++ (instr_50_omitted_expected_1) :=
  ((splitOmitted instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1) rfl rfl).trans
    (appEq instr_50_omitted_0 instr_50_omitted_1))
def instr_50_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Banking Tribunals Ordinance 1984"), ("body:5", "Banking Tribunals Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:7", "Banking Tribunals Ordinance, 1984"), ("body:8", "Companies Ordinance 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:15A", "Companies Ordinance, 1984"), ("body:16", "Companies Ordinance, 1984"), ("body:19", "Companies Ordinance, 1984"), ("body:19", "Companies Ordinance, 1984"), ("body:35", "Companies Act, 1913"), ("body:37", "Companies Ordinance, 1984"), ("body:40", "Companies Ordinance, 1984"), ("body:42D", "Securities & Exchange Commission of Pakistan Act, 1997"), ("body:42G", "Industrial Relations Ordinance, 1969"), ("body:42G", "Industrial Relations Ordinance, 1969"), ("body:42G", "Industrial Disputes Ordinance, 1959"), ("body:43C", "Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("body:43D", "Banking Companies (Amendment) Ordinance, 1979"), ("body:43F", "Part IX of the Companies Ordinance, 1984")]
theorem instr_50_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_50_externalRefs_0, []⟩ = instr_50_external_expected_0 := by decide +kernel
def instr_50_external_expected_1 : List (String × String) :=
  [("body:50", "Companies Ordinance, 1984"), ("body:50", "Companies Ordinance, 1984"), ("body:53", "Companies Ordinance, 1984"), ("body:54", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:56", "Companies Ordinance, 1984"), ("body:57", "Companies Ordinance, 1984"), ("body:60", "Companies Ordinance, 1984"), ("body:61", "Companies Ordinance, 1984"), ("body:64", "Companies Ordinance, 1984"), ("body:64", "Companies Ordinance, 1984"), ("body:65", "Evidence Act, 1872"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:69", "Companies Ordinance, 1984"), ("body:69", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:71", "Companies Ordinance, 1984"), ("body:73", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:88", "Companies Ordinance, 1984"), ("body:89", "Companies Ordinance, 1984"), ("body:93D", "Banking Tribunals Ordinance, 1984")]
theorem instr_50_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_50_externalRefs_1, []⟩ = instr_50_external_expected_1 := by decide +kernel
theorem instr_50_external : externalFaults statuteIndex instr_50 = instr_50_external_expected_0 ++ (instr_50_external_expected_1) :=
  ((splitExternal statuteIndex instr_50 instr_50_externalRefs_0 (instr_50_externalRefs_1) rfl).trans
    (appEq instr_50_external_0 instr_50_external_1))
theorem instr_50_defrefs : defRefFaults instr_50 = [] := by decide +kernel

-- ACT-V-1994: Banking Tribunals (Validation of Orders) Act, 1994
def instr_51_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_51_defs : List String :=
  []
def instr_51_internalRefs : List (String × String × Nat) :=
  []
def instr_51_externalRefs : List (String × String × Nat) :=
  [("body:2", "Banking Tribunals (Amendment) Act, 1992", 962)]
def instr_51_defRefs : List (String × String × Nat) :=
  []
def instr_51 : Instr :=
  { code := "ACT-V-1994",
    title := "Banking Tribunals (Validation of Orders) Act, 1994",
    year := 1994,
    sections := instr_51_sections,
    defs := instr_51_defs,
    internalRefs := instr_51_internalRefs,
    externalRefs := instr_51_externalRefs,
    defRefs := instr_51_defRefs }
theorem instr_51_internal : internalFaults instr_51 = [] := by decide +kernel
theorem instr_51_omitted : omittedRefFaults instr_51 = [] := by decide +kernel
theorem instr_51_external : externalFaults statuteIndex instr_51 = [("body:2", "Banking Tribunals (Amendment) Act, 1992")] := by decide +kernel
theorem instr_51_defrefs : defRefFaults instr_51 = [] := by decide +kernel

-- ACT-XIX-1974: Banks (Nationalization) Act, 1974
def instr_52_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "ss:(6)", "ss:(7)", "def:bank", "def:Board", "def:commencing day", "def:loans and advances", "def:prescribed", "def:State Bank"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5B", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] }]
def instr_52_defs : List String :=
  ["bank", "Board", "commencing day", "loans and advances", "prescribed", "State Bank"]
def instr_52_internalRefs : List (String × String × Nat) :=
  [("body:5", "6", 7), ("body:5B", "5A", 5), ("body:5B", "5A", 5), ("body:6", "5", 4), ("body:6", "7", 9), ("body:6A", "5", 4), ("body:6A", "6", 7), ("body:11A", "11", 13)]
def instr_52_externalRefs : List (String × String × Nat) :=
  [("body:3", "Companies Act, 1913", 962), ("body:3", "ORD-LVII-1962", 49), ("body:3", "Cooperative Societies Act, 1925", 962), ("body:3", "Government Savings Bank Act, 1873", 962), ("body:3", "ORD-LVII-1962", 49), ("body:3", "ACT-XXXIII-1956", 833), ("body:3", "ORD-LVII-1962", 49), ("body:5", "Companies Act, 1913", 962), ("body:7", "ACT-XXXIII-1956", 833), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "ORD-LVII-1962", 49), ("body:17", "State Bank Act, 1956", 962), ("body:17", "ORD-LVII-1962", 49), ("body:17", "ORD-LVII-1962", 49), ("body:21", "Companies Ordinance, 1984", 962)]
def instr_52_defRefs : List (String × String × Nat) :=
  []
def instr_52 : Instr :=
  { code := "ACT-XIX-1974",
    title := "Banks (Nationalization) Act, 1974",
    year := 1974,
    sections := instr_52_sections,
    defs := instr_52_defs,
    internalRefs := instr_52_internalRefs,
    externalRefs := instr_52_externalRefs,
    defRefs := instr_52_defRefs }
theorem instr_52_internal : internalFaults instr_52 = [] := by decide +kernel
theorem instr_52_omitted : omittedRefFaults instr_52 = [] := by decide +kernel
theorem instr_52_external : externalFaults statuteIndex instr_52 = [("body:3", "Companies Act, 1913"), ("body:3", "Cooperative Societies Act, 1925"), ("body:3", "Government Savings Bank Act, 1873"), ("body:5", "Companies Act, 1913"), ("body:11", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:17", "State Bank Act, 1956"), ("body:21", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_52_defrefs : defRefFaults instr_52 = [] := by decide +kernel

-- ACT-XI-1974: Banks (Transfer of Assets and Liabilities) Act, 1974
def instr_53_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "def:National Bank of Pakistan", "def:specified offices and branches", "def:undertaking of a specified office or branch"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] }]
def instr_53_defs : List String :=
  ["National Bank of Pakistan", "specified offices and branches", "undertaking of a specified office or branch"]
def instr_53_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:5", "4", 3), ("body:6", "4", 3), ("body:9", "4", 3), ("body:10", "4", 3), ("body:11", "4", 3), ("body:12", "4", 3)]
def instr_53_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1949", 490), ("body:9", "ORD-X-1961", 87)]
def instr_53_defRefs : List (String × String × Nat) :=
  []
def instr_53 : Instr :=
  { code := "ACT-XI-1974",
    title := "Banks (Transfer of Assets and Liabilities) Act, 1974",
    year := 1974,
    sections := instr_53_sections,
    defs := instr_53_defs,
    internalRefs := instr_53_internalRefs,
    externalRefs := instr_53_externalRefs,
    defRefs := instr_53_defRefs }
theorem instr_53_internal : internalFaults instr_53 = [] := by decide +kernel
theorem instr_53_omitted : omittedRefFaults instr_53 = [] := by decide +kernel
theorem instr_53_external : externalFaults statuteIndex instr_53 = [] := by decide +kernel
theorem instr_53_defrefs : defRefFaults instr_53 = [] := by decide +kernel

-- ACT-V-2017: Benami Transactions (Prohibition) Act, 2017
def instr_54_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(13)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(15A)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "def:Adjudicating Authority", "def:Administrator", "def:Approving Authority", "def:attachment", "def:authority", "def:banking company", "def:Benami property", "def:Benami transaction", "def:Benamidar", "def:bench", "def:beneficial owner", "def:Board", "def:High Court", "def:Initiating Officer", "def:Member", "def:notification", "def:person", "def:prescribed", "def:property", "def:Special Court", "def:Tribunal", "def:trustee"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(2)", "ss:(3)", "expl", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] }]
def instr_54_defs : List String :=
  ["Adjudicating Authority", "Administrator", "Approving Authority", "attachment", "authority", "banking company", "Benami property", "Benami transaction", "Benamidar", "bench", "beneficial owner", "Board", "High Court", "Initiating Officer", "Member", "notification", "person", "prescribed", "property", "Special Court", "Tribunal", "trustee"]
def instr_54_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "50", 49), ("body:2", "30", 29), ("body:22", "24", 23), ("body:22", "24", 23), ("body:24", "22", 21), ("body:24", "22", 21), ("body:24", "22", 21), ("body:25", "24", 23), ("body:25", "44", 43), ("body:25", "22", 21), ("body:26", "22", 21), ("body:26", "25", 24), ("body:27", "25", 24), ("body:44", "24", 23), ("body:53", "52", 51), ("body:54", "25", 24)]
def instr_54_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-IV-2007", 243), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXXIX-1925", 838), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-IX-1932", 674), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-IX-1932", 674), ("body:2", "ACT-II-1882", 882), ("body:2", "Trusts Act, 1882", 962), ("body:2", "ACT-XXXIX-1925", 838), ("body:2", "ACT-IX-1932", 674), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "Companies Ordinance, 1984", 962), ("body:8", "ACT-V-1908", 108), ("body:16", "ACT-V-1908", 108), ("body:16", "ACT-XLV-1860", 652), ("body:38", "ACT-V-1908", 108), ("body:38", "ACT-V-1908", 108), ("body:38", "PO-X-1984", 755), ("body:38", "ACT-XLV-1860", 652), ("body:38", "ACT-V-1898", 109), ("body:42", "ACT-XLV-1860", 652), ("body:46", "ORD-X-1961", 87), ("body:46", "ACT-XIV-1966", 133), ("body:47", "ACT-V-1908", 108), ("body:48", "ACT-V-1898", 109), ("body:49", "ACT-V-1898", 109), ("body:49", "ACT-V-1898", 109), ("body:49", "ACT-V-1898", 109), ("body:54", "ACT-IV-1882", 875), ("body:57", "ACT-V-1898", 109)]
def instr_54_defRefs : List (String × String × Nat) :=
  []
def instr_54 : Instr :=
  { code := "ACT-V-2017",
    title := "Benami Transactions (Prohibition) Act, 2017",
    year := 2017,
    sections := instr_54_sections,
    defs := instr_54_defs,
    internalRefs := instr_54_internalRefs,
    externalRefs := instr_54_externalRefs,
    defRefs := instr_54_defRefs }
theorem instr_54_internal : internalFaults instr_54 = [] := by decide +kernel
theorem instr_54_omitted : omittedRefFaults instr_54 = [] := by decide +kernel
theorem instr_54_external : externalFaults statuteIndex instr_54 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Trusts Act, 1882"), ("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_54_defrefs : defRefFaults instr_54 = [] := by decide +kernel

-- ACT-XVIII-2010: Benazir Income Support Programme Act, 2010
def instr_55_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "def:applicant", "def:Board", "def:Chief Patron", "def:Council", "def:eligible person", "def:employee", "def:Executive Patron", "def:Management", "def:Member", "def:Programme", "def:regulations", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_55_defs : List String :=
  ["applicant", "Board", "Chief Patron", "Council", "eligible person", "employee", "Executive Patron", "Management", "Member", "Programme", "regulations", "Secretary"]
def instr_55_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "8", 8), ("body:2", "11", 13), ("body:2", "3", 2)]
def instr_55_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-XLV-1860", 652), ("body:24", "Benazir Income Support Programme Ordinance, 2009", 962), ("body:24", "Benazir Income Support Programme Ordinance, 2009", 962)]
def instr_55_defRefs : List (String × String × Nat) :=
  []
def instr_55 : Instr :=
  { code := "ACT-XVIII-2010",
    title := "Benazir Income Support Programme Act, 2010",
    year := 2010,
    sections := instr_55_sections,
    defs := instr_55_defs,
    internalRefs := instr_55_internalRefs,
    externalRefs := instr_55_externalRefs,
    defRefs := instr_55_defRefs }
theorem instr_55_internal : internalFaults instr_55 = [] := by decide +kernel
theorem instr_55_omitted : omittedRefFaults instr_55 = [] := by decide +kernel
theorem instr_55_external : externalFaults statuteIndex instr_55 = [("body:24", "Benazir Income Support Programme Ordinance, 2009"), ("body:24", "Benazir Income Support Programme Ordinance, 2009")] := by decide +kernel
theorem instr_55_defrefs : defRefFaults instr_55 = [] := by decide +kernel

-- ACT-IX-1856: Bills of Lading Act, 1856
def instr_56_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] }]
def instr_56_defs : List String :=
  []
def instr_56_internalRefs : List (String × String × Nat) :=
  []
def instr_56_externalRefs : List (String × String × Nat) :=
  []
def instr_56_defRefs : List (String × String × Nat) :=
  []
def instr_56 : Instr :=
  { code := "ACT-IX-1856",
    title := "Bills of Lading Act, 1856",
    year := 1856,
    sections := instr_56_sections,
    defs := instr_56_defs,
    internalRefs := instr_56_internalRefs,
    externalRefs := instr_56_externalRefs,
    defRefs := instr_56_defRefs }
theorem instr_56_internal : internalFaults instr_56 = [] := by decide +kernel
theorem instr_56_omitted : omittedRefFaults instr_56 = [] := by decide +kernel
theorem instr_56_external : externalFaults statuteIndex instr_56 = [] := by decide +kernel
theorem instr_56_defrefs : defRefFaults instr_56 = [] := by decide +kernel

-- ACT-II-2026: Biological and Toxin Weapons Convention (Implementation) Act, 2026
def instr_57_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:aid and abetment", "def:biological agents", "def:biological weapons", "def:Convention", "def:conveyance", "def:development", "def:central authority", "def:enforcement agency", "def:equipment", "def:export", "def:oversight committee", "def:import", "def:material", "def:means of delivery", "def:permitted purpose", "def:person", "def:technology", "def:toxin"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(1)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_57_defs : List String :=
  ["aid and abetment", "biological agents", "biological weapons", "Convention", "conveyance", "development", "central authority", "enforcement agency", "equipment", "export", "oversight committee", "import", "material", "means of delivery", "permitted purpose", "person", "technology", "toxin"]
def instr_57_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "10", 9), ("body:5", "3", 2), ("body:5", "4", 3)]
def instr_57_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:5", "Delivery System Act, 2004", 962), ("body:8", "ACT-V-1898", 109)]
def instr_57_defRefs : List (String × String × Nat) :=
  []
def instr_57 : Instr :=
  { code := "ACT-II-2026",
    title := "Biological and Toxin Weapons Convention (Implementation) Act, 2026",
    year := 2026,
    sections := instr_57_sections,
    defs := instr_57_defs,
    internalRefs := instr_57_internalRefs,
    externalRefs := instr_57_externalRefs,
    defRefs := instr_57_defRefs }
theorem instr_57_internal : internalFaults instr_57 = [] := by decide +kernel
theorem instr_57_omitted : omittedRefFaults instr_57 = [] := by decide +kernel
theorem instr_57_external : externalFaults statuteIndex instr_57 = [("body:5", "Delivery System Act, 2004")] := by decide +kernel
theorem instr_57_defrefs : defRefFaults instr_57 = [] := by decide +kernel

end PkLaw.Gen
