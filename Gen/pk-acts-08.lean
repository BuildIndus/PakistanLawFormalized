-- shard-weight: 37202 heavy=false
-- Generated shard pk-acts-08 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XV-1895, PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892, ACT-X-1892, ACT-V-1873, ACT-III-1893, ACT-III-1926, ACT-VIII-1890, ACT-LI-2023, ORD-LXXVII-2002, ORD-XXXVII-1960, ACT-XIV-1879, ACT-XVII-2024, ACT-XXIV-2018, ORD-LXII-2002, ACT-XII-1997, ACT-LXVIII-1973, ORD-LIII-2002, ACT-XV-1916, ACT-XXX-1930, ACT-XII-1928, ACT-VII-2017, ACT-XXVIII-1946, ACT-XIX-1946, ACT-XV-1856, ACT-XVIII-1937, ACT-XXV-2018, ACT-XXXI-2021, ACT-I-2006, ACT-LXV-1973, ACT-XVIII-2021, ORD-XLII-2001, ACT-XXXV-2020, PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020, ACT-XXXIII-1920, ACT-XI-2005, ORD-VII-1984, ACT-III-1967, ACT-XXXIX-1950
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

-- ACT-XV-1895: Government Grants Act, 1895
def instr_296_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_296_defs : List String :=
  []
def instr_296_internalRefs : List (String × String × Nat) :=
  []
def instr_296_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 875), ("body:2", "ACT-IV-1882", 875)]
def instr_296_defRefs : List (String × String × Nat) :=
  []
def instr_296 : Instr :=
  { code := "ACT-XV-1895",
    title := "Government Grants Act, 1895",
    year := 1895,
    sections := instr_296_sections,
    defs := instr_296_defs,
    internalRefs := instr_296_internalRefs,
    externalRefs := instr_296_externalRefs,
    defRefs := instr_296_defRefs }
theorem instr_296_internal : internalFaults instr_296 = [] := by decide +kernel
theorem instr_296_omitted : omittedRefFaults instr_296 = [] := by decide +kernel
theorem instr_296_external : externalFaults statuteIndex instr_296 = [] := by decide +kernel
theorem instr_296_defrefs : defRefFaults instr_296 = [] := by decide +kernel

-- PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892: Government Management of Private Estates Act, 1892
def instr_297_sections : List Section :=
  []
def instr_297_defs : List String :=
  []
def instr_297_internalRefs : List (String × String × Nat) :=
  []
def instr_297_externalRefs : List (String × String × Nat) :=
  []
def instr_297_defRefs : List (String × String × Nat) :=
  []
def instr_297 : Instr :=
  { code := "PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892",
    title := "Government Management of Private Estates Act, 1892",
    year := 1892,
    sections := instr_297_sections,
    defs := instr_297_defs,
    internalRefs := instr_297_internalRefs,
    externalRefs := instr_297_externalRefs,
    defRefs := instr_297_defRefs }
theorem instr_297_internal : internalFaults instr_297 = [] := by decide +kernel
theorem instr_297_omitted : omittedRefFaults instr_297 = [] := by decide +kernel
theorem instr_297_external : externalFaults statuteIndex instr_297 = [] := by decide +kernel
theorem instr_297_defrefs : defRefFaults instr_297 = [] := by decide +kernel

-- ACT-X-1892: Government Management of Private Estates Act, 1892
def instr_298_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:immoveable property", "def:gross income", "def:private estates under Government management"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_298_defs : List String :=
  ["immoveable property", "gross income", "private estates under Government management"]
def instr_298_internalRefs : List (String × String × Nat) :=
  []
def instr_298_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:9", "Repealing and Amending Act, 1914", 962)]
def instr_298_defRefs : List (String × String × Nat) :=
  []
def instr_298 : Instr :=
  { code := "ACT-X-1892",
    title := "Government Management of Private Estates Act, 1892",
    year := 1892,
    sections := instr_298_sections,
    defs := instr_298_defs,
    internalRefs := instr_298_internalRefs,
    externalRefs := instr_298_externalRefs,
    defRefs := instr_298_defRefs }
theorem instr_298_internal : internalFaults instr_298 = [] := by decide +kernel
theorem instr_298_omitted : omittedRefFaults instr_298 = [] := by decide +kernel
theorem instr_298_external : externalFaults statuteIndex instr_298 = [("body:9", "Repealing and Amending Act, 1914")] := by decide +kernel
theorem instr_298_defrefs : defRefFaults instr_298 = [] := by decide +kernel

-- ACT-V-1873: Government Savings Banks Act, 1873
def instr_299_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:depositor", "def:deposit", "def:Secretary", "def:minor"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_299_defs : List String :=
  ["depositor", "deposit", "Secretary", "minor"]
def instr_299_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3), ("body:6", "4", 3), ("body:7", "4", 3), ("body:14", "8", 7), ("body:14", "10", 9), ("body:14", "12", 11), ("body:14", "13", 12), ("body:14", "8", 7), ("body:14", "10", 9), ("body:14", "12", 11), ("body:14", "13", 12)]
def instr_299_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1875", 439), ("body:4", "ACT-XXXIX-1925", 838), ("body:7", "ACT-XLV-1860", 652), ("body:8", "ACT-VII-1870", 145), ("body:13", "ACT-XXXIX-1925", 838)]
def instr_299_defRefs : List (String × String × Nat) :=
  []
def instr_299 : Instr :=
  { code := "ACT-V-1873",
    title := "Government Savings Banks Act, 1873",
    year := 1873,
    sections := instr_299_sections,
    defs := instr_299_defs,
    internalRefs := instr_299_internalRefs,
    externalRefs := instr_299_externalRefs,
    defRefs := instr_299_defRefs }
theorem instr_299_internal : internalFaults instr_299 = [] := by decide +kernel
theorem instr_299_omitted : omittedRefFaults instr_299 = [] := by decide +kernel
theorem instr_299_external : externalFaults statuteIndex instr_299 = [] := by decide +kernel
theorem instr_299_defrefs : defRefFaults instr_299 = [] := by decide +kernel

-- ACT-III-1893: Government Tenants (North-West Frontier) Act, 1893
def instr_300_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Deputy Commissioner"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_300_defs : List String :=
  ["Deputy Commissioner"]
def instr_300_internalRefs : List (String × String × Nat) :=
  []
def instr_300_externalRefs : List (String × String × Nat) :=
  [("body:7", "Punjab Tenancy Act, 1887", 962), ("body:7", "Hazara Tenancy Regulation, 1887", 962)]
def instr_300_defRefs : List (String × String × Nat) :=
  []
def instr_300 : Instr :=
  { code := "ACT-III-1893",
    title := "Government Tenants (North-West Frontier) Act, 1893",
    year := 1893,
    sections := instr_300_sections,
    defs := instr_300_defs,
    internalRefs := instr_300_internalRefs,
    externalRefs := instr_300_externalRefs,
    defRefs := instr_300_defRefs }
theorem instr_300_internal : internalFaults instr_300 = [] := by decide +kernel
theorem instr_300_omitted : omittedRefFaults instr_300 = [] := by decide +kernel
theorem instr_300_external : externalFaults statuteIndex instr_300 = [("body:7", "Punjab Tenancy Act, 1887"), ("body:7", "Hazara Tenancy Regulation, 1887")] := by decide +kernel
theorem instr_300_defrefs : defRefFaults instr_300 = [] := by decide +kernel

-- ACT-III-1926: Government Trading Taxation Act, 1926
def instr_301_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_301_defs : List String :=
  []
def instr_301_internalRefs : List (String × String × Nat) :=
  []
def instr_301_externalRefs : List (String × String × Nat) :=
  [("body:2", "Income Tax Ordinance, 1979", 962)]
def instr_301_defRefs : List (String × String × Nat) :=
  []
def instr_301 : Instr :=
  { code := "ACT-III-1926",
    title := "Government Trading Taxation Act, 1926",
    year := 1926,
    sections := instr_301_sections,
    defs := instr_301_defs,
    internalRefs := instr_301_internalRefs,
    externalRefs := instr_301_externalRefs,
    defRefs := instr_301_defRefs }
theorem instr_301_internal : internalFaults instr_301 = [] := by decide +kernel
theorem instr_301_omitted : omittedRefFaults instr_301 = [] := by decide +kernel
theorem instr_301_external : externalFaults statuteIndex instr_301 = [("body:2", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_301_defrefs : defRefFaults instr_301 = [] := by decide +kernel

-- ACT-VIII-1890: Guardians and Wards Act, 1890
def instr_302_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(6)", "ss:(8)", "def:minor", "def:guardian", "def:ward", "def:the Court", "def:Collector", "def:prescribed"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(h)", "scl:(i)", "cl:(j)", "prov"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := true, subs := [] },
   { ctx := "body", label := "53", omitted := true, subs := [] }]
def instr_302_defs : List String :=
  ["minor", "guardian", "ward", "the Court", "Collector", "prescribed"]
def instr_302_internalRefs : List (String × String × Nat) :=
  [("body:4", "4A", 4), ("body:11", "10", 10), ("body:30", "28", 28), ("body:30", "29", 29), ("body:31", "29", 29), ("body:31", "29", 29), ("body:31", "29", 29), ("body:34A", "34", 34), ("body:44", "26", 26), ("body:45", "12", 12), ("body:45", "25", 25), ("body:45", "34", 34), ("body:45", "41", 42), ("body:47", "7", 7), ("body:47", "9", 9), ("body:47", "25", 25), ("body:47", "26", 26), ("body:47", "28", 28), ("body:47", "29", 29), ("body:47", "32", 32), ("body:47", "39", 40), ("body:47", "40", 41), ("body:47", "43", 44), ("body:47", "44", 45), ("body:47", "45", 46), ("body:50", "28", 28), ("body:50", "29", 29), ("body:50", "34", 34), ("body:50", "34A", 35)]
def instr_302_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IX-1875", 439), ("body:4", "ACT-V-1908", 108), ("body:10", "ACT-V-1908", 108), ("body:11", "ACT-V-1908", 108), ("body:25", "ACT-V-1898", 109), ("body:43", "ACT-V-1908", 108), ("body:46", "ACT-V-1908", 108), ("body:48", "ACT-V-1908", 108)]
def instr_302_defRefs : List (String × String × Nat) :=
  []
def instr_302 : Instr :=
  { code := "ACT-VIII-1890",
    title := "Guardians and Wards Act, 1890",
    year := 1890,
    sections := instr_302_sections,
    defs := instr_302_defs,
    internalRefs := instr_302_internalRefs,
    externalRefs := instr_302_externalRefs,
    defRefs := instr_302_defRefs }
theorem instr_302_internal : internalFaults instr_302 = [] := by decide +kernel
theorem instr_302_omitted : omittedRefFaults instr_302 = [] := by decide +kernel
theorem instr_302_external : externalFaults statuteIndex instr_302 = [] := by decide +kernel
theorem instr_302_defrefs : defRefFaults instr_302 = [] := by decide +kernel

-- ACT-LI-2023: Gun and Country Club Act, 2023
def instr_303_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Administrator", "def:Club", "def:Division concerned", "def:Management Committee", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)"] }]
def instr_303_defs : List String :=
  ["Administrator", "Club", "Division concerned", "Management Committee", "Prescribed"]
def instr_303_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "7", 6)]
def instr_303_externalRefs : List (String × String × Nat) :=
  [("body:9", "the Constitution", 962), ("body:10", "the Constitution", 962)]
def instr_303_defRefs : List (String × String × Nat) :=
  []
def instr_303 : Instr :=
  { code := "ACT-LI-2023",
    title := "Gun and Country Club Act, 2023",
    year := 2023,
    sections := instr_303_sections,
    defs := instr_303_defs,
    internalRefs := instr_303_internalRefs,
    externalRefs := instr_303_externalRefs,
    defRefs := instr_303_defRefs }
theorem instr_303_internal : internalFaults instr_303 = [] := by decide +kernel
theorem instr_303_omitted : omittedRefFaults instr_303 = [] := by decide +kernel
theorem instr_303_external : externalFaults statuteIndex instr_303 = [("body:9", "the Constitution"), ("body:10", "the Constitution")] := by decide +kernel
theorem instr_303_defrefs : defRefFaults instr_303 = [] := by decide +kernel

-- ORD-LXXVII-2002: Gwadar Port Authority Ordinance, 2002
def instr_304_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Agency", "def:Authority", "def:Building", "def:Board", "def:CDWP", "def:Chairman", "def:ECNEC", "def:division concerned", "def:Land Acquisition Collector", "def:goods", "def:high-water mark", "def:land", "def:local body", "def:market value", "def:member", "def:port area", "def:regulations", "def:rules", "def:scheme"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(3)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] }]
def instr_304_defs : List String :=
  ["Agency", "Authority", "Building", "Board", "CDWP", "Chairman", "ECNEC", "division concerned", "Land Acquisition Collector", "goods", "high-water mark", "land", "local body", "market value", "member", "port area", "regulations", "rules", "scheme"]
def instr_304_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "6", 5), ("body:12", "11", 10), ("body:13", "11", 10), ("body:14", "13", 12), ("body:19", "15", 14), ("body:20", "19", 18), ("body:23", "15", 14), ("body:23", "16", 15), ("body:23", "17", 16), ("body:23", "18", 17), ("body:23", "19", 18), ("body:23", "20", 19), ("body:23", "21", 20), ("body:23", "22", 21), ("body:25", "26", 25), ("body:30", "11", 10), ("body:36", "35", 34), ("body:38", "37", 36), ("body:39", "35", 34), ("body:40", "39", 38), ("body:41", "42", 41), ("body:41", "43", 42), ("body:44", "40", 39), ("body:45", "39", 38), ("body:49", "48", 47), ("body:49", "48", 47), ("body:52", "51", 50), ("body:63", "25", 24)]
def instr_304_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XV-1908", 695), ("body:24", "ACT-XV-1908", 695), ("body:25", "ACT-XV-1908", 695), ("body:49", "ACT-V-1908", 108), ("body:49", "ACT-V-1898", 109), ("body:49", "ACT-XLV-1860", 652), ("body:51", "ACT-LXXI-1973", 102), ("body:54", "ACT-XLV-1860", 652), ("body:57", "Industrial Relations Ordinance, 1969", 962), ("body:57", "Industrial Relations Ordinance, 1969", 962), ("body:58", "ACT-XV-1908", 695), ("body:60", "ORD-X-1961", 87), ("body:62", "ACT-XLV-1860", 652), ("body:75", "ACT-XV-1908", 695), ("body:75", "ACT-XV-1908", 695), ("body:75", "ACT-XV-1908", 695)]
def instr_304_defRefs : List (String × String × Nat) :=
  []
def instr_304 : Instr :=
  { code := "ORD-LXXVII-2002",
    title := "Gwadar Port Authority Ordinance, 2002",
    year := 2002,
    sections := instr_304_sections,
    defs := instr_304_defs,
    internalRefs := instr_304_internalRefs,
    externalRefs := instr_304_externalRefs,
    defRefs := instr_304_defRefs }
theorem instr_304_internal : internalFaults instr_304 = [] := by decide +kernel
theorem instr_304_omitted : omittedRefFaults instr_304 = [] := by decide +kernel
theorem instr_304_external : externalFaults statuteIndex instr_304 = [("body:57", "Industrial Relations Ordinance, 1969"), ("body:57", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_304_defrefs : defRefFaults instr_304 = [] := by decide +kernel

-- ORD-XXXVII-1960: Gwadur (Application of Central Laws) Ordinance, 1960
def instr_305_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_305_defs : List String :=
  []
def instr_305_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_305_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-X-1897", 287)]
def instr_305_defRefs : List (String × String × Nat) :=
  []
def instr_305 : Instr :=
  { code := "ORD-XXXVII-1960",
    title := "Gwadur (Application of Central Laws) Ordinance, 1960",
    year := 1960,
    sections := instr_305_sections,
    defs := instr_305_defs,
    internalRefs := instr_305_internalRefs,
    externalRefs := instr_305_externalRefs,
    defRefs := instr_305_defRefs }
theorem instr_305_internal : internalFaults instr_305 = [] := by decide +kernel
theorem instr_305_omitted : omittedRefFaults instr_305 = [] := by decide +kernel
theorem instr_305_external : externalFaults statuteIndex instr_305 = [] := by decide +kernel
theorem instr_305_defrefs : defRefFaults instr_305 = [] := by decide +kernel

-- ACT-XIV-1879: Hackney-carriage Act, 1879
def instr_306_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:hackney-carriage", "def:committee"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_306_defs : List String :=
  ["hackney-carriage", "committee"]
def instr_306_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:6", "3", 2), ("body:10", "9", 8)]
def instr_306_externalRefs : List (String × String × Nat) :=
  []
def instr_306_defRefs : List (String × String × Nat) :=
  []
def instr_306 : Instr :=
  { code := "ACT-XIV-1879",
    title := "Hackney-carriage Act, 1879",
    year := 1879,
    sections := instr_306_sections,
    defs := instr_306_defs,
    internalRefs := instr_306_internalRefs,
    externalRefs := instr_306_externalRefs,
    defRefs := instr_306_defRefs }
theorem instr_306_internal : internalFaults instr_306 = [] := by decide +kernel
theorem instr_306_omitted : omittedRefFaults instr_306 = [] := by decide +kernel
theorem instr_306_external : externalFaults statuteIndex instr_306 = [] := by decide +kernel
theorem instr_306_defrefs : defRefFaults instr_306 = [] := by decide +kernel

-- ACT-XVII-2024: Hajj and Umrah (Regulation) Act, 2024
def instr_307_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:affectee", "def:appellate committee", "def:blacklisting", "def:company", "def:compensation", "def:competent authority", "def:complaint", "def:CDCs", "def:decision", "def:defaulter", "def:division concerned", "def:donations", "def:dues", "def:fee", "def:fund", "def:grants", "def:HGO", "def:Hajj package", "def:licence", "def:service provider", "def:Prescribed", "def:record", "def:regulations", "def:rules", "def:SPA", "def:UGO"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_307_defs : List String :=
  ["affectee", "appellate committee", "blacklisting", "company", "compensation", "competent authority", "complaint", "CDCs", "decision", "defaulter", "division concerned", "donations", "dues", "fee", "fund", "grants", "HGO", "Hajj package", "licence", "service provider", "Prescribed", "record", "regulations", "rules", "SPA", "UGO"]
def instr_307_internalRefs : List (String × String × Nat) :=
  []
def instr_307_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:23", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_307_defRefs : List (String × String × Nat) :=
  []
def instr_307 : Instr :=
  { code := "ACT-XVII-2024",
    title := "Hajj and Umrah (Regulation) Act, 2024",
    year := 2024,
    sections := instr_307_sections,
    defs := instr_307_defs,
    internalRefs := instr_307_internalRefs,
    externalRefs := instr_307_externalRefs,
    defRefs := instr_307_defRefs }
theorem instr_307_internal : internalFaults instr_307 = [] := by decide +kernel
theorem instr_307_omitted : omittedRefFaults instr_307 = [] := by decide +kernel
theorem instr_307_external : externalFaults statuteIndex instr_307 = [("body:23", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_307_defrefs : defRefFaults instr_307 = [] := by decide +kernel

-- ACT-XXIV-2018: Health Services Academy (Restructuring) Act, 2018
def instr_308_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:academic council", "def:Academy", "def:affiliate college", "def:Authority", "def:Chancel or", "def:college", "def:Dean", "def:department", "def:director", "def:faculty", "def:Government", "def:HSA", "def:HSA teacher", "def:prescribed", "def:principal", "def:Pro-Chancellor", "def:Rector", "def:representation committees", "def:review panel", "def:search committee", "def:Senate", "def:rules", "def:Syndicate", "def:teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "cl:(c)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(e)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_308_defs : List String :=
  ["academic council", "Academy", "affiliate college", "Authority", "Chancel or", "college", "Dean", "department", "director", "faculty", "Government", "HSA", "HSA teacher", "prescribed", "principal", "Pro-Chancellor", "Rector", "representation committees", "review panel", "search committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_308_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:2", "25", 24), ("body:2", "8", 7), ("body:3", "7", 6), ("body:8", "20", 19), ("body:9", "8", 7), ("body:18", "25", 24), ("body:19", "27", 26), ("body:19", "28", 27), ("body:21", "25", 24), ("body:23", "25", 24), ("body:25", "18", 17), ("body:25", "21", 20), ("body:25", "23", 22), ("body:28", "6", 5), ("body:40", "27", 26), ("body:40", "28", 27)]
def instr_308_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXII-2002", 308), ("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LXII-2002", 308), ("body:3", "ORD-LIII-2002", 311), ("body:22", "Trusts Act, 1882", 962), ("body:35", "ACT-XIX-1925", 734), ("body:41", "ORD-LXII-2002", 308)]
def instr_308_defRefs : List (String × String × Nat) :=
  []
def instr_308 : Instr :=
  { code := "ACT-XXIV-2018",
    title := "Health Services Academy (Restructuring) Act, 2018",
    year := 2018,
    sections := instr_308_sections,
    defs := instr_308_defs,
    internalRefs := instr_308_internalRefs,
    externalRefs := instr_308_externalRefs,
    defRefs := instr_308_defRefs }
theorem instr_308_internal : internalFaults instr_308 = [] := by decide +kernel
theorem instr_308_omitted : omittedRefFaults instr_308 = [] := by decide +kernel
theorem instr_308_external : externalFaults statuteIndex instr_308 = [("body:22", "Trusts Act, 1882")] := by decide +kernel
theorem instr_308_defrefs : defRefFaults instr_308 = [] := by decide +kernel

-- ORD-LXII-2002: Health Services Academy Ordinance, 2002
def instr_309_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Academy", "def:Board", "def:Committee", "def:Council", "def:Executive Director", "def:regulations", "def:Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_309_defs : List String :=
  ["Academy", "Board", "Committee", "Council", "Executive Director", "regulations", "Teacher"]
def instr_309_internalRefs : List (String × String × Nat) :=
  []
def instr_309_externalRefs : List (String × String × Nat) :=
  []
def instr_309_defRefs : List (String × String × Nat) :=
  []
def instr_309 : Instr :=
  { code := "ORD-LXII-2002",
    title := "Health Services Academy Ordinance, 2002",
    year := 2002,
    sections := instr_309_sections,
    defs := instr_309_defs,
    internalRefs := instr_309_internalRefs,
    externalRefs := instr_309_externalRefs,
    defRefs := instr_309_defRefs }
theorem instr_309_internal : internalFaults instr_309 = [] := by decide +kernel
theorem instr_309_omitted : omittedRefFaults instr_309 = [] := by decide +kernel
theorem instr_309_external : externalFaults statuteIndex instr_309 = [] := by decide +kernel
theorem instr_309_defrefs : defRefFaults instr_309 = [] := by decide +kernel

-- ACT-XII-1997: Heavy Industries Taxila Board Act (HIT), 1997
def instr_310_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "def:Board", "def:Chairman", "def:factories", "def:Heavy Industries", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_310_defs : List String :=
  ["Board", "Chairman", "factories", "Heavy Industries", "member"]
def instr_310_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_310_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XIX-2017", 113)]
def instr_310_defRefs : List (String × String × Nat) :=
  []
def instr_310 : Instr :=
  { code := "ACT-XII-1997",
    title := "Heavy Industries Taxila Board Act (HIT), 1997",
    year := 1997,
    sections := instr_310_sections,
    defs := instr_310_defs,
    internalRefs := instr_310_internalRefs,
    externalRefs := instr_310_externalRefs,
    defRefs := instr_310_defRefs }
theorem instr_310_internal : internalFaults instr_310 = [] := by decide +kernel
theorem instr_310_omitted : omittedRefFaults instr_310 = [] := by decide +kernel
theorem instr_310_external : externalFaults statuteIndex instr_310 = [] := by decide +kernel
theorem instr_310_defrefs : defRefFaults instr_310 = [] := by decide +kernel

-- ACT-LXVIII-1973: High Treason (Punishment) Act, 1973
def instr_311_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_311_defs : List String :=
  []
def instr_311_internalRefs : List (String × String × Nat) :=
  []
def instr_311_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_311_defRefs : List (String × String × Nat) :=
  []
def instr_311 : Instr :=
  { code := "ACT-LXVIII-1973",
    title := "High Treason (Punishment) Act, 1973",
    year := 1973,
    sections := instr_311_sections,
    defs := instr_311_defs,
    internalRefs := instr_311_internalRefs,
    externalRefs := instr_311_externalRefs,
    defRefs := instr_311_defRefs }
theorem instr_311_internal : internalFaults instr_311 = [] := by decide +kernel
theorem instr_311_omitted : omittedRefFaults instr_311 = [] := by decide +kernel
theorem instr_311_external : externalFaults statuteIndex instr_311 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_311_defrefs : defRefFaults instr_311 = [] := by decide +kernel

-- ORD-LIII-2002: Higher Education Commission (HEC) Ordinance, 2002
def instr_312_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:Chairperson", "def:Commission", "def:Committee", "def:Controlling Authority", "def:degree awarding institutions", "def:governing body", "def:Higher Education", "def:Institutions", "def:Member", "def:prescribed", "def:Public Sector Institution", "def:Secretariat", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "expl", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] }]
def instr_312_defs : List String :=
  ["Chairperson", "Commission", "Committee", "Controlling Authority", "degree awarding institutions", "governing body", "Higher Education", "Institutions", "Member", "prescribed", "Public Sector Institution", "Secretariat", "University"]
def instr_312_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "13", 12), ("body:2", "3", 2), ("body:8", "6", 5), ("body:11", "6", 5)]
def instr_312_externalRefs : List (String × String × Nat) :=
  [("body:6", "Higher Education Commission (Amendment) Act, 2021", 962), ("body:6", "Higher Education Commission (Amendment) Act, 2021", 962), ("body:19", "ACT-XLV-1860", 652), ("body:22", "University Grants Commission Act, 1974", 962)]
def instr_312_defRefs : List (String × String × Nat) :=
  []
def instr_312 : Instr :=
  { code := "ORD-LIII-2002",
    title := "Higher Education Commission (HEC) Ordinance, 2002",
    year := 2002,
    sections := instr_312_sections,
    defs := instr_312_defs,
    internalRefs := instr_312_internalRefs,
    externalRefs := instr_312_externalRefs,
    defRefs := instr_312_defRefs }
theorem instr_312_internal : internalFaults instr_312 = [] := by decide +kernel
theorem instr_312_omitted : omittedRefFaults instr_312 = [] := by decide +kernel
theorem instr_312_external : externalFaults statuteIndex instr_312 = [("body:6", "Higher Education Commission (Amendment) Act, 2021"), ("body:6", "Higher Education Commission (Amendment) Act, 2021"), ("body:22", "University Grants Commission Act, 1974")] := by decide +kernel
theorem instr_312_defrefs : defRefFaults instr_312 = [] := by decide +kernel

-- ACT-XV-1916: Hindu Disposition of Property Act, 1916
def instr_313_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_313_defs : List String :=
  []
def instr_313_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_313_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IV-1882", 875), ("body:3", "ACT-XXXIX-1925", 838)]
def instr_313_defRefs : List (String × String × Nat) :=
  []
def instr_313 : Instr :=
  { code := "ACT-XV-1916",
    title := "Hindu Disposition of Property Act, 1916",
    year := 1916,
    sections := instr_313_sections,
    defs := instr_313_defs,
    internalRefs := instr_313_internalRefs,
    externalRefs := instr_313_externalRefs,
    defRefs := instr_313_defRefs }
theorem instr_313_internal : internalFaults instr_313 = [] := by decide +kernel
theorem instr_313_omitted : omittedRefFaults instr_313 = [] := by decide +kernel
theorem instr_313_external : externalFaults statuteIndex instr_313 = [] := by decide +kernel
theorem instr_313_defrefs : defRefFaults instr_313 = [] := by decide +kernel

-- ACT-XXX-1930: Hindu Gains of Learning Act, 1930
def instr_314_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:acquirer", "def:gains of learning", "def:learning"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_314_defs : List String :=
  ["acquirer", "gains of learning", "learning"]
def instr_314_internalRefs : List (String × String × Nat) :=
  []
def instr_314_externalRefs : List (String × String × Nat) :=
  []
def instr_314_defRefs : List (String × String × Nat) :=
  []
def instr_314 : Instr :=
  { code := "ACT-XXX-1930",
    title := "Hindu Gains of Learning Act, 1930",
    year := 1930,
    sections := instr_314_sections,
    defs := instr_314_defs,
    internalRefs := instr_314_internalRefs,
    externalRefs := instr_314_externalRefs,
    defRefs := instr_314_defRefs }
theorem instr_314_internal : internalFaults instr_314 = [] := by decide +kernel
theorem instr_314_omitted : omittedRefFaults instr_314 = [] := by decide +kernel
theorem instr_314_external : externalFaults statuteIndex instr_314 = [] := by decide +kernel
theorem instr_314_defrefs : defRefFaults instr_314 = [] := by decide +kernel

-- ACT-XII-1928: Hindu Inheritance (Removal of Disabilities) Act, 1928
def instr_315_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_315_defs : List String :=
  []
def instr_315_internalRefs : List (String × String × Nat) :=
  []
def instr_315_externalRefs : List (String × String × Nat) :=
  []
def instr_315_defRefs : List (String × String × Nat) :=
  []
def instr_315 : Instr :=
  { code := "ACT-XII-1928",
    title := "Hindu Inheritance (Removal of Disabilities) Act, 1928",
    year := 1928,
    sections := instr_315_sections,
    defs := instr_315_defs,
    internalRefs := instr_315_internalRefs,
    externalRefs := instr_315_externalRefs,
    defRefs := instr_315_defRefs }
theorem instr_315_internal : internalFaults instr_315 = [] := by decide +kernel
theorem instr_315_omitted : omittedRefFaults instr_315 = [] := by decide +kernel
theorem instr_315_external : externalFaults statuteIndex instr_315 = [] := by decide +kernel
theorem instr_315_defrefs : defRefFaults instr_315 = [] := by decide +kernel

-- ACT-VII-2017: Hindu Marriage Act, 2017
def instr_316_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Court", "def:customary rites", "def:degrees of prohibited relationship", "def:Government", "def:Hindu marriage", "def:marriage register", "def:marriage registrar", "def:prescribed", "def:shaadiparat"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "expl", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(b)", "ss:(2)", "prov", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_316_defs : List String :=
  ["Court", "customary rites", "degrees of prohibited relationship", "Government", "Hindu marriage", "marriage register", "marriage registrar", "prescribed", "shaadiparat"]
def instr_316_internalRefs : List (String × String × Nat) :=
  [("body:9", "12", 11), ("body:10", "4", 3), ("body:11", "4", 3), ("body:14", "12", 11), ("body:18", "10", 9), ("body:18", "11", 10), ("body:22", "10", 9), ("body:22", "14", 13), ("body:25", "7", 6)]
def instr_316_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Family Courts Act, 1964", 962), ("body:20", "Pakistan Panel Code, 1860", 962), ("body:22", "West Pakistan Family Courts Act, 1964", 962), ("body:24", "ACT-V-1898", 109)]
def instr_316_defRefs : List (String × String × Nat) :=
  []
def instr_316 : Instr :=
  { code := "ACT-VII-2017",
    title := "Hindu Marriage Act, 2017",
    year := 2017,
    sections := instr_316_sections,
    defs := instr_316_defs,
    internalRefs := instr_316_internalRefs,
    externalRefs := instr_316_externalRefs,
    defRefs := instr_316_defRefs }
theorem instr_316_internal : internalFaults instr_316 = [] := by decide +kernel
theorem instr_316_omitted : omittedRefFaults instr_316 = [] := by decide +kernel
theorem instr_316_external : externalFaults statuteIndex instr_316 = [("body:2", "West Pakistan Family Courts Act, 1964"), ("body:20", "Pakistan Panel Code, 1860"), ("body:22", "West Pakistan Family Courts Act, 1964")] := by decide +kernel
theorem instr_316_defrefs : defRefFaults instr_316 = [] := by decide +kernel

-- ACT-XXVIII-1946: Hindu Marriage Disabilities Removal Act, 1946
def instr_317_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_317_defs : List String :=
  []
def instr_317_internalRefs : List (String × String × Nat) :=
  []
def instr_317_externalRefs : List (String × String × Nat) :=
  []
def instr_317_defRefs : List (String × String × Nat) :=
  []
def instr_317 : Instr :=
  { code := "ACT-XXVIII-1946",
    title := "Hindu Marriage Disabilities Removal Act, 1946",
    year := 1946,
    sections := instr_317_sections,
    defs := instr_317_defs,
    internalRefs := instr_317_internalRefs,
    externalRefs := instr_317_externalRefs,
    defRefs := instr_317_defRefs }
theorem instr_317_internal : internalFaults instr_317 = [] := by decide +kernel
theorem instr_317_omitted : omittedRefFaults instr_317 = [] := by decide +kernel
theorem instr_317_external : externalFaults statuteIndex instr_317 = [] := by decide +kernel
theorem instr_317_defrefs : defRefFaults instr_317 = [] := by decide +kernel

-- ACT-XIX-1946: Hindu Married Women's Right to Separate Residence and Maintenance Act, 1946
def instr_318_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_318_defs : List String :=
  []
def instr_318_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_318_externalRefs : List (String × String × Nat) :=
  []
def instr_318_defRefs : List (String × String × Nat) :=
  []
def instr_318 : Instr :=
  { code := "ACT-XIX-1946",
    title := "Hindu Married Women's Right to Separate Residence and Maintenance Act, 1946",
    year := 1946,
    sections := instr_318_sections,
    defs := instr_318_defs,
    internalRefs := instr_318_internalRefs,
    externalRefs := instr_318_externalRefs,
    defRefs := instr_318_defRefs }
theorem instr_318_internal : internalFaults instr_318 = [] := by decide +kernel
theorem instr_318_omitted : omittedRefFaults instr_318 = [] := by decide +kernel
theorem instr_318_external : externalFaults statuteIndex instr_318 = [] := by decide +kernel
theorem instr_318_defrefs : defRefFaults instr_318 = [] := by decide +kernel

-- ACT-XV-1856: Hindu Widows´ Re-marriage Act, 1856
def instr_319_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_319_defs : List String :=
  []
def instr_319_internalRefs : List (String × String × Nat) :=
  [("body:5", "2", 1), ("body:5", "4", 3)]
def instr_319_externalRefs : List (String × String × Nat) :=
  []
def instr_319_defRefs : List (String × String × Nat) :=
  []
def instr_319 : Instr :=
  { code := "ACT-XV-1856",
    title := "Hindu Widows´ Re-marriage Act, 1856",
    year := 1856,
    sections := instr_319_sections,
    defs := instr_319_defs,
    internalRefs := instr_319_internalRefs,
    externalRefs := instr_319_externalRefs,
    defRefs := instr_319_defRefs }
theorem instr_319_internal : internalFaults instr_319 = [] := by decide +kernel
theorem instr_319_omitted : omittedRefFaults instr_319 = [] := by decide +kernel
theorem instr_319_external : externalFaults statuteIndex instr_319 = [] := by decide +kernel
theorem instr_319_defrefs : defRefFaults instr_319 = [] := by decide +kernel

-- ACT-XVIII-1937: Hindu Women s Rights to Property Act, 1937
def instr_320_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_320_defs : List String :=
  []
def instr_320_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_320_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1925", 838)]
def instr_320_defRefs : List (String × String × Nat) :=
  []
def instr_320 : Instr :=
  { code := "ACT-XVIII-1937",
    title := "Hindu Women s Rights to Property Act, 1937",
    year := 1937,
    sections := instr_320_sections,
    defs := instr_320_defs,
    internalRefs := instr_320_internalRefs,
    externalRefs := instr_320_externalRefs,
    defRefs := instr_320_defRefs }
theorem instr_320_internal : internalFaults instr_320 = [] := by decide +kernel
theorem instr_320_omitted : omittedRefFaults instr_320 = [] := by decide +kernel
theorem instr_320_external : externalFaults statuteIndex instr_320 = [] := by decide +kernel
theorem instr_320_defrefs : defRefFaults instr_320 = [] := by decide +kernel

-- ACT-XXV-2018: House Building Finance Corporation (Repeal) Act, 2018 (Act No_XXV of 2018)
def instr_321_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_321_defs : List String :=
  []
def instr_321_internalRefs : List (String × String × Nat) :=
  []
def instr_321_externalRefs : List (String × String × Nat) :=
  [("body:2", "House Building Finance Corporation (Repeal) Act, 1952", 962)]
def instr_321_defRefs : List (String × String × Nat) :=
  []
def instr_321 : Instr :=
  { code := "ACT-XXV-2018",
    title := "House Building Finance Corporation (Repeal) Act, 2018 (Act No_XXV of 2018)",
    year := 2018,
    sections := instr_321_sections,
    defs := instr_321_defs,
    internalRefs := instr_321_internalRefs,
    externalRefs := instr_321_externalRefs,
    defRefs := instr_321_defRefs }
theorem instr_321_internal : internalFaults instr_321 = [] := by decide +kernel
theorem instr_321_omitted : omittedRefFaults instr_321 = [] := by decide +kernel
theorem instr_321_external : externalFaults statuteIndex instr_321 = [("body:2", "House Building Finance Corporation (Repeal) Act, 1952")] := by decide +kernel
theorem instr_321_defrefs : defRefFaults instr_321 = [] := by decide +kernel

-- ACT-XXXI-2021: Hyderabad Institute for Technology and Management Sciences Act, 2021
def instr_322_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "def:Academic Council", "def:Authority", "def:Board", "def:Chamber", "def:Chancellor", "def:Commission", "def:Dean", "def:Department", "def:Director", "def:employees", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:quality assurance", "def:Rector", "def:Review Committee", "def:Schedule", "def:Search Committee", "def:Rules", "def:Teachers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(f)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_322_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chamber", "Chancellor", "Commission", "Dean", "Department", "Director", "employees", "Faculty", "Government", "Institute", "prescribed", "quality assurance", "Rector", "Review Committee", "Schedule", "Search Committee", "Rules", "Teachers"]
def instr_322_internalRefs : List (String × String × Nat) :=
  [("body:2", "19", 18), ("body:2", "8", 7), ("body:2", "13", 12), ("body:8", "19", 18), ("body:8", "13", 12), ("body:8", "20", 19), ("body:9", "8", 7), ("body:17", "2", 1), ("body:17", "7", 6), ("body:17", "21", 20), ("body:25", "6", 5), ("body:37", "24", 23), ("body:37", "25", 24), ("body:37", "19", 18)]
def instr_322_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:31", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:32", "ACT-XIX-1925", 734)]
def instr_322_defRefs : List (String × String × Nat) :=
  []
def instr_322 : Instr :=
  { code := "ACT-XXXI-2021",
    title := "Hyderabad Institute for Technology and Management Sciences Act, 2021",
    year := 2021,
    sections := instr_322_sections,
    defs := instr_322_defs,
    internalRefs := instr_322_internalRefs,
    externalRefs := instr_322_externalRefs,
    defRefs := instr_322_defRefs }
theorem instr_322_internal : internalFaults instr_322 = [] := by decide +kernel
theorem instr_322_omitted : omittedRefFaults instr_322 = [] := by decide +kernel
theorem instr_322_external : externalFaults statuteIndex instr_322 = [("body:31", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_322_defrefs : defRefFaults instr_322 = [] := by decide +kernel

-- ACT-I-2006: Hydrocarbon Development Institute of Pakistan Act,2006
def instr_323_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Board of Governors", "def:Chairman", "def:Director-General", "def:former Institute", "def:Institute", "def:prescribed", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_323_defs : List String :=
  ["Board of Governors", "Chairman", "Director-General", "former Institute", "Institute", "prescribed", "regulations", "rules"]
def instr_323_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:3", "20", 19), ("body:10", "9", 8), ("body:10", "9", 8)]
def instr_323_externalRefs : List (String × String × Nat) :=
  [("body:17", "Industrial Relations Ordinance, 2002", 962), ("body:21", "ACT-LXX-1973", 805)]
def instr_323_defRefs : List (String × String × Nat) :=
  []
def instr_323 : Instr :=
  { code := "ACT-I-2006",
    title := "Hydrocarbon Development Institute of Pakistan Act,2006",
    year := 2006,
    sections := instr_323_sections,
    defs := instr_323_defs,
    internalRefs := instr_323_internalRefs,
    externalRefs := instr_323_externalRefs,
    defRefs := instr_323_defRefs }
theorem instr_323_internal : internalFaults instr_323 = [] := by decide +kernel
theorem instr_323_omitted : omittedRefFaults instr_323 = [] := by decide +kernel
theorem instr_323_external : externalFaults statuteIndex instr_323 = [("body:17", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_323_defrefs : defRefFaults instr_323 = [] := by decide +kernel

-- ACT-LXV-1973: Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973
def instr_324_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:bank rate", "def:Board", "def:corporation", "def:creditor", "def:debtor", "def:establishment", "def:industry", "def:managed establishment", "def:shareholder", "def:person"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := true, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Break-up Value", "def:Market Value", "def:Net Worth Value", "def:Times Value", "def:Net Profits"] }]
def instr_324_defs : List String :=
  ["bank rate", "Board", "corporation", "creditor", "debtor", "establishment", "industry", "managed establishment", "shareholder", "person", "Break-up Value", "Market Value", "Net Worth Value", "Times Value", "Net Profits"]
def instr_324_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 8), ("body:2", "13", 14), ("body:2", "6", 6), ("body:5", "31", 32), ("body:5A", "5", 4), ("body:6", "5", 4), ("body:6A", "5", 4), ("body:6A", "13", 14), ("body:6A", "6", 6), ("body:12", "9", 10), ("body:13", "5", 4), ("body:13", "5", 4), ("body:14", "5", 4), ("body:15", "26", 27), ("body:22", "13", 14), ("body:22", "13", 14), ("body:23", "13", 14), ("body:23", "20", 21), ("body:24", "13", 14), ("body:25", "13", 14), ("body:25", "22", 23), ("body:25", "13", 14), ("body:29", "17", 18), ("body:29", "24", 25), ("body:32", "25", 26)]
def instr_324_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 833), ("body:2", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:4", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("body:6A", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:30", "Companies Act, 1913", 962), ("sch1:4", "Companies Act, 1913", 962)]
def instr_324_defRefs : List (String × String × Nat) :=
  []
def instr_324 : Instr :=
  { code := "ACT-LXV-1973",
    title := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973",
    year := 1973,
    sections := instr_324_sections,
    defs := instr_324_defs,
    internalRefs := instr_324_internalRefs,
    externalRefs := instr_324_externalRefs,
    defRefs := instr_324_defRefs }
theorem instr_324_internal : internalFaults instr_324 = [] := by decide +kernel
theorem instr_324_omitted : omittedRefFaults instr_324 = [] := by decide +kernel
theorem instr_324_external : externalFaults statuteIndex instr_324 = [("body:2", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:4", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("body:6A", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:30", "Companies Act, 1913"), ("sch1:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_324_defrefs : defRefFaults instr_324 = [] := by decide +kernel

-- ACT-XVIII-2021: Ibadat International University, Islamabad Act, 2021
def instr_325_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Academic Council", "def:Authority", "def:Advisor", "def:Board of Directors", "def:Board of Governors", "def:Chairman", "def:Chairperson", "def:College", "def:Commission", "def:Controller", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Officer", "def:Prescribed", "def:Patron", "def:Pro-Rector", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Rector", "def:Registrar", "def:Schedule", "def:Search Committee", "def:Rules", "def:Sponsoring Body", "def:Teachers", "def:University", "def:University Teacher", "def:Vice Chairman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] }]
def instr_325_defs : List String :=
  ["Academic Council", "Authority", "Advisor", "Board of Directors", "Board of Governors", "Chairman", "Chairperson", "College", "Commission", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Officer", "Prescribed", "Patron", "Pro-Rector", "Principal", "Representation Committees", "Review Panel", "Rector", "Registrar", "Schedule", "Search Committee", "Rules", "Sponsoring Body", "Teachers", "University", "University Teacher", "Vice Chairman"]
def instr_325_internalRefs : List (String × String × Nat) :=
  [("body:2", "23", 22), ("body:2", "31", 30), ("body:2", "12", 11), ("body:2", "14", 13), ("body:3", "23", 22), ("body:11", "18", 17), ("body:25", "31", 30), ("body:26", "35", 34), ("body:26", "36", 35), ("body:28", "31", 30), ("body:30", "31", 30), ("body:32", "25", 24), ("body:32", "28", 27), ("body:32", "29", 28), ("body:36", "7", 6)]
def instr_325_externalRefs : List (String × String × Nat) :=
  [("body:2", "Liability Partnership Act, 2017", 962), ("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:29", "ACT-II-1882", 882)]
def instr_325_defRefs : List (String × String × Nat) :=
  []
def instr_325 : Instr :=
  { code := "ACT-XVIII-2021",
    title := "Ibadat International University, Islamabad Act, 2021",
    year := 2021,
    sections := instr_325_sections,
    defs := instr_325_defs,
    internalRefs := instr_325_internalRefs,
    externalRefs := instr_325_externalRefs,
    defRefs := instr_325_defRefs }
theorem instr_325_internal : internalFaults instr_325 = [] := by decide +kernel
theorem instr_325_omitted : omittedRefFaults instr_325 = [] := by decide +kernel
theorem instr_325_external : externalFaults statuteIndex instr_325 = [("body:2", "Liability Partnership Act, 2017")] := by decide +kernel
theorem instr_325_defrefs : defRefFaults instr_325 = [] := by decide +kernel

-- ORD-XLII-2001: ICT (Tax on Services) Ordinance, 2001 (Same as on the official website of FBR dated 30-06-2025)
def instr_326_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "ss:(2)", "ss:(2A)", "cl:(a)", "cl:(d)", "ss:(2B)", "ss:(3)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "ss:(4)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["expl", "cl:(a)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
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
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(2)", "ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] }]
def instr_326_defs : List String :=
  []
def instr_326_internalRefs : List (String × String × Nat) :=
  [("body:3", "4", 3), ("body:3", "13", 12), ("body:3", "13", 12), ("body:3", "3", 2)]
def instr_326_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1990", 796), ("body:3", "ACT-VII-1990", 796), ("body:3", "ACT-VII-1990", 796)]
def instr_326_defRefs : List (String × String × Nat) :=
  []
def instr_326 : Instr :=
  { code := "ORD-XLII-2001",
    title := "ICT (Tax on Services) Ordinance, 2001 (Same as on the official website of FBR dated 30-06-2025)",
    year := 2001,
    sections := instr_326_sections,
    defs := instr_326_defs,
    internalRefs := instr_326_internalRefs,
    externalRefs := instr_326_externalRefs,
    defRefs := instr_326_defRefs }
theorem instr_326_internal : internalFaults instr_326 = [] := by decide +kernel
theorem instr_326_omitted : omittedRefFaults instr_326 = [] := by decide +kernel
theorem instr_326_external : externalFaults statuteIndex instr_326 = [] := by decide +kernel
theorem instr_326_defrefs : defRefFaults instr_326 = [] := by decide +kernel

-- ACT-XXXV-2020: ICT Rights of Persons with Disability Act, 2020
def instr_327_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:Fund"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_327_defs : List String :=
  ["Fund"]
def instr_327_internalRefs : List (String × String × Nat) :=
  [("body:2", "32", 31), ("body:2", "28", 27), ("body:24", "23", 22), ("body:25", "24", 23)]
def instr_327_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:8", "ACT-XLV-1860", 652), ("body:16", "ACT-XXXIII-2017", 197), ("body:21", "ORD-XL-1981", 178), ("body:26", "ORD-XL-1981", 178), ("body:28", "ORD-XL-1981", 178), ("body:33", "ORD-XL-1981", 178), ("body:36", "ORD-XL-1981", 178)]
def instr_327_defRefs : List (String × String × Nat) :=
  []
def instr_327 : Instr :=
  { code := "ACT-XXXV-2020",
    title := "ICT Rights of Persons with Disability Act, 2020",
    year := 2020,
    sections := instr_327_sections,
    defs := instr_327_defs,
    internalRefs := instr_327_internalRefs,
    externalRefs := instr_327_externalRefs,
    defRefs := instr_327_defRefs }
theorem instr_327_internal : internalFaults instr_327 = [] := by decide +kernel
theorem instr_327_omitted : omittedRefFaults instr_327 = [] := by decide +kernel
theorem instr_327_external : externalFaults statuteIndex instr_327 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_327_defrefs : defRefFaults instr_327 = [] := by decide +kernel

-- PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020: ICT Rights of Persons with Disability Act, 2020.
def instr_328_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:Fund"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_328_defs : List String :=
  ["Fund"]
def instr_328_internalRefs : List (String × String × Nat) :=
  [("body:2", "32", 31), ("body:2", "28", 27), ("body:24", "23", 22), ("body:25", "24", 23)]
def instr_328_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:8", "ACT-XLV-1860", 652), ("body:16", "ACT-XXXIII-2017", 197), ("body:21", "ORD-XL-1981", 178), ("body:26", "ORD-XL-1981", 178), ("body:28", "ORD-XL-1981", 178), ("body:33", "ORD-XL-1981", 178), ("body:36", "ORD-XL-1981", 178)]
def instr_328_defRefs : List (String × String × Nat) :=
  []
def instr_328 : Instr :=
  { code := "PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020",
    title := "ICT Rights of Persons with Disability Act, 2020.",
    year := 2020,
    sections := instr_328_sections,
    defs := instr_328_defs,
    internalRefs := instr_328_internalRefs,
    externalRefs := instr_328_externalRefs,
    defRefs := instr_328_defRefs }
theorem instr_328_internal : internalFaults instr_328 = [] := by decide +kernel
theorem instr_328_omitted : omittedRefFaults instr_328 = [] := by decide +kernel
theorem instr_328_external : externalFaults statuteIndex instr_328 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_328_defrefs : defRefFaults instr_328 = [] := by decide +kernel

-- ACT-XXXIII-1920: identification of Prisoners Act, 1920
def instr_329_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:measurements", "def:police officer", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_329_defs : List String :=
  ["measurements", "police officer", "prescribed"]
def instr_329_internalRefs : List (String × String × Nat) :=
  [("body:8", "5", 4), ("body:8", "3", 2)]
def instr_329_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:6", "ACT-XLV-1860", 652)]
def instr_329_defRefs : List (String × String × Nat) :=
  []
def instr_329 : Instr :=
  { code := "ACT-XXXIII-1920",
    title := "identification of Prisoners Act, 1920",
    year := 1920,
    sections := instr_329_sections,
    defs := instr_329_defs,
    internalRefs := instr_329_internalRefs,
    externalRefs := instr_329_externalRefs,
    defRefs := instr_329_defRefs }
theorem instr_329_internal : internalFaults instr_329 = [] := by decide +kernel
theorem instr_329_omitted : omittedRefFaults instr_329 = [] := by decide +kernel
theorem instr_329_external : externalFaults statuteIndex instr_329 = [] := by decide +kernel
theorem instr_329_defrefs : defRefFaults instr_329 = [] := by decide +kernel

-- ACT-XI-2005: Illegal Dispossession Act, 2005
def instr_330_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Court", "def:Code", "def:occupier", "def:owner", "def:Property"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8A", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_330_defs : List String :=
  ["Court", "Code", "occupier", "owner", "Property"]
def instr_330_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "3", 2), ("body:8", "7", 6), ("body:8A", "3", 2), ("body:8A", "8", 7)]
def instr_330_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:9", "ACT-V-1898", 109)]
def instr_330_defRefs : List (String × String × Nat) :=
  []
def instr_330 : Instr :=
  { code := "ACT-XI-2005",
    title := "Illegal Dispossession Act, 2005",
    year := 2005,
    sections := instr_330_sections,
    defs := instr_330_defs,
    internalRefs := instr_330_internalRefs,
    externalRefs := instr_330_externalRefs,
    defRefs := instr_330_defRefs }
theorem instr_330_internal : internalFaults instr_330 = [] := by decide +kernel
theorem instr_330_omitted : omittedRefFaults instr_330 = [] := by decide +kernel
theorem instr_330_external : externalFaults statuteIndex instr_330 = [] := by decide +kernel
theorem instr_330_defrefs : defRefFaults instr_330 = [] := by decide +kernel

-- ORD-VII-1984: Import of Goods (Development Surcharge) Ordinance, 1984.
def instr_331_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_331_defs : List String :=
  []
def instr_331_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_331_externalRefs : List (String × String × Nat) :=
  [("body:2", "Petroleum Products (Development Surcharge) Ordinance, 1961", 962), ("body:3", "ACT-IV-1969", 150), ("body:3", "ACT-IV-1969", 150)]
def instr_331_defRefs : List (String × String × Nat) :=
  []
def instr_331 : Instr :=
  { code := "ORD-VII-1984",
    title := "Import of Goods (Development Surcharge) Ordinance, 1984.",
    year := 1984,
    sections := instr_331_sections,
    defs := instr_331_defs,
    internalRefs := instr_331_internalRefs,
    externalRefs := instr_331_externalRefs,
    defRefs := instr_331_defRefs }
theorem instr_331_internal : internalFaults instr_331 = [] := by decide +kernel
theorem instr_331_omitted : omittedRefFaults instr_331 = [] := by decide +kernel
theorem instr_331_external : externalFaults statuteIndex instr_331 = [("body:2", "Petroleum Products (Development Surcharge) Ordinance, 1961")] := by decide +kernel
theorem instr_331_defrefs : defRefFaults instr_331 = [] := by decide +kernel

-- ACT-III-1967: Import of Goods (Price Equalization Surcharge) Act, 1967
def instr_332_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "def:price equalization surcharge", "def:shipping period", "def:specified goods"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := true, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] }]
def instr_332_defs : List String :=
  ["price equalization surcharge", "shipping period", "specified goods"]
def instr_332_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 4), ("body:2", "3", 2), ("body:2", "4", 4)]
def instr_332_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1950", 332), ("body:5", "ACT-IV-1969", 150)]
def instr_332_defRefs : List (String × String × Nat) :=
  []
def instr_332 : Instr :=
  { code := "ACT-III-1967",
    title := "Import of Goods (Price Equalization Surcharge) Act, 1967",
    year := 1967,
    sections := instr_332_sections,
    defs := instr_332_defs,
    internalRefs := instr_332_internalRefs,
    externalRefs := instr_332_externalRefs,
    defRefs := instr_332_defRefs }
theorem instr_332_internal : internalFaults instr_332 = [] := by decide +kernel
theorem instr_332_omitted : omittedRefFaults instr_332 = [] := by decide +kernel
theorem instr_332_external : externalFaults statuteIndex instr_332 = [] := by decide +kernel
theorem instr_332_defrefs : defRefFaults instr_332 = [] := by decide +kernel

-- ACT-XXXIX-1950: Imports and Exports (Control) Act, 1950
def instr_333_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "def:Chief Controller", "def:Collector of Customs", "def:export"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "4B", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := true, subs := [] },
   { ctx := "body", label := "5B", omitted := true, subs := [] },
   { ctx := "body", label := "5C", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_333_defs : List String :=
  ["Chief Controller", "Collector of Customs", "export"]
def instr_333_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "5", 6)]
def instr_333_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:3", "ACT-IV-1969", 150), ("body:4", "Imports and Exports (Control) Act, 1947", 962), ("body:5", "ACT-IV-1969", 150), ("body:6", "ACT-IV-1969", 150)]
def instr_333_defRefs : List (String × String × Nat) :=
  []
def instr_333 : Instr :=
  { code := "ACT-XXXIX-1950",
    title := "Imports and Exports (Control) Act, 1950",
    year := 1950,
    sections := instr_333_sections,
    defs := instr_333_defs,
    internalRefs := instr_333_internalRefs,
    externalRefs := instr_333_externalRefs,
    defRefs := instr_333_defRefs }
theorem instr_333_internal : internalFaults instr_333 = [] := by decide +kernel
theorem instr_333_omitted : omittedRefFaults instr_333 = [] := by decide +kernel
theorem instr_333_external : externalFaults statuteIndex instr_333 = [("body:4", "Imports and Exports (Control) Act, 1947")] := by decide +kernel
theorem instr_333_defrefs : defRefFaults instr_333 = [] := by decide +kernel

end PkLaw.Gen
