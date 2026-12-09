-- shard-weight: 89671 heavy=false
-- Generated shard pk-acts-12 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-IV-1923, ACT-XIX-1941, ORD-XX-1969, ORD-XXXIX-1961, ORD-XXXI-1980, ORD-XLIII-1979, ORD-V-1942, ACT-IV-1939, ACT-VI-1942, ACT-XI-1881, ORD-VIII-1961, ACT-XLII-1923, ACT-VI-1913, ACT-XXII-2020, ACT-VII-2013, ORD-XVIII-1999, ACT-IV-2026, ACT-XVIII-1976, ACT-LIII-2023, ACT-VI-1993, ACT-VII-2018, ORD-XIX-1949, ACT-XIX-1972, ACT-XIV-2018, ACT-XXVII-2021, ORD-XXVIII-1985, ACT-V-2010, ORD-XXIX-2002, ACT-XVI-2012, ACT-XL-2025, ACT-XXXII-2017, ACT-VIII-2012, ACT-XIX-2013, ORD-VIII-2000, ACT-XIII-2011, ORD-XXXIX-1980, ACT-XXIV-2010, ORD-XX-2002, ACT-XXX-2016, ACT-VII-2025, ACT-XXXVII-2024, ACT-VIII-1994, ACT-LXI-1973, ACT-XI-1991, ORD-XL-2000, ACT-XVII-2022, ORD-I-1979, ORD-III-1979, ORD-LIV-2002, ACT-XIII-2021, ACT-III-2007, ACT-VI-2025, ORD-XXXVII-2000, ORD-VII-1965, ORD-LXXI-2002, ACT-LII-2023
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

-- ACT-IV-1923: Mines Act, 1923
def instr_470_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(jj)", "cl:(k)", "cl:(l)", "def:Inspector", "def:mine", "def:prescribed", "def:qualified medical practitioner", "def:bye-laws", "def:serious bodily injury", "def:week"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "17A", omitted := false, subs := [] },
   { ctx := "body", label := "17B", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "18A", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(1)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1A)", "ss:(1B)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "22B", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "22C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22D", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "23B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["ss:(1)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "26A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28A", omitted := false, subs := [] },
   { ctx := "body", label := "28B", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "28C", omitted := false, subs := [] },
   { ctx := "body", label := "28D", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28E", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28F", omitted := false, subs := [] },
   { ctx := "body", label := "28G", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(hh)", "scl:(i)", "scl:(ii)", "cl:(j)", "cl:(jj)", "cl:(jjj)", "cl:(k)", "cl:(kk)", "cl:(l)", "cl:(ll)", "cl:(lll)", "cl:(m)", "cl:(n)", "cl:(nn)", "cl:(o)", "cl:(oo)", "cl:(p)", "cl:(q)", "cl:(qq)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(aaa)", "cl:(b)", "cl:(bb)", "cl:(bbb)", "cl:(bbbb)", "cl:(c)", "cl:(cc)", "cl:(ccc)", "cl:(cccc)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(ff)", "cl:(fff)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "30A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "40A", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := true, subs := [] }]
def instr_470_defs : List String :=
  ["Inspector", "mine", "prescribed", "qualified medical practitioner", "bye-laws", "serious bodily injury", "week"]
def instr_470_internalRefs : List (String × String × Nat) :=
  [("body:4", "19", 22), ("body:4", "33", 56), ("body:9", "7", 6), ("body:12", "10", 10), ("body:12", "11", 11), ("body:12", "10", 10), ("body:12", "11", 11), ("body:13", "10", 10), ("body:13", "11", 11), ("body:22", "11", 11), ("body:22", "21", 25), ("body:22C", "28", 42), ("body:24", "22B", 28), ("body:24", "22C", 29), ("body:24", "23", 31), ("body:24", "23B", 33), ("body:24", "23C", 34), ("body:25", "19", 22), ("body:25", "22A", 27), ("body:25", "22B", 28), ("body:25", "22C", 29), ("body:25", "23", 31), ("body:25", "23B", 33), ("body:25", "22A", 27), ("body:25", "22B", 28), ("body:25", "22C", 29), ("body:25", "22A", 27), ("body:25", "22B", 28), ("body:25", "22C", 29), ("body:28B", "28E", 47), ("body:28F", "28B", 44), ("body:29", "20A", 24), ("body:29", "14", 14), ("body:30", "20", 23), ("body:30", "21", 25), ("body:30", "23B", 33), ("body:30", "26", 38), ("body:30", "26B", 40), ("body:30", "24", 35), ("body:30", "26A", 39), ("body:30", "28", 42), ("body:30", "32", 55), ("body:30", "33", 56), ("body:31", "29", 50), ("body:31", "30", 51), ("body:31A", "31", 53), ("body:31A", "29", 50), ("body:34", "7", 6), ("body:37", "25", 36), ("body:38", "20", 23), ("body:38", "20", 23), ("body:42", "21", 25), ("body:46", "26", 38), ("body:46", "23C", 34), ("body:46", "22B", 28), ("body:46", "22C", 29), ("body:46", "25A", 37)]
def instr_470_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 652), ("body:9", "ACT-VIII-1923", 958), ("body:12", "ACT-V-1908", 108), ("body:12", "ACT-XLV-1860", 652), ("body:14", "Mines (Amendment) Ordinance, 1973", 962), ("body:19", "ACT-V-1898", 109), ("body:21", "ACT-V-1908", 108), ("body:21", "ACT-XLV-1860", 652), ("body:28A", "Mines (Amendment) Ordinance, 1973", 962), ("body:29", "ACT-IV-1884", 233), ("body:29", "ACT-IX-1910", 198), ("body:29", "ACT-IX-1890", 762), ("body:30", "ACT-IX-1890", 762), ("body:31", "ACT-X-1897", 287), ("body:40A", "ACT-V-1898", 109)]
def instr_470_defRefs : List (String × String × Nat) :=
  []
def instr_470 : Instr :=
  { code := "ACT-IV-1923",
    title := "Mines Act, 1923",
    year := 1923,
    sections := instr_470_sections,
    defs := instr_470_defs,
    internalRefs := instr_470_internalRefs,
    externalRefs := instr_470_externalRefs,
    defRefs := instr_470_defRefs }
theorem instr_470_internal : internalFaults instr_470 = [] := by decide +kernel
theorem instr_470_omitted : omittedRefFaults instr_470 = [] := by decide +kernel
theorem instr_470_external : externalFaults statuteIndex instr_470 = [("body:14", "Mines (Amendment) Ordinance, 1973"), ("body:28A", "Mines (Amendment) Ordinance, 1973")] := by decide +kernel
theorem instr_470_defrefs : defRefFaults instr_470 = [] := by decide +kernel

-- ACT-XIX-1941: Mines Maternity Benefit Act, 1941
def instr_471_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(al)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:child", "def:manager", "def:maternity benefit", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_471_defs : List String :=
  ["child", "manager", "maternity benefit", "prescribed"]
def instr_471_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:5", "3", 2), ("body:5", "15", 14), ("body:6", "15", 14), ("body:7", "4", 3), ("body:7", "4", 3), ("body:7", "9", 8), ("body:8", "4", 3), ("body:8", "4", 3), ("body:8", "7", 6), ("body:9", "8", 7), ("body:9", "8", 7), ("body:9", "7", 6), ("body:10", "3", 2), ("body:11", "9", 8), ("body:12", "4", 3), ("body:12", "3", 2), ("body:15", "4", 3), ("body:15", "7", 6), ("body:15", "4", 3), ("body:15", "7", 6), ("body:15", "8", 7), ("body:15", "9", 8), ("body:15", "11", 10), ("body:15", "14", 13)]
def instr_471_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 469), ("body:2", "ACT-IV-1923", 469)]
def instr_471_defRefs : List (String × String × Nat) :=
  []
def instr_471 : Instr :=
  { code := "ACT-XIX-1941",
    title := "Mines Maternity Benefit Act, 1941",
    year := 1941,
    sections := instr_471_sections,
    defs := instr_471_defs,
    internalRefs := instr_471_internalRefs,
    externalRefs := instr_471_externalRefs,
    defRefs := instr_471_defRefs }
theorem instr_471_internal : internalFaults instr_471 = [] := by decide +kernel
theorem instr_471_omitted : omittedRefFaults instr_471 = [] := by decide +kernel
theorem instr_471_external : externalFaults statuteIndex instr_471 = [] := by decide +kernel
theorem instr_471_defrefs : defRefFaults instr_471 = [] := by decide +kernel

-- ORD-XX-1969: Minimum Wages for Unskilled Workers Ordinance, 1969.
def instr_472_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(g)", "cl:(h)", "def:apprentice", "def:commercial establishment", "def:employer", "def:Government", "def:industrial area", "def:industrial establishment", "def:wages", "def:unskilled worker", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "expl", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_472_defs : List String :=
  ["apprentice", "commercial establishment", "employer", "Government", "industrial area", "industrial establishment", "wages", "unskilled worker", "worker"]
def instr_472_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4)]
def instr_472_externalRefs : List (String × String × Nat) :=
  [("body:1", "the Constitution", 962), ("body:3", "Employees Cost of Living (Relief) Act, 1973", 962), ("body:3", "West Pakistan Minimum Wages for Unskilled Workers (Amendment) Ordinance, 2001", 962)]
def instr_472_defRefs : List (String × String × Nat) :=
  []
def instr_472 : Instr :=
  { code := "ORD-XX-1969",
    title := "Minimum Wages for Unskilled Workers Ordinance, 1969.",
    year := 1969,
    sections := instr_472_sections,
    defs := instr_472_defs,
    internalRefs := instr_472_internalRefs,
    externalRefs := instr_472_externalRefs,
    defRefs := instr_472_defRefs }
theorem instr_472_internal : internalFaults instr_472 = [] := by decide +kernel
theorem instr_472_omitted : omittedRefFaults instr_472 = [] := by decide +kernel
theorem instr_472_external : externalFaults statuteIndex instr_472 = [("body:1", "the Constitution"), ("body:3", "Employees Cost of Living (Relief) Act, 1973"), ("body:3", "West Pakistan Minimum Wages for Unskilled Workers (Amendment) Ordinance, 2001")] := by decide +kernel
theorem instr_472_defrefs : defRefFaults instr_472 = [] := by decide +kernel

-- ORD-XXXIX-1961: Minimum Wages Ordinance, 1961
def instr_473_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(9)", "scl:(i)", "scl:(ii)", "scl:(iii)", "def:Board", "def:Council", "def:employer", "def:factory", "def:wages", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_473_defs : List String :=
  ["Board", "Council", "employer", "factory", "wages", "worker"]
def instr_473_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "8", 7), ("body:3", "5", 4), ("body:3", "17", 16), ("body:6", "4", 3), ("body:6", "5", 4), ("body:7", "6", 5), ("body:7", "4", 3), ("body:7", "5", 4), ("body:17", "16", 15), ("body:17", "3", 2)]
def instr_473_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-XXV-1934", 240), ("body:2", "Relations Ordinance, 1969", 962), ("body:2", "ACT-IV-1936", 678), ("body:2", "ORD-XXXIX-1960", 106), ("body:9", "ACT-IV-1936", 678), ("body:13", "ACT-V-1908", 108), ("body:14", "ACT-XLV-1860", 652)]
def instr_473_defRefs : List (String × String × Nat) :=
  []
def instr_473 : Instr :=
  { code := "ORD-XXXIX-1961",
    title := "Minimum Wages Ordinance, 1961",
    year := 1961,
    sections := instr_473_sections,
    defs := instr_473_defs,
    internalRefs := instr_473_internalRefs,
    externalRefs := instr_473_externalRefs,
    defRefs := instr_473_defRefs }
theorem instr_473_internal : internalFaults instr_473 = [] := by decide +kernel
theorem instr_473_omitted : omittedRefFaults instr_473 = [("body:2", "8"), ("body:17", "16")] := by decide +kernel
theorem instr_473_external : externalFaults statuteIndex instr_473 = [("body:2", "Relations Ordinance, 1969")] := by decide +kernel
theorem instr_473_defrefs : defRefFaults instr_473 = [] := by decide +kernel

-- ORD-XXXI-1980: Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980
def instr_474_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(ab)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "def:Commission", "def:modaraba", "def:Modaraba Certificate", "def:modaraba company", "def:Modaraba Fund", "def:prescribed", "def:Registrar", "def:rules", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "18A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)"] },
   { ctx := "body", label := "41A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "41B", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_474_defs : List String :=
  ["Commission", "modaraba", "Modaraba Certificate", "modaraba company", "Modaraba Fund", "prescribed", "Registrar", "rules", "Tribunal"]
def instr_474_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "24", 24), ("body:8", "4", 3), ("body:11", "10", 9), ("body:23", "22", 22), ("body:27", "20", 20), ("body:29", "30", 30), ("body:31", "4", 3), ("body:31", "10", 9), ("body:31", "13", 12), ("body:31", "14", 13), ("body:31", "16", 15), ("body:31", "17", 16), ("body:32", "31", 31), ("body:33", "31", 31), ("body:33", "32", 32), ("body:33", "32", 32), ("body:33", "32", 32), ("body:34", "32", 32), ("body:35", "31", 31), ("body:38", "17", 16)]
def instr_474_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:2", "Companies Act, 1913", 962), ("body:5", "Companies Act, 1913", 962), ("body:13", "ACT-XXXIII-1956", 833), ("body:15", "ORD-X-1961", 87), ("body:15", "Companies Act, 1913", 962), ("body:21", "ACT-V-1908", 108), ("body:25", "ACT-V-1908", 108), ("body:25", "ACT-V-1898", 109), ("body:25", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1898", 109), ("body:26", "ACT-V-1908", 108), ("body:34", "ACT-V-1908", 108), ("body:37", "Income Tax Ordinance, 1979", 962), ("body:42", "Companies Act, 1913", 962)]
def instr_474_defRefs : List (String × String × Nat) :=
  []
def instr_474 : Instr :=
  { code := "ORD-XXXI-1980",
    title := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980",
    year := 1980,
    sections := instr_474_sections,
    defs := instr_474_defs,
    internalRefs := instr_474_internalRefs,
    externalRefs := instr_474_externalRefs,
    defRefs := instr_474_defRefs }
theorem instr_474_internal : internalFaults instr_474 = [] := by decide +kernel
theorem instr_474_omitted : omittedRefFaults instr_474 = [] := by decide +kernel
theorem instr_474_external : externalFaults statuteIndex instr_474 = [("body:2", "Companies Act, 1913"), ("body:5", "Companies Act, 1913"), ("body:15", "Companies Act, 1913"), ("body:37", "Income Tax Ordinance, 1979"), ("body:42", "Companies Act, 1913")] := by decide +kernel
theorem instr_474_defrefs : defRefFaults instr_474 = [] := by decide +kernel

-- ORD-XLIII-1979: Motion Pictures Ordinance, 1979
def instr_475_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Board", "def:cinematograph", "def:film", "def:place", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] }]
def instr_475_defs : List String :=
  ["Board", "cinematograph", "film", "place", "prescribed"]
def instr_475_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:8", "5", 4), ("body:9", "5", 4), ("body:16", "8", 7), ("body:17", "8", 7), ("body:17", "9", 8), ("body:18", "5", 4), ("body:18", "13", 12), ("body:18", "13", 12), ("body:19", "7", 6)]
def instr_475_externalRefs : List (String × String × Nat) :=
  [("body:9", "Censorship of Films Act, 1963", 962), ("body:9", "Censorship of Films Act, 1963", 962), ("body:16", "ACT-XLV-1860", 652), ("body:18", "ACT-V-1898", 109), ("body:21", "Cinematograph Act, 1918", 962), ("body:21", "Censorship of Films Act, 1963", 962), ("body:21", "ACT-X-1897", 287)]
def instr_475_defRefs : List (String × String × Nat) :=
  []
def instr_475 : Instr :=
  { code := "ORD-XLIII-1979",
    title := "Motion Pictures Ordinance, 1979",
    year := 1979,
    sections := instr_475_sections,
    defs := instr_475_defs,
    internalRefs := instr_475_internalRefs,
    externalRefs := instr_475_externalRefs,
    defRefs := instr_475_defRefs }
theorem instr_475_internal : internalFaults instr_475 = [] := by decide +kernel
theorem instr_475_omitted : omittedRefFaults instr_475 = [] := by decide +kernel
theorem instr_475_external : externalFaults statuteIndex instr_475 = [("body:9", "Censorship of Films Act, 1963"), ("body:9", "Censorship of Films Act, 1963"), ("body:21", "Cinematograph Act, 1918"), ("body:21", "Censorship of Films Act, 1963")] := by decide +kernel
theorem instr_475_defrefs : defRefFaults instr_475 = [] := by decide +kernel

-- ORD-V-1942: Motor Vehicles (Drivers) Ordinance, 1942
def instr_476_sections : List Section :=
  []
def instr_476_defs : List String :=
  []
def instr_476_internalRefs : List (String × String × Nat) :=
  []
def instr_476_externalRefs : List (String × String × Nat) :=
  []
def instr_476_defRefs : List (String × String × Nat) :=
  []
def instr_476 : Instr :=
  { code := "ORD-V-1942",
    title := "Motor Vehicles (Drivers) Ordinance, 1942",
    year := 1942,
    sections := instr_476_sections,
    defs := instr_476_defs,
    internalRefs := instr_476_internalRefs,
    externalRefs := instr_476_externalRefs,
    defRefs := instr_476_defRefs }
theorem instr_476_internal : internalFaults instr_476 = [] := by decide +kernel
theorem instr_476_omitted : omittedRefFaults instr_476 = [] := by decide +kernel
theorem instr_476_external : externalFaults statuteIndex instr_476 = [] := by decide +kernel
theorem instr_476_defrefs : defRefFaults instr_476 = [] := by decide +kernel

-- ACT-IV-1939: Motor Vehicles Act, 1939
def instr_477_sections : List Section :=
  [{ ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(4)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:authorised insurer", "def:certificate of insurance"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "scl:(i)", "scl:(iii)", "scl:(vi)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "scl:(i)", "cl:(c)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "cl:(c)", "cl:(d)", "scl:(ii)", "scl:(iii)", "ss:(2A)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "125", omitted := false, subs := [] }]
def instr_477_defs : List String :=
  ["authorised insurer", "certificate of insurance"]
def instr_477_internalRefs : List (String × String × Nat) :=
  [("body:93", "95", 3), ("body:95", "108", 16), ("body:96", "95", 3), ("body:96", "95", 3), ("body:96", "105", 13), ("body:96", "95", 3), ("body:96", "95", 3), ("body:98", "95", 3), ("body:98", "97", 5), ("body:99", "95", 3), ("body:100", "97", 5), ("body:100", "98", 6), ("body:100", "99", 7), ("body:100", "97", 5), ("body:100", "98", 6), ("body:100", "99", 7), ("body:100", "97", 5), ("body:100", "98", 6), ("body:100", "99", 7), ("body:101", "97", 5), ("body:101", "95", 3), ("body:101", "97", 5), ("body:101", "98", 6), ("body:101", "99", 7), ("body:106", "89", 21), ("body:106", "94", 2), ("body:106", "94", 2), ("body:107", "94", 2), ("body:108", "95", 3), ("body:108", "95", 3), ("body:111", "108", 16), ("body:125", "94", 2), ("body:125", "125", 20)]
def instr_477_externalRefs : List (String × String × Nat) :=
  [("body:93", "Insurance Act, 1938", 962), ("body:95", "ACT-VIII-1923", 958), ("body:95", "ACT-VIII-1923", 958), ("body:96", "ACT-V-1908", 108), ("body:96", "Insurance Act, 1938", 962), ("body:102", "ACT-XXXIX-1925", 838), ("body:108", "ACT-II-1912", 105), ("body:108", "Insurance Act, 1938", 962), ("body:108", "Insurance Act, 1938", 962), ("body:108", "Insurance Act, 1938", 962), ("body:125", "ORD-XIX-1965", 738)]
def instr_477_defRefs : List (String × String × Nat) :=
  []
def instr_477 : Instr :=
  { code := "ACT-IV-1939",
    title := "Motor Vehicles Act, 1939",
    year := 1939,
    sections := instr_477_sections,
    defs := instr_477_defs,
    internalRefs := instr_477_internalRefs,
    externalRefs := instr_477_externalRefs,
    defRefs := instr_477_defRefs }
theorem instr_477_internal : internalFaults instr_477 = [("body:106", "89")] := by decide +kernel
theorem instr_477_omitted : omittedRefFaults instr_477 = [] := by decide +kernel
theorem instr_477_external : externalFaults statuteIndex instr_477 = [("body:93", "Insurance Act, 1938"), ("body:96", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938")] := by decide +kernel
theorem instr_477_defrefs : defRefFaults instr_477 = [] := by decide +kernel

-- ACT-VI-1942: Multi-unit Co-operative Societies Act, 1942
def instr_478_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_478_defs : List String :=
  []
def instr_478_internalRefs : List (String × String × Nat) :=
  [("body:5", "2", 1), ("body:5", "3", 2)]
def instr_478_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-II-1912", 105)]
def instr_478_defRefs : List (String × String × Nat) :=
  []
def instr_478 : Instr :=
  { code := "ACT-VI-1942",
    title := "Multi-unit Co-operative Societies Act, 1942",
    year := 1942,
    sections := instr_478_sections,
    defs := instr_478_defs,
    internalRefs := instr_478_internalRefs,
    externalRefs := instr_478_externalRefs,
    defRefs := instr_478_defRefs }
theorem instr_478_internal : internalFaults instr_478 = [] := by decide +kernel
theorem instr_478_omitted : omittedRefFaults instr_478 = [] := by decide +kernel
theorem instr_478_external : externalFaults statuteIndex instr_478 = [] := by decide +kernel
theorem instr_478_defrefs : defRefFaults instr_478 = [] := by decide +kernel

-- ACT-XI-1881: Municipal Taxation Act, 1881
def instr_479_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_479_defs : List String :=
  []
def instr_479_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "3A", 3), ("body:5", "3A", 3)]
def instr_479_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1952", 584), ("body:3", "ORD-XXXV-1961", 646), ("body:3", "ACT-VI-1953", 578)]
def instr_479_defRefs : List (String × String × Nat) :=
  []
def instr_479 : Instr :=
  { code := "ACT-XI-1881",
    title := "Municipal Taxation Act, 1881",
    year := 1881,
    sections := instr_479_sections,
    defs := instr_479_defs,
    internalRefs := instr_479_internalRefs,
    externalRefs := instr_479_externalRefs,
    defRefs := instr_479_defRefs }
theorem instr_479_internal : internalFaults instr_479 = [] := by decide +kernel
theorem instr_479_omitted : omittedRefFaults instr_479 = [] := by decide +kernel
theorem instr_479_external : externalFaults statuteIndex instr_479 = [] := by decide +kernel
theorem instr_479_defrefs : defRefFaults instr_479 = [] := by decide +kernel

-- ORD-VIII-1961: Muslim Family Laws Ordinance, 1961
def instr_480_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Arbitration Council", "def:Chairman", "def:Prescribed", "def:Union Council", "def:Ward"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] }]
def instr_480_defs : List String :=
  ["Arbitration Council", "Chairman", "Prescribed", "Union Council", "Ward"]
def instr_480_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:8", "7", 6)]
def instr_480_externalRefs : List (String × String × Nat) :=
  [("body:2", "Basic Democracies Order, 1959", 962), ("body:3", "ACT-X-1940", 33), ("body:3", "ACT-V-1908", 108), ("body:4", "ACT-X-1940", 33), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:7", "PO-X-1984", 755), ("body:7", "ACT-X-1940", 33), ("body:7", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_480_defRefs : List (String × String × Nat) :=
  []
def instr_480 : Instr :=
  { code := "ORD-VIII-1961",
    title := "Muslim Family Laws Ordinance, 1961",
    year := 1961,
    sections := instr_480_sections,
    defs := instr_480_defs,
    internalRefs := instr_480_internalRefs,
    externalRefs := instr_480_externalRefs,
    defRefs := instr_480_defRefs }
theorem instr_480_internal : internalFaults instr_480 = [] := by decide +kernel
theorem instr_480_omitted : omittedRefFaults instr_480 = [] := by decide +kernel
theorem instr_480_external : externalFaults statuteIndex instr_480 = [("body:2", "Basic Democracies Order, 1959"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:7", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_480_defrefs : defRefFaults instr_480 = [] := by decide +kernel

-- ACT-XLII-1923: Mussalman Wakaf Act, 1923
def instr_481_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Court", "def:mutwalli", "def:prescribed", "def:wakf"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_481_defs : List String :=
  ["Court", "mutwalli", "prescribed", "wakf"]
def instr_481_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:6", "5", 4), ("body:7", "3", 2), ("body:7", "4", 3), ("body:8", "3", 2), ("body:8", "4", 3), ("body:8", "5", 4), ("body:9", "3", 2), ("body:9", "4", 3), ("body:9", "5", 4), ("body:9", "6", 5), ("body:10", "3", 2), ("body:10", "4", 3), ("body:10", "5", 4), ("body:10", "6", 5), ("body:11", "3", 2), ("body:11", "4", 3), ("body:11", "5", 4), ("body:11", "6", 5), ("body:11", "9", 8)]
def instr_481_externalRefs : List (String × String × Nat) :=
  [("body:2", "Muslim Wakf Validating Act, 1913", 962), ("body:3", "ACT-VI-1913", 481), ("body:6", "Companies Act, 1913", 962), ("body:8", "ACT-V-1908", 108)]
def instr_481_defRefs : List (String × String × Nat) :=
  []
def instr_481 : Instr :=
  { code := "ACT-XLII-1923",
    title := "Mussalman Wakaf Act, 1923",
    year := 1923,
    sections := instr_481_sections,
    defs := instr_481_defs,
    internalRefs := instr_481_internalRefs,
    externalRefs := instr_481_externalRefs,
    defRefs := instr_481_defRefs }
theorem instr_481_internal : internalFaults instr_481 = [] := by decide +kernel
theorem instr_481_omitted : omittedRefFaults instr_481 = [] := by decide +kernel
theorem instr_481_external : externalFaults statuteIndex instr_481 = [("body:2", "Muslim Wakf Validating Act, 1913"), ("body:6", "Companies Act, 1913")] := by decide +kernel
theorem instr_481_defrefs : defRefFaults instr_481 = [] := by decide +kernel

-- ACT-VI-1913: Mussalman Wakf Validating Act, 1913
def instr_482_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_482_defs : List String :=
  []
def instr_482_internalRefs : List (String × String × Nat) :=
  []
def instr_482_externalRefs : List (String × String × Nat) :=
  []
def instr_482_defRefs : List (String × String × Nat) :=
  []
def instr_482 : Instr :=
  { code := "ACT-VI-1913",
    title := "Mussalman Wakf Validating Act, 1913",
    year := 1913,
    sections := instr_482_sections,
    defs := instr_482_defs,
    internalRefs := instr_482_internalRefs,
    externalRefs := instr_482_externalRefs,
    defRefs := instr_482_defRefs }
theorem instr_482_internal : internalFaults instr_482 = [] := by decide +kernel
theorem instr_482_omitted : omittedRefFaults instr_482 = [] := by decide +kernel
theorem instr_482_external : externalFaults statuteIndex instr_482 = [] := by decide +kernel
theorem instr_482_defrefs : defRefFaults instr_482 = [] := by decide +kernel

-- ACT-XXII-2020: Mutual Legal Assistance (Criminal Matters) Act, 2020
def instr_483_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(l)", "cl:(m)", "prov", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:agreement", "def:central authority", "def:information system", "def:data", "def:electronic", "def:computer system", "def:confiscation", "def:confiscation order", "def:court", "def:criminal matter", "def:criminal offence", "def:seizure", "def:instrumentalities of crime", "def:money laundering", "def:proceeds of crime", "def:property", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(f)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_483_defs : List String :=
  ["agreement", "central authority", "information system", "data", "electronic", "computer system", "confiscation", "confiscation order", "court", "criminal matter", "criminal offence", "seizure", "instrumentalities of crime", "money laundering", "proceeds of crime", "property", "rules"]
def instr_483_internalRefs : List (String × String × Nat) :=
  [("body:8", "7", 6), ("body:9", "8", 7), ("body:12", "7", 6), ("body:13", "10", 9), ("body:24", "25", 24)]
def instr_483_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-VII-2010", 27), ("body:2", "ACT-XXVII-1997", 25), ("body:9", "ACT-V-1898", 109), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:24", "ACT-XXI-1972", 238), ("body:24", "ACT-XLII-1997", 801), ("body:24", "ORD-XVIII-1999", 484), ("body:24", "ORD-XXXVII-2002", 873), ("body:24", "ACT-VII-2010", 27), ("body:24", "ACT-XL-2016", 708), ("body:24", "ORD-XVIII-1999", 484), ("body:25", "ACT-IV-1969", 150)]
def instr_483_defRefs : List (String × String × Nat) :=
  []
def instr_483 : Instr :=
  { code := "ACT-XXII-2020",
    title := "Mutual Legal Assistance (Criminal Matters) Act, 2020",
    year := 2020,
    sections := instr_483_sections,
    defs := instr_483_defs,
    internalRefs := instr_483_internalRefs,
    externalRefs := instr_483_externalRefs,
    defRefs := instr_483_defRefs }
theorem instr_483_internal : internalFaults instr_483 = [] := by decide +kernel
theorem instr_483_omitted : omittedRefFaults instr_483 = [] := by decide +kernel
theorem instr_483_external : externalFaults statuteIndex instr_483 = [("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_483_defrefs : defRefFaults instr_483 = [] := by decide +kernel

-- ACT-VII-2013: My University Islamabad Act, 2013
def instr_484_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Academic Council", "def:Authority", "def:Affiliated institution", "def:Board", "def:Board of trustees", "def:Chancellor", "def:College", "def:Commission", "def:Constituent college", "def:Controller", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:prescribed", "def:Professor Emeritus", "def:Principal", "def:Registrar", "def:Committee", "def:rules", "def:Trust", "def:University", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] }]
def instr_484_defs : List String :=
  ["Academic Council", "Authority", "Affiliated institution", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor Emeritus", "Principal", "Registrar", "Committee", "rules", "Trust", "University", "Vice-Chancellor"]
def instr_484_internalRefs : List (String × String × Nat) :=
  [("body:20", "27", 27), ("body:20", "28", 28), ("body:21", "25", 25), ("body:26", "6", 5)]
def instr_484_externalRefs : List (String × String × Nat) :=
  [("body:22", "Trusts Act, 1882", 962)]
def instr_484_defRefs : List (String × String × Nat) :=
  []
def instr_484 : Instr :=
  { code := "ACT-VII-2013",
    title := "My University Islamabad Act, 2013",
    year := 2013,
    sections := instr_484_sections,
    defs := instr_484_defs,
    internalRefs := instr_484_internalRefs,
    externalRefs := instr_484_externalRefs,
    defRefs := instr_484_defRefs }
theorem instr_484_internal : internalFaults instr_484 = [] := by decide +kernel
theorem instr_484_omitted : omittedRefFaults instr_484 = [] := by decide +kernel
theorem instr_484_external : externalFaults statuteIndex instr_484 = [("body:22", "Trusts Act, 1882")] := by decide +kernel
theorem instr_484_defrefs : defRefFaults instr_484 = [] := by decide +kernel

-- ORD-XVIII-1999: National Accountability Ordinance, 1999
def instr_485_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(xi)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(e)", "expl", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "prov", "def:accused", "def:appropriate Government", "def:assest", "def:associates", "def:Benamidar", "def:Chairman National Accountability Bureau", "def:Code", "def:Conciliation Committee", "def:Court", "def:Judge", "def:Deputy Chairman National Accountability Bureau", "def:National Accountability Bureau", "def:Freezing", "def:Holder of public office", "def:Vice-Chairman", "def:Offence", "def:Private Person", "def:Property", "def:Public at Large", "def:Government Property"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5B", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(ba)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(aa)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "expl", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "prov", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "16A", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := true, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(ba)", "cl:(c)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "expl", "cl:(bb)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31A", omitted := true, subs := [] },
   { ctx := "body", label := "31B", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "31C", omitted := false, subs := [] },
   { ctx := "body", label := "31D", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "31DD", omitted := false, subs := [] },
   { ctx := "body", label := "31E", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "32A", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "33A", omitted := false, subs := [] },
   { ctx := "body", label := "33B", omitted := false, subs := [] },
   { ctx := "body", label := "33C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "33D", omitted := false, subs := [] },
   { ctx := "body", label := "33E", omitted := false, subs := [] },
   { ctx := "body", label := "33F", omitted := false, subs := [] },
   { ctx := "body", label := "33G", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(2)", "ss:(1)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] }]
def instr_485_defs : List String :=
  ["accused", "appropriate Government", "assest", "associates", "Benamidar", "Chairman National Accountability Bureau", "Code", "Conciliation Committee", "Court", "Judge", "Deputy Chairman National Accountability Bureau", "National Accountability Bureau", "Freezing", "Holder of public office", "Vice-Chairman", "Offence", "Private Person", "Property", "Public at Large", "Government Property"]
def instr_485_internalRefs : List (String × String × Nat) :=
  [("body:4", "9", 10), ("body:5", "6", 7), ("body:5", "25A", 29), ("body:5", "5A", 5), ("body:5", "5A", 5), ("body:13", "12", 13), ("body:15", "9", 10), ("body:15", "9", 10), ("body:25", "15", 16), ("body:25A", "31", 35), ("body:32A", "32", 42), ("body:33G", "33F", 50)]
def instr_485_externalRefs : List (String × String × Nat) :=
  [("body:4", "Upon the National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:5", "ACT-XIX-2017", 113), ("body:5", "ACT-V-1898", 109), ("body:5", "ORD-VII-1970", 80), ("body:5", "ACT-XXXIX-1952", 584), ("body:5", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("body:6", "the Constitution", 962), ("body:7", "ACT-LXXI-1973", 102), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:12", "ACT-V-1908", 108), ("body:17", "ACT-V-1898", 109), ("body:30", "ACT-XLV-1860", 652), ("body:31D", "National Accountability Bureau (Second Amendment) Ordinance, 2000", 962), ("body:33", "Ehtesab Act, 1997", 962), ("body:35", "Ehtesab Act 1997", 962), ("body:35", "Ehtesab Act, 1997", 962), ("sch1:4", "ACT-XLV-1860", 652)]
def instr_485_defRefs : List (String × String × Nat) :=
  []
def instr_485 : Instr :=
  { code := "ORD-XVIII-1999",
    title := "National Accountability Ordinance, 1999",
    year := 1999,
    sections := instr_485_sections,
    defs := instr_485_defs,
    internalRefs := instr_485_internalRefs,
    externalRefs := instr_485_externalRefs,
    defRefs := instr_485_defRefs }
theorem instr_485_internal : internalFaults instr_485 = [] := by decide +kernel
theorem instr_485_omitted : omittedRefFaults instr_485 = [] := by decide +kernel
theorem instr_485_external : externalFaults statuteIndex instr_485 = [("body:4", "Upon the National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:5", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("body:6", "the Constitution"), ("body:31D", "National Accountability Bureau (Second Amendment) Ordinance, 2000"), ("body:33", "Ehtesab Act, 1997"), ("body:35", "Ehtesab Act 1997"), ("body:35", "Ehtesab Act, 1997")] := by decide +kernel
theorem instr_485_defrefs : defRefFaults instr_485 = [] := by decide +kernel

-- ACT-IV-2026: National Agri-trade and Food Safety Authority Act, 2026
def instr_486_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "cl:(d)", "cl:(e)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["prov"] }]
def instr_486_defs : List String :=
  []
def instr_486_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:6", "42", 41), ("body:18", "20", 19), ("body:18", "20", 19), ("body:19", "20", 19), ("body:21", "20", 19), ("body:27", "5", 4), ("body:29", "16", 15), ("body:29", "16", 15), ("body:38", "34", 33), ("body:39", "34", 33)]
def instr_486_externalRefs : List (String × String × Nat) :=
  [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:22", "ACT-V-1898", 109), ("body:22", "ACT-V-1898", 109), ("body:31", "ACT-V-2019-2", 743), ("body:34", "ACT-LXXV-1976", 653), ("body:34", "ORD-XLIX-1979", 581), ("body:34", "ORD-II-1971", 10), ("body:34", "Agricultural Produce (Grading and Marking) Act, 1937", 962), ("body:35", "ACT-XLV-1860", 652), ("body:42", "ACT-XXXIV-2017", 784)]
def instr_486_defRefs : List (String × String × Nat) :=
  []
def instr_486 : Instr :=
  { code := "ACT-IV-2026",
    title := "National Agri-trade and Food Safety Authority Act, 2026",
    year := 2026,
    sections := instr_486_sections,
    defs := instr_486_defs,
    internalRefs := instr_486_internalRefs,
    externalRefs := instr_486_externalRefs,
    defRefs := instr_486_defRefs }
theorem instr_486_internal : internalFaults instr_486 = [] := by decide +kernel
theorem instr_486_omitted : omittedRefFaults instr_486 = [] := by decide +kernel
theorem instr_486_external : externalFaults statuteIndex instr_486 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:34", "Agricultural Produce (Grading and Marking) Act, 1937")] := by decide +kernel
theorem instr_486_defrefs : defRefFaults instr_486 = [] := by decide +kernel

-- ACT-XVIII-1976: National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976
def instr_487_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "def:Article", "def:Assembly", "def:candidate", "def:Commission", "def:Commissioner", "def:constituency", "def:election", "def:election petition", "def:member", "def:prescribed", "def:returned candidate", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(4)", "ss:(2)", "ss:(5)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["def:election expenses"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "expl"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(iv)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := true, subs := [] }]
def instr_487_defs : List String :=
  ["Article", "Assembly", "candidate", "Commission", "Commissioner", "constituency", "election", "election petition", "member", "prescribed", "returned candidate", "Tribunal", "election expenses"]
def instr_487_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "17", 16), ("body:11", "10", 9), ("body:13", "12", 11), ("body:16", "12", 11), ("body:16", "13", 12), ("body:16", "14", 13), ("body:22", "12", 11), ("body:23", "14", 13), ("body:23", "15", 14), ("body:23", "22", 21), ("body:26", "12", 11), ("body:32", "27", 26), ("body:37", "27", 26), ("body:38", "9", 8), ("body:42", "10", 9), ("body:45", "9", 8), ("body:45", "10", 9), ("body:49", "9", 8), ("body:49", "10", 9)]
def instr_487_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XXXIV-1974", 166), ("body:2", "Delimitation of Constituencies Order, 1970", 962), ("body:15", "ACT-V-1908", 108), ("body:22", "ACT-V-1908", 108), ("body:22", "Act the Evidence Act, 1872", 962), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-V-1898", 109), ("body:25", "ACT-XLV-1860", 652), ("body:44", "ACT-V-1898", 109), ("body:48", "Companies Act, 1913", 962)]
def instr_487_defRefs : List (String × String × Nat) :=
  []
def instr_487 : Instr :=
  { code := "ACT-XVIII-1976",
    title := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976",
    year := 1976,
    sections := instr_487_sections,
    defs := instr_487_defs,
    internalRefs := instr_487_internalRefs,
    externalRefs := instr_487_externalRefs,
    defRefs := instr_487_defRefs }
theorem instr_487_internal : internalFaults instr_487 = [] := by decide +kernel
theorem instr_487_omitted : omittedRefFaults instr_487 = [] := by decide +kernel
theorem instr_487_external : externalFaults statuteIndex instr_487 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "Delimitation of Constituencies Order, 1970"), ("body:22", "Act the Evidence Act, 1872"), ("body:48", "Companies Act, 1913")] := by decide +kernel
theorem instr_487_defrefs : defRefFaults instr_487 = [] := by decide +kernel

-- ACT-LIII-2023: National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023
def instr_488_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Authority", "def:Competent authorities", "def:Director General", "def:Division concerned", "def:Rules", "def:Regulations", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)"] }]
def instr_488_defs : List String :=
  ["Authority", "Competent authorities", "Director General", "Division concerned", "Rules", "Regulations", "Prescribed"]
def instr_488_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "9", 8), ("body:20", "24", 23)]
def instr_488_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 27), ("body:20", "ACT-VII-2010", 27), ("body:21", "ACT-XLV-1860", 652)]
def instr_488_defRefs : List (String × String × Nat) :=
  []
def instr_488 : Instr :=
  { code := "ACT-LIII-2023",
    title := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023",
    year := 2023,
    sections := instr_488_sections,
    defs := instr_488_defs,
    internalRefs := instr_488_internalRefs,
    externalRefs := instr_488_externalRefs,
    defRefs := instr_488_defRefs }
theorem instr_488_internal : internalFaults instr_488 = [("body:20", "24")] := by decide +kernel
theorem instr_488_omitted : omittedRefFaults instr_488 = [] := by decide +kernel
theorem instr_488_external : externalFaults statuteIndex instr_488 = [] := by decide +kernel
theorem instr_488_defrefs : defRefFaults instr_488 = [] := by decide +kernel

-- ACT-VI-1993: National Archives Act, 1993
def instr_489_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "def:Administrative Division", "def:Board", "def:Director General", "def:National Archives", "def:public office", "def:public record"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "prov", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_489_defs : List String :=
  ["Administrative Division", "Board", "Director General", "National Archives", "public office", "public record"]
def instr_489_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:8", "2", 1), ("body:8", "2", 1), ("body:9", "6", 5), ("body:9", "7", 6)]
def instr_489_externalRefs : List (String × String × Nat) :=
  []
def instr_489_defRefs : List (String × String × Nat) :=
  []
def instr_489 : Instr :=
  { code := "ACT-VI-1993",
    title := "National Archives Act, 1993",
    year := 1993,
    sections := instr_489_sections,
    defs := instr_489_defs,
    internalRefs := instr_489_internalRefs,
    externalRefs := instr_489_externalRefs,
    defRefs := instr_489_defRefs }
theorem instr_489_internal : internalFaults instr_489 = [] := by decide +kernel
theorem instr_489_omitted : omittedRefFaults instr_489 = [] := by decide +kernel
theorem instr_489_external : externalFaults statuteIndex instr_489 = [] := by decide +kernel
theorem instr_489_defrefs : defRefFaults instr_489 = [] := by decide +kernel

-- ACT-VII-2018: National Assembly Secretariat Employees Act, 2018
def instr_490_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "ss:(3)", "def:ad hoc appointment", "def:competent authority", "def:Constitution", "def:deputation", "def:directions", "def:employee", "def:Finance Committee", "def:Government", "def:initial appointment", "def:pay", "def:permanent post", "def:post", "def:prescribed", "def:rules", "def:Secretariat", "def:Secretary", "def:selection authority", "def:Speaker", "def:temporary post"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := true, subs := [] },
   { ctx := "body", label := "22", omitted := true, subs := [] },
   { ctx := "body", label := "23", omitted := true, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_490_defs : List String :=
  ["ad hoc appointment", "competent authority", "Constitution", "deputation", "directions", "employee", "Finance Committee", "Government", "initial appointment", "pay", "permanent post", "post", "prescribed", "rules", "Secretariat", "Secretary", "selection authority", "Speaker", "temporary post"]
def instr_490_internalRefs : List (String × String × Nat) :=
  [("body:4", "6", 6), ("body:6", "5", 4), ("body:6", "5", 4)]
def instr_490_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 102), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-LXXI-1973", 102), ("body:2", "the Constitution", 962), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962), ("body:5", "Civil Servant Act, 1973", 962), ("body:5", "ACT-LXXI-1973", 102), ("body:6", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962), ("body:7", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962)]
def instr_490_defRefs : List (String × String × Nat) :=
  []
def instr_490 : Instr :=
  { code := "ACT-VII-2018",
    title := "National Assembly Secretariat Employees Act, 2018",
    year := 2018,
    sections := instr_490_sections,
    defs := instr_490_defs,
    internalRefs := instr_490_internalRefs,
    externalRefs := instr_490_externalRefs,
    defRefs := instr_490_defRefs }
theorem instr_490_internal : internalFaults instr_490 = [] := by decide +kernel
theorem instr_490_omitted : omittedRefFaults instr_490 = [] := by decide +kernel
theorem instr_490_external : externalFaults statuteIndex instr_490 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "National Assembly Secretariat Employees (Amendment) Act, 2025"), ("body:5", "Civil Servant Act, 1973"), ("body:6", "National Assembly Secretariat Employees (Amendment) Act, 2025"), ("body:7", "National Assembly Secretariat Employees (Amendment) Act, 2025")] := by decide +kernel
theorem instr_490_defrefs : defRefFaults instr_490 = [] := by decide +kernel

-- ORD-XIX-1949: National Bank of Pakistan (NBP) Ordinance, 1949
def instr_491_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:the Bank", "def:the Central Board", "def:Local Board", "def:Director", "def:Member", "def:dividend", "def:goods", "def:general meeting", "def:local meeting", "def:meeting", "def:prescribed", "def:Managing Director", "def:special meeting", "def:special local meeting", "def:special resolution", "def:special local resolution"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "cl:(a)", "expl", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(1)", "ss:(1a)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "33", omitted := true, subs := [] }]
def instr_491_defs : List String :=
  ["the Bank", "the Central Board", "Local Board", "Director", "Member", "dividend", "goods", "general meeting", "local meeting", "meeting", "prescribed", "Managing Director", "special meeting", "special local meeting", "special resolution", "special local resolution"]
def instr_491_internalRefs : List (String × String × Nat) :=
  [("body:6", "11", 10), ("body:9", "8", 7), ("body:13", "8", 7), ("body:13", "12", 11), ("body:14", "16", 15), ("body:14", "8", 7), ("body:17", "15", 14), ("body:18", "21", 20), ("body:18", "21", 20), ("body:20", "17", 16), ("body:20", "21", 20), ("body:21", "14", 13), ("body:21", "15", 14), ("body:26", "25", 24), ("body:26A", "25", 24), ("body:26A", "26", 25)]
def instr_491_externalRefs : List (String × String × Nat) :=
  [("body:17", "Cooperative Societies Act, 1912", 962), ("body:31", "Nothing in the Companies Act, 1913", 962)]
def instr_491_defRefs : List (String × String × Nat) :=
  []
def instr_491 : Instr :=
  { code := "ORD-XIX-1949",
    title := "National Bank of Pakistan (NBP) Ordinance, 1949",
    year := 1949,
    sections := instr_491_sections,
    defs := instr_491_defs,
    internalRefs := instr_491_internalRefs,
    externalRefs := instr_491_externalRefs,
    defRefs := instr_491_defRefs }
theorem instr_491_internal : internalFaults instr_491 = [] := by decide +kernel
theorem instr_491_omitted : omittedRefFaults instr_491 = [] := by decide +kernel
theorem instr_491_external : externalFaults statuteIndex instr_491 = [("body:17", "Cooperative Societies Act, 1912"), ("body:31", "Nothing in the Companies Act, 1913")] := by decide +kernel
theorem instr_491_defrefs : defRefFaults instr_491 = [] := by decide +kernel

-- ACT-XIX-1972: National Book Foundation Act, 1972
def instr_492_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:books", "def:Foundation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "scl:(ii)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_492_defs : List String :=
  ["books", "Foundation"]
def instr_492_internalRefs : List (String × String × Nat) :=
  []
def instr_492_externalRefs : List (String × String × Nat) :=
  []
def instr_492_defRefs : List (String × String × Nat) :=
  []
def instr_492 : Instr :=
  { code := "ACT-XIX-1972",
    title := "National Book Foundation Act, 1972",
    year := 1972,
    sections := instr_492_sections,
    defs := instr_492_defs,
    internalRefs := instr_492_internalRefs,
    externalRefs := instr_492_externalRefs,
    defRefs := instr_492_defRefs }
theorem instr_492_internal : internalFaults instr_492 = [] := by decide +kernel
theorem instr_492_omitted : omittedRefFaults instr_492 = [] := by decide +kernel
theorem instr_492_external : externalFaults statuteIndex instr_492 = [] := by decide +kernel
theorem instr_492_defrefs : defRefFaults instr_492 = [] := by decide +kernel

-- ACT-XIV-2018: National Civic Education Commission Act, 2018
def instr_493_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:civic education", "def:Commission", "def:Constitution", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_493_defs : List String :=
  ["civic education", "Commission", "Constitution", "Government"]
def instr_493_internalRefs : List (String × String × Nat) :=
  []
def instr_493_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962)]
def instr_493_defRefs : List (String × String × Nat) :=
  []
def instr_493 : Instr :=
  { code := "ACT-XIV-2018",
    title := "National Civic Education Commission Act, 2018",
    year := 2018,
    sections := instr_493_sections,
    defs := instr_493_defs,
    internalRefs := instr_493_internalRefs,
    externalRefs := instr_493_externalRefs,
    defRefs := instr_493_defRefs }
theorem instr_493_internal : internalFaults instr_493 = [] := by decide +kernel
theorem instr_493_omitted : omittedRefFaults instr_493 = [] := by decide +kernel
theorem instr_493_external : externalFaults statuteIndex instr_493 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:7", "the Constitution"), ("body:7", "the Constitution"), ("body:7", "the Constitution"), ("body:7", "the Constitution")] := by decide +kernel
theorem instr_493_defrefs : defRefFaults instr_493 = [] := by decide +kernel

-- ACT-XXVII-2021: National College of Arts Institute Act, 2021
def instr_494_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:Academic Council", "def:Authority", "def:Board of Governors", "def:Chairperson", "def:Chancellor", "def:College", "def:College teacher", "def:Commission", "def:constitutent institution", "def:Controller of Examinations", "def:Deans", "def:department", "def:Director", "def:Faculty", "def:Government", "def:prescribed", "def:Registrar", "def:Representation Committees", "def:Review Panel", "def:Scrutiny Committee", "def:Secretariat", "def:Rules", "def:Syndicate", "def:teachers", "def:Treasurer", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)", "ss:(3)"] }]
def instr_494_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chairperson", "Chancellor", "College", "College teacher", "Commission", "constitutent institution", "Controller of Examinations", "Deans", "department", "Director", "Faculty", "Government", "prescribed", "Registrar", "Representation Committees", "Review Panel", "Scrutiny Committee", "Secretariat", "Rules", "Syndicate", "teachers", "Treasurer", "Vice-Chancellor"]
def instr_494_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "3", 2), ("body:2", "23", 22), ("body:2", "10", 9), ("body:3", "15", 14), ("body:13", "29", 28), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "19", 18), ("body:23", "21", 20), ("body:26", "6", 5), ("body:38", "26", 25), ("body:39", "3", 2)]
def instr_494_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-XXVIII-1985", 494), ("body:3", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882), ("body:33", "ACT-XIX-1925", 734), ("body:40", "ORD-XXVIII-1985", 494)]
def instr_494_defRefs : List (String × String × Nat) :=
  []
def instr_494 : Instr :=
  { code := "ACT-XXVII-2021",
    title := "National College of Arts Institute Act, 2021",
    year := 2021,
    sections := instr_494_sections,
    defs := instr_494_defs,
    internalRefs := instr_494_internalRefs,
    externalRefs := instr_494_externalRefs,
    defRefs := instr_494_defRefs }
theorem instr_494_internal : internalFaults instr_494 = [] := by decide +kernel
theorem instr_494_omitted : omittedRefFaults instr_494 = [] := by decide +kernel
theorem instr_494_external : externalFaults statuteIndex instr_494 = [] := by decide +kernel
theorem instr_494_defrefs : defRefFaults instr_494 = [] := by decide +kernel

-- ORD-XXVIII-1985: National College of Arts Ordinance, 1985
def instr_495_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Board", "def:Chairman", "def:College", "def:Commission", "def:Controlling Authority", "def:Member", "def:Patron", "def:prescribed", "def:Principal"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_495_defs : List String :=
  ["Board", "Chairman", "College", "Commission", "Controlling Authority", "Member", "Patron", "prescribed", "Principal"]
def instr_495_internalRefs : List (String × String × Nat) :=
  [("body:15", "14", 13), ("body:16", "4", 3)]
def instr_495_externalRefs : List (String × String × Nat) :=
  []
def instr_495_defRefs : List (String × String × Nat) :=
  []
def instr_495 : Instr :=
  { code := "ORD-XXVIII-1985",
    title := "National College of Arts Ordinance, 1985",
    year := 1985,
    sections := instr_495_sections,
    defs := instr_495_defs,
    internalRefs := instr_495_internalRefs,
    externalRefs := instr_495_externalRefs,
    defRefs := instr_495_defRefs }
theorem instr_495_internal : internalFaults instr_495 = [] := by decide +kernel
theorem instr_495_omitted : omittedRefFaults instr_495 = [] := by decide +kernel
theorem instr_495_external : externalFaults statuteIndex instr_495 = [] := by decide +kernel
theorem instr_495_defrefs : defRefFaults instr_495 = [] := by decide +kernel

-- ACT-V-2010: National Command Authority (NCA) Act, 2010
def instr_496_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Authority", "def:Chairman", "def:employee", "def:Strategic Organization", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "20", omitted := false, subs := [] }]
def instr_496_defs : List String :=
  ["Authority", "Chairman", "employee", "Strategic Organization", "prescribed"]
def instr_496_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:9", "8", 7)]
def instr_496_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-XXXIX-1952", 584), ("body:9", "ACT-VI-1953", 578), ("body:9", "Pakistan Navy Ordinance 1963", 962), ("body:9", "ACT-XXXIX-1952", 584), ("body:12", "ACT-XXXIX-1952", 584), ("body:12", "Pakistan Navy Ordinance 1963", 962), ("body:12", "ACT-VI-1953", 578), ("body:12", "ACT-V-1898", 109), ("body:14", "Industrial Relations Act, 2008", 962), ("body:14", "Industrial Relations Act, 2008", 962), ("body:21", "ACT-LXXI-1973", 102), ("body:21", "ORD-XVII-1965", 585), ("body:21", "ORD-XX-1981", 662), ("sch1:1", "ACT-XLV-1860", 652), ("sch1:2", "ACT-XXXIX-1950", 332), ("sch1:3", "ORD-III-2001", 647), ("sch1:4", "ACT-V-2004", 234), ("sch1:5", "ORD-XX-1965", 583), ("sch1:6", "Official Secretes Act, 1923", 962), ("sch1:7", "ACT-VI-1908", 232), ("sch1:8", "ACT-LXVIII-1973", 310), ("sch1:9", "ACT-VII-1974", 705), ("sch1:10", "ORD-XVIII-1999", 484), ("sch1:11", "ACT-II-1947", 706), ("sch1:12", "ACT-IV-1969", 150), ("sch1:13", "Anti-Money Laundering Ordinance, 2007", 962), ("sch1:14", "ACT-XXVII-1997", 25), ("sch1:15", "ACT-IV-1884", 233), ("sch1:16", "ACT-XXXV-1952", 802), ("sch1:17", "Surrender of Illict Arm Act, 1991", 962), ("sch1:18", "ACT-XI-1878", 38), ("sch1:19", "ORD-XX-1981", 662), ("sch1:20", "ORD-XVII-1965", 585)]
def instr_496_defRefs : List (String × String × Nat) :=
  []
def instr_496 : Instr :=
  { code := "ACT-V-2010",
    title := "National Command Authority (NCA) Act, 2010",
    year := 2010,
    sections := instr_496_sections,
    defs := instr_496_defs,
    internalRefs := instr_496_internalRefs,
    externalRefs := instr_496_externalRefs,
    defRefs := instr_496_defRefs }
theorem instr_496_internal : internalFaults instr_496 = [] := by decide +kernel
theorem instr_496_omitted : omittedRefFaults instr_496 = [] := by decide +kernel
theorem instr_496_external : externalFaults statuteIndex instr_496 = [("body:9", "Pakistan Navy Ordinance 1963"), ("body:12", "Pakistan Navy Ordinance 1963"), ("body:14", "Industrial Relations Act, 2008"), ("body:14", "Industrial Relations Act, 2008"), ("sch1:6", "Official Secretes Act, 1923"), ("sch1:13", "Anti-Money Laundering Ordinance, 2007"), ("sch1:17", "Surrender of Illict Arm Act, 1991")] := by decide +kernel
theorem instr_496_defrefs : defRefFaults instr_496 = [] := by decide +kernel

-- ORD-XXIX-2002: National Commission For Human Development Ordinance, 2002
def instr_497_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Chairman", "def:Commission", "def:Director-General", "def:Fund", "def:Member", "def:Prescribed", "def:President", "def:Regulations", "def:Rules", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_497_defs : List String :=
  ["Chairman", "Commission", "Director-General", "Fund", "Member", "Prescribed", "President", "Regulations", "Rules", "staff"]
def instr_497_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:13", "12", 11), ("body:15", "14", 13)]
def instr_497_externalRefs : List (String × String × Nat) :=
  []
def instr_497_defRefs : List (String × String × Nat) :=
  []
def instr_497 : Instr :=
  { code := "ORD-XXIX-2002",
    title := "National Commission For Human Development Ordinance, 2002",
    year := 2002,
    sections := instr_497_sections,
    defs := instr_497_defs,
    internalRefs := instr_497_internalRefs,
    externalRefs := instr_497_externalRefs,
    defRefs := instr_497_defRefs }
theorem instr_497_internal : internalFaults instr_497 = [] := by decide +kernel
theorem instr_497_omitted : omittedRefFaults instr_497 = [] := by decide +kernel
theorem instr_497_external : externalFaults statuteIndex instr_497 = [] := by decide +kernel
theorem instr_497_defrefs : defRefFaults instr_497 = [] := by decide +kernel

-- ACT-XVI-2012: National Commission for Human Rights Act, 2012
def instr_498_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:armed forces", "def:Chairperson", "def:Commission", "def:Division concerned", "def:human rights", "def:member", "def:prescribed", "def:public servant"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] }]
def instr_498_defs : List String :=
  ["armed forces", "Chairperson", "Commission", "Division concerned", "human rights", "member", "prescribed", "public servant"]
def instr_498_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2), ("body:5", "4", 3), ("body:15", "14", 13), ("body:17", "13", 12), ("body:17", "16", 15), ("body:29", "3", 2), ("body:33", "8", 7), ("body:33", "29", 28), ("body:33", "26", 25)]
def instr_498_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:6", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:13", "ACT-V-1908", 108), ("body:13", "ACT-XLV-1860", 652), ("body:13", "ACT-XLV-1860", 652), ("body:13", "ACT-V-1898", 109), ("body:13", "ACT-V-1898", 109), ("body:13", "ACT-XLV-1860", 652), ("body:13", "ACT-V-1898", 109), ("body:31", "ACT-XLV-1860", 652)]
def instr_498_defRefs : List (String × String × Nat) :=
  []
def instr_498 : Instr :=
  { code := "ACT-XVI-2012",
    title := "National Commission for Human Rights Act, 2012",
    year := 2012,
    sections := instr_498_sections,
    defs := instr_498_defs,
    internalRefs := instr_498_internalRefs,
    externalRefs := instr_498_externalRefs,
    defRefs := instr_498_defRefs }
theorem instr_498_internal : internalFaults instr_498 = [] := by decide +kernel
theorem instr_498_omitted : omittedRefFaults instr_498 = [] := by decide +kernel
theorem instr_498_external : externalFaults statuteIndex instr_498 = [("body:6", "the Constitution of the Islamic Republic of Pakistan"), ("body:9", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_498_defrefs : defRefFaults instr_498 = [] := by decide +kernel

-- ACT-XL-2025: National Commission for Minorities Rights Act, 2025
def instr_499_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:Commission", "def:Chairperson", "def:Member", "def:Fund", "def:Government concerned", "def:human rights", "def:minorities", "def:Minorities rights", "def:Prescribed", "def:Regulations", "def:Rules", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] }]
def instr_499_defs : List String :=
  ["Commission", "Chairperson", "Member", "Fund", "Government concerned", "human rights", "minorities", "Minorities rights", "Prescribed", "Regulations", "Rules", "Secretary"]
def instr_499_internalRefs : List (String × String × Nat) :=
  []
def instr_499_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:10", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:21", "ACT-V-1908", 108), ("body:25", "ACT-V-2019-2", 743), ("body:27", "the Constitution", 962), ("body:29", "ACT-XLV-1860", 652)]
def instr_499_defRefs : List (String × String × Nat) :=
  []
def instr_499 : Instr :=
  { code := "ACT-XL-2025",
    title := "National Commission for Minorities Rights Act, 2025",
    year := 2025,
    sections := instr_499_sections,
    defs := instr_499_defs,
    internalRefs := instr_499_internalRefs,
    externalRefs := instr_499_externalRefs,
    defRefs := instr_499_defRefs }
theorem instr_499_internal : internalFaults instr_499 = [] := by decide +kernel
theorem instr_499_omitted : omittedRefFaults instr_499 = [] := by decide +kernel
theorem instr_499_external : externalFaults statuteIndex instr_499 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:10", "the Constitution of the Islamic Republic of Pakistan"), ("body:27", "the Constitution")] := by decide +kernel
theorem instr_499_defrefs : defRefFaults instr_499 = [] := by decide +kernel

-- ACT-XXXII-2017: National Commission on the Rights of Child Act, 2017
def instr_500_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Chairperson", "def:child", "def:child rights", "def:Commission", "def:member", "def:prescribed", "def:rules", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] }]
def instr_500_defs : List String :=
  ["Chairperson", "child", "child rights", "Commission", "member", "prescribed", "rules", "Secretary"]
def instr_500_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "14", 13), ("body:8", "7", 6), ("body:9", "8", 7), ("body:9", "5", 4), ("body:10", "5", 4)]
def instr_500_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-V-1908", 108)]
def instr_500_defRefs : List (String × String × Nat) :=
  []
def instr_500 : Instr :=
  { code := "ACT-XXXII-2017",
    title := "National Commission on the Rights of Child Act, 2017",
    year := 2017,
    sections := instr_500_sections,
    defs := instr_500_defs,
    internalRefs := instr_500_internalRefs,
    externalRefs := instr_500_externalRefs,
    defRefs := instr_500_defRefs }
theorem instr_500_internal : internalFaults instr_500 = [] := by decide +kernel
theorem instr_500_omitted : omittedRefFaults instr_500 = [] := by decide +kernel
theorem instr_500_external : externalFaults statuteIndex instr_500 = [] := by decide +kernel
theorem instr_500_defrefs : defRefFaults instr_500 = [] := by decide +kernel

-- ACT-VIII-2012: National Commission on the Status of Women Act, 2012
def instr_501_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Chairperson", "def:Commission", "def:girl", "def:Member", "def:prescribed", "def:Secretary", "def:women"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] }]
def instr_501_defs : List String :=
  ["Chairperson", "Commission", "girl", "Member", "prescribed", "Secretary", "women"]
def instr_501_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 4), ("body:2", "7", 7), ("body:2", "3", 2), ("body:2", "9", 9), ("body:5", "3", 2)]
def instr_501_externalRefs : List (String × String × Nat) :=
  [("body:11", "the Constitution", 962), ("body:11", "ACT-V-1908", 108), ("body:19", "ACT-XLV-1860", 652), ("body:23", "National Commission on the Status of Women Ordinance, 2000", 962), ("body:23", "ACT-X-1897", 287)]
def instr_501_defRefs : List (String × String × Nat) :=
  []
def instr_501 : Instr :=
  { code := "ACT-VIII-2012",
    title := "National Commission on the Status of Women Act, 2012",
    year := 2012,
    sections := instr_501_sections,
    defs := instr_501_defs,
    internalRefs := instr_501_internalRefs,
    externalRefs := instr_501_externalRefs,
    defRefs := instr_501_defRefs }
theorem instr_501_internal : internalFaults instr_501 = [] := by decide +kernel
theorem instr_501_omitted : omittedRefFaults instr_501 = [] := by decide +kernel
theorem instr_501_external : externalFaults statuteIndex instr_501 = [("body:11", "the Constitution"), ("body:23", "National Commission on the Status of Women Ordinance, 2000")] := by decide +kernel
theorem instr_501_defrefs : defRefFaults instr_501 = [] := by decide +kernel

-- ACT-XIX-2013: National Counter Terrorism Authority (NaCTA) Act, 2013
def instr_502_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Authority", "def:Board", "def:Chairman", "def:National Coordinator", "def:Deputy National Coordinator", "def:rules", "def:regulations", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_502_defs : List String :=
  ["Authority", "Board", "Chairman", "National Coordinator", "Deputy National Coordinator", "rules", "regulations", "prescribed"]
def instr_502_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "5", 4), ("body:2", "8", 7), ("body:10", "9", 8)]
def instr_502_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-XLV-1860", 652)]
def instr_502_defRefs : List (String × String × Nat) :=
  []
def instr_502 : Instr :=
  { code := "ACT-XIX-2013",
    title := "National Counter Terrorism Authority (NaCTA) Act, 2013",
    year := 2013,
    sections := instr_502_sections,
    defs := instr_502_defs,
    internalRefs := instr_502_internalRefs,
    externalRefs := instr_502_externalRefs,
    defRefs := instr_502_defRefs }
theorem instr_502_internal : internalFaults instr_502 = [] := by decide +kernel
theorem instr_502_omitted : omittedRefFaults instr_502 = [] := by decide +kernel
theorem instr_502_external : externalFaults statuteIndex instr_502 = [] := by decide +kernel
theorem instr_502_defrefs : defRefFaults instr_502 = [] := by decide +kernel

-- ORD-VIII-2000: National Database and Registration Authority Ordinance (NADRA), 2000
def instr_503_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Alien Registration Card", "def:Authority", "def:Card", "def:Chairman", "def:citizen", "def:emigrant", "def:foreigner", "def:member", "def:National Data Form", "def:National Database Organization", "def:National Identity Card", "def:Overseas Identity Card", "def:Pakistan Origin Card", "def:prescribed", "def:Registration Officer", "def:Registration Organization", "def:regulations", "def:rules", "def:things"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "26A", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "cl:(g)", "prov"] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "prov", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "41A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_503_defs : List String :=
  ["Alien Registration Card", "Authority", "Card", "Chairman", "citizen", "emigrant", "foreigner", "member", "National Data Form", "National Database Organization", "National Identity Card", "Overseas Identity Card", "Pakistan Origin Card", "prescribed", "Registration Officer", "Registration Organization", "regulations", "rules", "things"]
def instr_503_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 13), ("body:2", "3", 2), ("body:2", "14", 14), ("body:2", "12", 12), ("body:2", "11", 11), ("body:2", "35", 37), ("body:2", "37", 39), ("body:5", "6", 6), ("body:7", "5", 5), ("body:7", "6", 6), ("body:9", "17", 17), ("body:9", "18", 18), ("body:9", "30", 31), ("body:10", "9", 9), ("body:10", "9", 9), ("body:14", "10", 10), ("body:14", "11", 11), ("body:14", "12", 12), ("body:14", "13", 13), ("body:14", "5", 5), ("body:14", "6", 6), ("body:22", "7", 7), ("body:24", "35", 37), ("body:30", "17", 17), ("body:30", "18", 18), ("body:30", "5", 5), ("body:30", "22", 22), ("body:45", "40", 42)]
def instr_503_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1951", 591), ("body:2", "ORD-XVIII-1979", 202), ("body:2", "Census Ordinance, 1959", 962), ("body:2", "National Registration Act, 1973", 962), ("body:9", "National Registration Act, 1973", 962), ("body:9", "National Registration Act, 1973", 962), ("body:10", "National Registration Act, 1973", 962), ("body:10", "Ordinance or the National Registration Act, 1973", 962), ("body:13", "ACT-XXXI-1946", 279), ("body:25", "ACT-IX-1914", 436), ("body:27", "ORD-X-1961", 87), ("body:32", "ACT-V-1898", 109), ("body:32", "ACT-V-1898", 109), ("body:36", "ACT-XLV-1860", 652), ("body:37", "National Registration Act, 1973", 962), ("body:41", "National Registration Act, 1973", 962), ("body:41", "ACT-LXXI-1973", 102), ("body:41", "National Registration Act, 1973", 962), ("body:41A", "ACT-XXXI-1946", 279), ("body:41A", "ACT-LXXI-1973", 102), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:42", "ORD-XLIX-2001", 333), ("body:44", "National Registration Act, 1973", 962), ("body:48", "National Registration Act, 1973", 962), ("body:48", "National Registration Act, 1973", 962)]
def instr_503_defRefs : List (String × String × Nat) :=
  []
def instr_503 : Instr :=
  { code := "ORD-VIII-2000",
    title := "National Database and Registration Authority Ordinance (NADRA), 2000",
    year := 2000,
    sections := instr_503_sections,
    defs := instr_503_defs,
    internalRefs := instr_503_internalRefs,
    externalRefs := instr_503_externalRefs,
    defRefs := instr_503_defRefs }
theorem instr_503_internal : internalFaults instr_503 = [] := by decide +kernel
theorem instr_503_omitted : omittedRefFaults instr_503 = [] := by decide +kernel
theorem instr_503_external : externalFaults statuteIndex instr_503 = [("body:2", "Census Ordinance, 1959"), ("body:2", "National Registration Act, 1973"), ("body:9", "National Registration Act, 1973"), ("body:9", "National Registration Act, 1973"), ("body:10", "National Registration Act, 1973"), ("body:10", "Ordinance or the National Registration Act, 1973"), ("body:37", "National Registration Act, 1973"), ("body:41", "National Registration Act, 1973"), ("body:41", "National Registration Act, 1973"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:44", "National Registration Act, 1973"), ("body:48", "National Registration Act, 1973"), ("body:48", "National Registration Act, 1973")] := by decide +kernel
theorem instr_503_defrefs : defRefFaults instr_503 = [] := by decide +kernel

-- ACT-XIII-2011: National Defense University Act (NDU) , 2011
def instr_504_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "def:Academic Council", "def:Affiliated College or Institute", "def:Authority", "def:Chancellor", "def:Commandant", "def:College", "def:Commission", "def:Constituent College or Institute", "def:Dean", "def:Director-General", "def:Department", "def:Faculty", "def:Government", "def:National DEFENCE College", "def:prescribed", "def:President", "def:Representation Committees", "def:Review Panel", "def:Rules", "def:Senate", "def:Syndicate", "def:Teachers", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_504_defs : List String :=
  ["Academic Council", "Affiliated College or Institute", "Authority", "Chancellor", "Commandant", "College", "Commission", "Constituent College or Institute", "Dean", "Director-General", "Department", "Faculty", "Government", "National DEFENCE College", "prescribed", "President", "Representation Committees", "Review Panel", "Rules", "Senate", "Syndicate", "Teachers", "University", "University Teacher"]
def instr_504_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "10", 9), ("body:2", "23", 22), ("body:2", "8", 7), ("body:3", "15", 14), ("body:8", "23", 22), ("body:8", "17", 16), ("body:16", "23", 22), ("body:17", "25", 24), ("body:17", "26", 25), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "19", 18), ("body:23", "21", 20), ("body:26", "6", 5), ("body:39", "25", 24), ("body:39", "26", 25), ("body:41", "16", 15)]
def instr_504_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882), ("body:33", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:34", "ACT-XIX-1925", 734)]
def instr_504_defRefs : List (String × String × Nat) :=
  []
def instr_504 : Instr :=
  { code := "ACT-XIII-2011",
    title := "National Defense University Act (NDU) , 2011",
    year := 2011,
    sections := instr_504_sections,
    defs := instr_504_defs,
    internalRefs := instr_504_internalRefs,
    externalRefs := instr_504_externalRefs,
    defRefs := instr_504_defRefs }
theorem instr_504_internal : internalFaults instr_504 = [] := by decide +kernel
theorem instr_504_omitted : omittedRefFaults instr_504 = [] := by decide +kernel
theorem instr_504_external : externalFaults statuteIndex instr_504 = [("body:33", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_504_defrefs : defRefFaults instr_504 = [] := by decide +kernel

-- ORD-XXXIX-1980: National Development Volunteer Programme (Repeal) Ordinance, 1980
def instr_505_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_505_defs : List String :=
  []
def instr_505_internalRefs : List (String × String × Nat) :=
  []
def instr_505_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Development Volunteer Programme Act, 1973", 962)]
def instr_505_defRefs : List (String × String × Nat) :=
  []
def instr_505 : Instr :=
  { code := "ORD-XXXIX-1980",
    title := "National Development Volunteer Programme (Repeal) Ordinance, 1980",
    year := 1980,
    sections := instr_505_sections,
    defs := instr_505_defs,
    internalRefs := instr_505_internalRefs,
    externalRefs := instr_505_externalRefs,
    defRefs := instr_505_defRefs }
theorem instr_505_internal : internalFaults instr_505 = [] := by decide +kernel
theorem instr_505_omitted : omittedRefFaults instr_505 = [] := by decide +kernel
theorem instr_505_external : externalFaults statuteIndex instr_505 = [("body:2", "National Development Volunteer Programme Act, 1973")] := by decide +kernel
theorem instr_505_defrefs : defRefFaults instr_505 = [] := by decide +kernel

-- ACT-XXIV-2010: National Disaster Management (NDM) Act, 2010
def instr_506_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:affected area", "def:disaster", "def:disaster management", "def:District Authority", "def:District Plan", "def:Federal Government", "def:National Authority", "def:National Plan", "def:National Commission", "def:prescribed", "def:Provincial Authority", "def:Provincial Commission", "def:Provincial Plan"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] }]
def instr_506_defs : List String :=
  ["affected area", "disaster", "disaster management", "District Authority", "District Plan", "Federal Government", "National Authority", "National Plan", "National Commission", "prescribed", "Provincial Authority", "Provincial Commission", "Provincial Plan"]
def instr_506_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "21", 20), ("body:2", "8", 7), ("body:2", "10", 9), ("body:2", "3", 2), ("body:2", "15", 14), ("body:2", "13", 12), ("body:2", "17", 16), ("body:3", "8", 7), ("body:8", "3", 2), ("body:13", "3", 2), ("body:15", "3", 2), ("body:18", "13", 12)]
def instr_506_externalRefs : List (String × String × Nat) :=
  []
def instr_506_defRefs : List (String × String × Nat) :=
  []
def instr_506 : Instr :=
  { code := "ACT-XXIV-2010",
    title := "National Disaster Management (NDM) Act, 2010",
    year := 2010,
    sections := instr_506_sections,
    defs := instr_506_defs,
    internalRefs := instr_506_internalRefs,
    externalRefs := instr_506_externalRefs,
    defRefs := instr_506_defRefs }
theorem instr_506_internal : internalFaults instr_506 = [] := by decide +kernel
theorem instr_506_omitted : omittedRefFaults instr_506 = [] := by decide +kernel
theorem instr_506_external : externalFaults statuteIndex instr_506 = [] := by decide +kernel
theorem instr_506_defrefs : defRefFaults instr_506 = [] := by decide +kernel

-- ORD-XX-2002: National Education Foundation Ordinance, 2002
def instr_507_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Authority", "def:beneficiaries", "def:Board", "def:Chairperson", "def:Committee", "def:dependent", "def:disadvantaged group", "def:educationist", "def:Federal Administered Areas", "def:Foundation", "def:Fund", "def:Grant", "def:Government", "def:Loan", "def:Non-Governmental Organization", "def:prescribed", "def:regional office", "def:teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "cl:(a)", "expl", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "cl:(a)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "prov", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_507_defs : List String :=
  ["Authority", "beneficiaries", "Board", "Chairperson", "Committee", "dependent", "disadvantaged group", "educationist", "Federal Administered Areas", "Foundation", "Fund", "Grant", "Government", "Loan", "Non-Governmental Organization", "prescribed", "regional office", "teacher"]
def instr_507_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "12", 11), ("body:2", "3", 2), ("body:2", "10", 9), ("body:4", "2", 1)]
def instr_507_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLVI-1961", 895), ("body:2", "ACT-XXI-1860", 819), ("body:2", "ACT-II-1882", 882), ("body:2", "Companies Ordinance, 1984", 962), ("body:10", "ORD-X-1961", 87)]
def instr_507_defRefs : List (String × String × Nat) :=
  []
def instr_507 : Instr :=
  { code := "ORD-XX-2002",
    title := "National Education Foundation Ordinance, 2002",
    year := 2002,
    sections := instr_507_sections,
    defs := instr_507_defs,
    internalRefs := instr_507_internalRefs,
    externalRefs := instr_507_externalRefs,
    defRefs := instr_507_defRefs }
theorem instr_507_internal : internalFaults instr_507 = [] := by decide +kernel
theorem instr_507_omitted : omittedRefFaults instr_507 = [] := by decide +kernel
theorem instr_507_external : externalFaults statuteIndex instr_507 = [("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_507_defrefs : defRefFaults instr_507 = [] := by decide +kernel

-- ACT-XXX-2016: National Energy Efficiency and Conservation Act, 2016
def instr_508_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:accredited laboratory", "def:adverse energy and environment effect", "def:agriculture and livestock sector", "def:Authority", "def:Board", "def:buildings sector", "def:certified energy auditor", "def:designated agency", "def:designated consumer", "def:efficiency", "def:ENERCON", "def:energy", "def:energy audit", "def:energy conservation", "def:Energy Conservation Tribunal", "def:energy use assessment", "def:energy waste", "def:Government", "def:industrial sector", "def:Managing Director", "def:National Accreditation Body", "def:National Standards Body", "def:person", "def:pollution", "def:power sector", "def:prescribed", "def:project", "def:regulations", "def:rules", "def:sectors of economy", "def:standards", "def:transport sector"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] }]
def instr_508_defs : List String :=
  ["accredited laboratory", "adverse energy and environment effect", "agriculture and livestock sector", "Authority", "Board", "buildings sector", "certified energy auditor", "designated agency", "designated consumer", "efficiency", "ENERCON", "energy", "energy audit", "energy conservation", "Energy Conservation Tribunal", "energy use assessment", "energy waste", "Government", "industrial sector", "Managing Director", "National Accreditation Body", "National Standards Body", "person", "pollution", "power sector", "prescribed", "project", "regulations", "rules", "sectors of economy", "standards", "transport sector"]
def instr_508_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "3", 2), ("body:2", "19", 18), ("body:14", "13", 12), ("body:14", "13", 12), ("body:14", "13", 12), ("body:14", "15", 14), ("body:15", "10", 9), ("body:15", "10", 9), ("body:15", "10", 9), ("body:15", "10", 9), ("body:15", "10", 9), ("body:17", "18", 17), ("body:19", "17", 16), ("body:19", "18", 17)]
def instr_508_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 652), ("body:19", "ACT-V-1908", 108)]
def instr_508_defRefs : List (String × String × Nat) :=
  []
def instr_508 : Instr :=
  { code := "ACT-XXX-2016",
    title := "National Energy Efficiency and Conservation Act, 2016",
    year := 2016,
    sections := instr_508_sections,
    defs := instr_508_defs,
    internalRefs := instr_508_internalRefs,
    externalRefs := instr_508_externalRefs,
    defRefs := instr_508_defRefs }
theorem instr_508_internal : internalFaults instr_508 = [] := by decide +kernel
theorem instr_508_omitted : omittedRefFaults instr_508 = [] := by decide +kernel
theorem instr_508_external : externalFaults statuteIndex instr_508 = [] := by decide +kernel
theorem instr_508_defrefs : defRefFaults instr_508 = [] := by decide +kernel

-- ACT-VII-2025: National Excellence Institute Act, 2025
def instr_509_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:Commission", "def:constituent college", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:CAM Foundation", "def:Government", "def:Institute", "def:Institute Teacher", "def:Patron", "def:prescribed", "def:Principal", "def:Pro Vice-Chancellor", "def:Review Panel", "def:Search Committee", "def:Schedule", "def:Syndicate", "def:Teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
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
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_509_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Commission", "constituent college", "Dean", "Department", "Director", "Faculty", "CAM Foundation", "Government", "Institute", "Institute Teacher", "Patron", "prescribed", "Principal", "Pro Vice-Chancellor", "Review Panel", "Search Committee", "Schedule", "Syndicate", "Teachers", "Vice-Chancellor"]
def instr_509_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:3", "17", 16), ("body:10", "24", 23), ("body:19", "27", 26), ("body:19", "28", 27), ("body:28", "6", 5), ("body:41", "27", 26), ("body:41", "28", 27)]
def instr_509_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:2", "ACT-II-1882", 882), ("body:3", "Commission Act, 2002", 962), ("body:22", "ACT-II-1882", 882)]
def instr_509_defRefs : List (String × String × Nat) :=
  []
def instr_509 : Instr :=
  { code := "ACT-VII-2025",
    title := "National Excellence Institute Act, 2025",
    year := 2025,
    sections := instr_509_sections,
    defs := instr_509_defs,
    internalRefs := instr_509_internalRefs,
    externalRefs := instr_509_externalRefs,
    defRefs := instr_509_defRefs }
theorem instr_509_internal : internalFaults instr_509 = [] := by decide +kernel
theorem instr_509_omitted : omittedRefFaults instr_509 = [] := by decide +kernel
theorem instr_509_external : externalFaults statuteIndex instr_509 = [("body:3", "Commission Act, 2002")] := by decide +kernel
theorem instr_509_defrefs : defRefFaults instr_509 = [] := by decide +kernel

-- ACT-XXXVII-2024: National Forensics Agency Act, 2024
def instr_510_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "def:Agency", "def:alumni", "def:AI", "def:Board", "def:deep fake", "def:DG", "def:employee", "def:forensics services", "def:forensics material", "def:Government", "def:project", "def:prescribed", "def:rules", "def:regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_510_defs : List String :=
  ["Agency", "alumni", "AI", "Board", "deep fake", "DG", "employee", "forensics services", "forensics material", "Government", "project", "prescribed", "rules", "regulations"]
def instr_510_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5)]
def instr_510_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:2", "PO-X-1984", 755), ("body:4", "ACT-V-1898", 109), ("body:4", "Qanoon-e-Shahadat Order, 1984", 962), ("body:11", "ACT-XLV-1860", 652), ("body:16", "the Constitution", 962), ("body:16", "the Constitution", 962), ("body:16", "ORD-X-1961", 87), ("body:24", "ACT-X-2012", 338)]
def instr_510_defRefs : List (String × String × Nat) :=
  []
def instr_510 : Instr :=
  { code := "ACT-XXXVII-2024",
    title := "National Forensics Agency Act, 2024",
    year := 2024,
    sections := instr_510_sections,
    defs := instr_510_defs,
    internalRefs := instr_510_internalRefs,
    externalRefs := instr_510_externalRefs,
    defRefs := instr_510_defRefs }
theorem instr_510_internal : internalFaults instr_510 = [] := by decide +kernel
theorem instr_510_omitted : omittedRefFaults instr_510 = [] := by decide +kernel
theorem instr_510_external : externalFaults statuteIndex instr_510 = [("body:4", "Qanoon-e-Shahadat Order, 1984"), ("body:16", "the Constitution"), ("body:16", "the Constitution")] := by decide +kernel
theorem instr_510_defrefs : defRefFaults instr_510 = [] := by decide +kernel

-- ACT-VIII-1994: National Fund for Cultural Heritage Act, 1994
def instr_511_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Board", "def:Fund", "def:national heritage"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_511_defs : List String :=
  ["Board", "Fund", "national heritage"]
def instr_511_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "3", 2)]
def instr_511_externalRefs : List (String × String × Nat) :=
  [("body:7", "Income Tax Ordinance, 1979", 962), ("body:10", "National Fund for Cultural Heritage Ordinance, 1994", 962)]
def instr_511_defRefs : List (String × String × Nat) :=
  []
def instr_511 : Instr :=
  { code := "ACT-VIII-1994",
    title := "National Fund for Cultural Heritage Act, 1994",
    year := 1994,
    sections := instr_511_sections,
    defs := instr_511_defs,
    internalRefs := instr_511_internalRefs,
    externalRefs := instr_511_externalRefs,
    defRefs := instr_511_defRefs }
theorem instr_511_internal : internalFaults instr_511 = [] := by decide +kernel
theorem instr_511_omitted : omittedRefFaults instr_511 = [] := by decide +kernel
theorem instr_511_external : externalFaults statuteIndex instr_511 = [("body:7", "Income Tax Ordinance, 1979"), ("body:10", "National Fund for Cultural Heritage Ordinance, 1994")] := by decide +kernel
theorem instr_511_defrefs : defRefFaults instr_511 = [] := by decide +kernel

-- ACT-LXI-1973: National Guards Act, 1973
def instr_512_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "def:Board", "def:college", "def:commanding officer", "def:directorate of education", "def:Director-General", "def:district", "def:division", "def:employer", "def:enrolled", "def:Force", "def:independent company", "def:junior commissioned officer", "def:non-commissioned officer", "def:officer", "def:prescribed", "def:regulations", "def:rules", "def:unit"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := true, subs := [] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := true, subs := [] },
   { ctx := "body", label := "35", omitted := true, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "36A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "40A", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := true, subs := [] }]
def instr_512_defs : List String :=
  ["Board", "college", "commanding officer", "directorate of education", "Director-General", "district", "division", "employer", "enrolled", "Force", "independent company", "junior commissioned officer", "non-commissioned officer", "officer", "prescribed", "regulations", "rules", "unit"]
def instr_512_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:9", "8", 7), ("body:14", "13", 12), ("body:15", "2", 1), ("body:16", "2", 1), ("body:18", "16", 15), ("body:39", "19", 18)]
def instr_512_externalRefs : List (String × String × Nat) :=
  [("body:2", "Mujahid Force Ordinance, 1965", 962), ("body:18", "ACT-XXXIX-1952", 584), ("body:18", "ACT-XXXIX-1952", 584), ("body:18", "ACT-XXXIX-1952", 584), ("body:20", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:38", "ACT-V-1898", 109), ("body:39", "ACT-XXXIX-1952", 584), ("body:40A", "National Guards (Amendment) Act, 1975", 962)]
def instr_512_defRefs : List (String × String × Nat) :=
  []
def instr_512 : Instr :=
  { code := "ACT-LXI-1973",
    title := "National Guards Act, 1973",
    year := 1973,
    sections := instr_512_sections,
    defs := instr_512_defs,
    internalRefs := instr_512_internalRefs,
    externalRefs := instr_512_externalRefs,
    defRefs := instr_512_defRefs }
theorem instr_512_internal : internalFaults instr_512 = [] := by decide +kernel
theorem instr_512_omitted : omittedRefFaults instr_512 = [] := by decide +kernel
theorem instr_512_external : externalFaults statuteIndex instr_512 = [("body:2", "Mujahid Force Ordinance, 1965"), ("body:40A", "National Guards (Amendment) Act, 1975")] := by decide +kernel
theorem instr_512_defrefs : defRefFaults instr_512 = [] := by decide +kernel

-- ACT-XI-1991: National Highway Authority (NHA) Act, 1991
def instr_513_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(eb)", "cl:(f)", "cl:(fa)", "cl:(fb)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(la)", "cl:(lb)", "cl:(m)", "cl:(n)", "def:Auditor General", "def:Authority", "def:Board", "def:CDWP", "def:chief executive officer", "def:Council", "def:ECNEC", "def:executive member", "def:member", "def:motorway", "def:motorway link road", "def:National Highway", "def:Chairman", "def:Regulations", "def:road", "def:rules", "def:Schedule", "def:SOE Act", "def:strategic road"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "prov", "cl:(xiv)", "cl:(xv)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] }]
def instr_513_defs : List String :=
  ["Auditor General", "Authority", "Board", "CDWP", "chief executive officer", "Council", "ECNEC", "executive member", "member", "motorway", "motorway link road", "National Highway", "Chairman", "Regulations", "road", "rules", "Schedule", "SOE Act", "strategic road"]
def instr_513_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:10", "11", 10)]
def instr_513_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2023", 836), ("body:13", "ACT-LXX-1973", 805), ("body:15", "ACT-XLV-1860", 652), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:19", "ACT-IX-1914", 436), ("body:26", "ACT-I-1894", 409), ("body:33", "ACT-VII-2023", 836)]
def instr_513_defRefs : List (String × String × Nat) :=
  []
def instr_513 : Instr :=
  { code := "ACT-XI-1991",
    title := "National Highway Authority (NHA) Act, 1991",
    year := 1991,
    sections := instr_513_sections,
    defs := instr_513_defs,
    internalRefs := instr_513_internalRefs,
    externalRefs := instr_513_externalRefs,
    defRefs := instr_513_defRefs }
theorem instr_513_internal : internalFaults instr_513 = [] := by decide +kernel
theorem instr_513_omitted : omittedRefFaults instr_513 = [] := by decide +kernel
theorem instr_513_external : externalFaults statuteIndex instr_513 = [("body:17", "Industrial Relations Ordinance, 1969"), ("body:17", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_513_defrefs : defRefFaults instr_513 = [] := by decide +kernel

-- ORD-XL-2000: National Highways Safety Ordinance, 2000
def instr_514_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)", "cl:(l)", "cl:(li)", "cl:(lii)", "cl:(liii)", "cl:(liv)", "cl:(lv)", "cl:(lvii)", "cl:(lix)", "cl:(lxi)", "cl:(lxii)", "cl:(lxiv)", "cl:(lxv)", "ss:(2)", "def:ambulance", "def:animal drawn vehicle", "def:axle weight", "def:bicycle'", "def:board", "def:carriage-way", "def:certificate of registration", "def:contract carriage", "def:cycle tract", "def:delivery vehicle", "def:driver", "def:fares", "def:footpath", "def:good", "def:goods vehicles", "def:Government", "def:gross vehicle weight", "def:heavy transport vehicle", "def:intersection", "def:invalid carriage", "def:laden weight", "def:Lane", "def:level crossing", "def:licence", "def:licensing authority", "def:light transport vehicle", "def:locomotive", "def:moped", "def:motor cab", "def:motor car", "def:motor cycle", "def:motor rickshaw", "def:motor vehicle", "def:motorway", "def:national highway", "def:owner", "def:parking", "def:passenger", "def:pedestrians crossing", "def:patrol post", "def:permit", "def:police officer", "def:prescribed", "def:private carrier", "def:public carrier", "def:public service vehicle", "def:registered laden weight", "def:registering authority", "def:road", "def:road marking", "def:road sign", "def:road vehicle", "def:Schedule", "def:shoulder", "def:signal", "def:single axle weight", "def:stage carrier", "def:tandem axle weight", "def:tractor", "def:traffic signs", "def:trailer", "def:transport vehicle", "def:tridem axle weight", "def:tyre pressure", "def:unladen weight", "def:weigh station", "def:weight"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "ss:(8)", "ss:(9)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(8)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(3)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/e", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/f", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/g", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/h", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/i", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/j", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/9", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/10", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/3", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch2", label := "sectionIII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIV", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := [] },
   { ctx := "sch4", label := "2", omitted := false, subs := [] },
   { ctx := "sch4", label := "3", omitted := false, subs := [] },
   { ctx := "sch4", label := "4", omitted := false, subs := [] },
   { ctx := "sch4", label := "5", omitted := false, subs := [] },
   { ctx := "sch4", label := "6", omitted := false, subs := [] },
   { ctx := "sch4", label := "7", omitted := false, subs := [] },
   { ctx := "sch4", label := "8", omitted := false, subs := [] },
   { ctx := "sch4", label := "9", omitted := false, subs := [] },
   { ctx := "sch4", label := "10", omitted := false, subs := [] },
   { ctx := "sch5", label := "1", omitted := false, subs := [] },
   { ctx := "sch5", label := "2", omitted := false, subs := [] },
   { ctx := "sch5", label := "3", omitted := false, subs := [] },
   { ctx := "sch5", label := "4", omitted := false, subs := [] },
   { ctx := "sch5", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch7", label := "1", omitted := false, subs := [] },
   { ctx := "sch7", label := "2", omitted := false, subs := [] },
   { ctx := "sch7", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch7", label := "4", omitted := false, subs := [] },
   { ctx := "sch7", label := "5", omitted := false, subs := [] },
   { ctx := "sch7", label := "6", omitted := false, subs := [] },
   { ctx := "sch7", label := "7", omitted := false, subs := [] },
   { ctx := "sch7", label := "8", omitted := false, subs := [] },
   { ctx := "sch7", label := "9", omitted := false, subs := [] },
   { ctx := "sch7", label := "10", omitted := false, subs := [] },
   { ctx := "sch7", label := "11", omitted := false, subs := [] },
   { ctx := "sch7", label := "12", omitted := false, subs := [] },
   { ctx := "sch7", label := "14", omitted := false, subs := [] },
   { ctx := "sch7", label := "15", omitted := false, subs := [] },
   { ctx := "sch7", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch7", label := "17", omitted := false, subs := [] },
   { ctx := "sch7", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch7", label := "20", omitted := false, subs := [] },
   { ctx := "sch7", label := "21", omitted := false, subs := [] },
   { ctx := "sch7", label := "22", omitted := false, subs := [] },
   { ctx := "sch7", label := "23", omitted := false, subs := [] },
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
   { ctx := "sch8", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch8", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch8", label := "15", omitted := false, subs := [] },
   { ctx := "sch8", label := "16", omitted := false, subs := [] },
   { ctx := "sch8", label := "17", omitted := false, subs := [] },
   { ctx := "sch8", label := "18", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := [] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch7", label := "partI", omitted := false, subs := [] },
   { ctx := "sch7", label := "partII", omitted := false, subs := [] },
   { ctx := "sch7", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/126", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/127", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/128", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/129", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/130", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/131", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/132", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/133", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/134", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/135", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/136", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/137", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/138", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/139", omitted := false, subs := [] },
   { ctx := "sch7", label := "partV/140", omitted := false, subs := [] },
   { ctx := "sch7", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch8", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch8", label := "partII", omitted := false, subs := [] },
   { ctx := "sch8", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch8", label := "partII/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch8", label := "partII/x", omitted := false, subs := ["cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)"] },
   { ctx := "sch8", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch8", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch8", label := "partII/c", omitted := false, subs := ["cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xiv)", "cl:(xlvi)", "cl:(xlix)"] },
   { ctx := "sch8", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch8", label := "partIII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch8", label := "partIII/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch8", label := "partIII/x", omitted := false, subs := ["cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)"] },
   { ctx := "sch8", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch8", label := "partIV/1", omitted := false, subs := [] },
   { ctx := "sch8", label := "partIV/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch8", label := "partIV/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)"] },
   { ctx := "sch8", label := "partV", omitted := false, subs := [] },
   { ctx := "sch8", label := "partV/1", omitted := false, subs := [] },
   { ctx := "sch8", label := "partV/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch8", label := "partV/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch8", label := "partV/x", omitted := false, subs := ["cl:(xi)"] },
   { ctx := "sch8", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch8", label := "partVII", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/1", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/2", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch8", label := "partVII/3", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/4", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/5", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/6", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/7", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/8", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/9", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/10", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/11", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/12", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/13", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/14", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/15", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/16", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/17", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/18", omitted := false, subs := [] },
   { ctx := "sch8", label := "partVII/19", omitted := false, subs := [] },
   { ctx := "sch9", label := "1", omitted := false, subs := [] },
   { ctx := "sch9", label := "2", omitted := false, subs := [] },
   { ctx := "sch9", label := "3", omitted := false, subs := [] },
   { ctx := "sch9", label := "4", omitted := false, subs := [] },
   { ctx := "sch10", label := "1", omitted := false, subs := [] },
   { ctx := "sch10", label := "2", omitted := false, subs := [] },
   { ctx := "sch10", label := "3", omitted := false, subs := [] },
   { ctx := "sch10", label := "4", omitted := false, subs := [] },
   { ctx := "sch10", label := "5", omitted := false, subs := [] },
   { ctx := "sch10", label := "6", omitted := false, subs := [] },
   { ctx := "sch10", label := "7", omitted := false, subs := [] },
   { ctx := "sch10", label := "8", omitted := false, subs := [] },
   { ctx := "sch10", label := "9", omitted := false, subs := [] },
   { ctx := "sch10", label := "10", omitted := false, subs := [] },
   { ctx := "sch10", label := "11", omitted := false, subs := [] },
   { ctx := "sch10", label := "12", omitted := false, subs := [] },
   { ctx := "sch10", label := "13", omitted := false, subs := [] },
   { ctx := "sch10", label := "14", omitted := false, subs := [] },
   { ctx := "sch10", label := "15", omitted := false, subs := [] },
   { ctx := "sch10", label := "16", omitted := false, subs := [] },
   { ctx := "sch10", label := "17", omitted := false, subs := [] },
   { ctx := "sch10", label := "18", omitted := false, subs := [] },
   { ctx := "sch10", label := "19", omitted := false, subs := [] },
   { ctx := "sch11", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch11", label := "2", omitted := false, subs := [] },
   { ctx := "sch11", label := "3", omitted := false, subs := [] },
   { ctx := "sch11", label := "4", omitted := false, subs := [] },
   { ctx := "sch11", label := "5", omitted := false, subs := [] },
   { ctx := "sch11", label := "6", omitted := false, subs := [] },
   { ctx := "sch11", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch11", label := "8", omitted := false, subs := [] },
   { ctx := "sch11", label := "9", omitted := false, subs := [] },
   { ctx := "sch11", label := "10", omitted := false, subs := [] },
   { ctx := "sch11", label := "11", omitted := false, subs := [] },
   { ctx := "sch11", label := "12", omitted := false, subs := [] },
   { ctx := "sch11", label := "13", omitted := false, subs := [] },
   { ctx := "sch11", label := "14", omitted := false, subs := [] },
   { ctx := "sch11", label := "15", omitted := false, subs := [] },
   { ctx := "sch11", label := "16", omitted := false, subs := [] },
   { ctx := "sch11", label := "17", omitted := false, subs := [] },
   { ctx := "sch11", label := "18", omitted := false, subs := [] },
   { ctx := "sch11", label := "19", omitted := false, subs := [] },
   { ctx := "sch11", label := "20", omitted := false, subs := [] },
   { ctx := "sch11", label := "21", omitted := false, subs := [] },
   { ctx := "sch11", label := "22", omitted := false, subs := [] },
   { ctx := "sch11", label := "23", omitted := false, subs := [] },
   { ctx := "sch11", label := "24", omitted := false, subs := [] },
   { ctx := "sch11", label := "25", omitted := false, subs := [] },
   { ctx := "sch11", label := "26", omitted := false, subs := [] },
   { ctx := "sch11", label := "27", omitted := false, subs := [] },
   { ctx := "sch11", label := "28", omitted := false, subs := [] },
   { ctx := "sch11", label := "29", omitted := false, subs := [] },
   { ctx := "sch11", label := "31", omitted := false, subs := [] },
   { ctx := "sch11", label := "32", omitted := false, subs := [] },
   { ctx := "sch11", label := "33", omitted := false, subs := [] },
   { ctx := "sch11", label := "34", omitted := false, subs := [] },
   { ctx := "sch11", label := "35", omitted := false, subs := [] },
   { ctx := "sch11", label := "36", omitted := false, subs := [] },
   { ctx := "sch11", label := "37", omitted := false, subs := [] },
   { ctx := "sch11", label := "38", omitted := false, subs := [] },
   { ctx := "sch11", label := "39", omitted := false, subs := [] },
   { ctx := "sch11", label := "40", omitted := false, subs := [] },
   { ctx := "sch11", label := "41", omitted := false, subs := [] },
   { ctx := "sch11", label := "42", omitted := false, subs := [] },
   { ctx := "sch11", label := "44", omitted := false, subs := [] },
   { ctx := "sch11", label := "45", omitted := false, subs := [] },
   { ctx := "sch11", label := "46", omitted := false, subs := [] },
   { ctx := "sch11", label := "47", omitted := false, subs := [] },
   { ctx := "sch11", label := "48", omitted := false, subs := [] },
   { ctx := "sch11", label := "49", omitted := false, subs := [] },
   { ctx := "sch11", label := "50", omitted := false, subs := [] },
   { ctx := "sch11", label := "51", omitted := false, subs := [] },
   { ctx := "sch11", label := "52", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/14", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch12", label := "partI/15", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/16", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/17", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/18", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/19", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/20", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/21", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/22", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/23", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/24", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/25", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/26", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/27", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/28", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/29", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/30", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/31", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/32", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/33", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/34", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/35", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/36", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/37", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/38", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/39", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/40", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/41", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/42", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch12", label := "partII/15", omitted := false, subs := [] }]
def instr_514_defs : List String :=
  ["ambulance", "animal drawn vehicle", "axle weight", "bicycle'", "board", "carriage-way", "certificate of registration", "contract carriage", "cycle tract", "delivery vehicle", "driver", "fares", "footpath", "good", "goods vehicles", "Government", "gross vehicle weight", "heavy transport vehicle", "intersection", "invalid carriage", "laden weight", "Lane", "level crossing", "licence", "licensing authority", "light transport vehicle", "locomotive", "moped", "motor cab", "motor car", "motor cycle", "motor rickshaw", "motor vehicle", "motorway", "national highway", "owner", "parking", "passenger", "pedestrians crossing", "patrol post", "permit", "police officer", "prescribed", "private carrier", "public carrier", "public service vehicle", "registered laden weight", "registering authority", "road", "road marking", "road sign", "road vehicle", "Schedule", "shoulder", "signal", "single axle weight", "stage carrier", "tandem axle weight", "tractor", "traffic signs", "trailer", "transport vehicle", "tridem axle weight", "tyre pressure", "unladen weight", "weigh station", "weight"]
def instr_514_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:5", "3", 2), ("body:5", "4", 3), ("body:5", "3", 2), ("body:5", "4", 3), ("body:6", "4", 3), ("body:6", "4", 3), ("body:8", "7", 6), ("body:8", "6", 5), ("body:11", "4", 3), ("body:11", "6", 5), ("body:12", "10", 9), ("body:12", "11", 10), ("body:16", "15", 14), ("body:18", "19", 18), ("body:18", "21", 20), ("body:18", "35", 34), ("body:18", "36", 35), ("body:19", "21", 20), ("body:19", "35", 34), ("body:19", "36", 35), ("body:19", "38", 37), ("body:21", "19", 18), ("body:24", "25", 24), ("body:24", "20", 19), ("body:25", "29", 28), ("body:25", "20", 19), ("body:31", "23", 22), ("body:31", "29", 28), ("body:31", "30", 29), ("body:31", "34", 33), ("body:31", "34", 33), ("body:34", "35", 34), ("body:34", "18", 17), ("body:35", "19", 18), ("body:38", "33", 32), ("body:38", "34", 33), ("body:42", "46", 45), ("body:44", "43", 42), ("body:45", "46", 45), ("body:64", "41", 40), ("body:71", "60", 59), ("body:71", "65", 64), ("body:71", "66", 65), ("body:71", "67", 66), ("body:71", "68", 67), ("body:71", "69", 68), ("body:71", "70", 69), ("body:76", "59", 58), ("body:76", "61", 60), ("body:78", "64", 63), ("body:83", "27", 26), ("body:83", "41", 40), ("body:83", "51", 50), ("body:83", "67", 66), ("body:83", "68", 67), ("body:83", "69", 68), ("body:83", "70", 69), ("body:83", "71", 70), ("body:83", "72", 71), ("body:83", "73", 72), ("body:83", "74", 73), ("body:83", "75", 74), ("body:83", "76", 75), ("body:83", "78", 77), ("body:84", "79", 78), ("body:87", "41", 40), ("body:89", "79", 78), ("body:89", "87", 86), ("sch4:10", "86", 85), ("sch4:10", "11", 10)]
def instr_514_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XI-1991", 512), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXI-1860", 819), ("body:2", "ORD-XIX-1965", 738), ("body:88", "ACT-V-1898", 109), ("body:90", "ACT-V-1898", 109), ("body:90", "ACT-V-1861", 689), ("body:90", "ACT-V-1861", 689), ("body:90", "ACT-V-1898", 109), ("body:92", "ACT-V-1861", 689), ("body:94", "ACT-V-1898", 109)]
def instr_514_defRefs : List (String × String × Nat) :=
  []
def instr_514 : Instr :=
  { code := "ORD-XL-2000",
    title := "National Highways Safety Ordinance, 2000",
    year := 2000,
    sections := instr_514_sections,
    defs := instr_514_defs,
    internalRefs := instr_514_internalRefs,
    externalRefs := instr_514_externalRefs,
    defRefs := instr_514_defRefs }
theorem instr_514_internal : internalFaults instr_514 = [] := by decide +kernel
theorem instr_514_omitted : omittedRefFaults instr_514 = [] := by decide +kernel
theorem instr_514_external : externalFaults statuteIndex instr_514 = [("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_514_defrefs : defRefFaults instr_514 = [] := by decide +kernel

-- ACT-XVII-2022: National Information Technology Board (NITB) Act, 2022
def instr_515_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:NITB", "def:certification", "def:Chairman", "def:CEO", "def:data", "def:division concerned", "def:erstwhile NITB", "def:Fund", "def:IT", "def:member", "def:prescribed", "def:regulations", "def:rules", "def:standardization"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_515_defs : List String :=
  ["NITB", "certification", "Chairman", "CEO", "data", "division concerned", "erstwhile NITB", "Fund", "IT", "member", "prescribed", "regulations", "rules", "standardization"]
def instr_515_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:7", "8", 7)]
def instr_515_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-LXXI-1973", 102), ("body:15", "ACT-V-2019-2", 743), ("body:18", "ORD-X-1961", 87), ("body:27", "ACT-X-2012", 338), ("body:28", "ACT-XLV-1860", 652)]
def instr_515_defRefs : List (String × String × Nat) :=
  []
def instr_515 : Instr :=
  { code := "ACT-XVII-2022",
    title := "National Information Technology Board (NITB) Act, 2022",
    year := 2022,
    sections := instr_515_sections,
    defs := instr_515_defs,
    internalRefs := instr_515_internalRefs,
    externalRefs := instr_515_externalRefs,
    defRefs := instr_515_defRefs }
theorem instr_515_internal : internalFaults instr_515 = [] := by decide +kernel
theorem instr_515_omitted : omittedRefFaults instr_515 = [] := by decide +kernel
theorem instr_515_external : externalFaults statuteIndex instr_515 = [] := by decide +kernel
theorem instr_515_defrefs : defRefFaults instr_515 = [] := by decide +kernel

-- ORD-I-1979: National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979
def instr_516_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Chairman", "def:Executive Director", "def:Governing Body", "def:Institute", "def:Trust"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] }]
def instr_516_defs : List String :=
  ["Chairman", "Executive Director", "Governing Body", "Institute", "Trust"]
def instr_516_internalRefs : List (String × String × Nat) :=
  []
def instr_516_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819), ("body:14", "ORD-X-1961", 87), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:17", "Industrial Relations Ordinance 1969", 962)]
def instr_516_defRefs : List (String × String × Nat) :=
  []
def instr_516 : Instr :=
  { code := "ORD-I-1979",
    title := "National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979",
    year := 1979,
    sections := instr_516_sections,
    defs := instr_516_defs,
    internalRefs := instr_516_internalRefs,
    externalRefs := instr_516_externalRefs,
    defRefs := instr_516_defRefs }
theorem instr_516_internal : internalFaults instr_516 = [] := by decide +kernel
theorem instr_516_omitted : omittedRefFaults instr_516 = [] := by decide +kernel
theorem instr_516_external : externalFaults statuteIndex instr_516 = [("body:17", "Industrial Relations Ordinance, 1969"), ("body:17", "Industrial Relations Ordinance 1969")] := by decide +kernel
theorem instr_516_defrefs : defRefFaults instr_516 = [] := by decide +kernel

-- ORD-III-1979: National Institute of Electronics Ordinance, 1979
def instr_517_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:Director", "def:Director General", "def:Division", "def:electronic components", "def:electronic equipment", "def:electronic industry", "def:electronics", "def:Governing Body", "def:Institute", "def:Laboratory", "def:Member", "def:standardization"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] }]
def instr_517_defs : List String :=
  ["Director", "Director General", "Division", "electronic components", "electronic equipment", "electronic industry", "electronics", "Governing Body", "Institute", "Laboratory", "Member", "standardization"]
def instr_517_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_517_externalRefs : List (String × String × Nat) :=
  [("body:11", "ORD-X-1961", 87), ("body:16", "Industrial Relations Ordinance, 1969", 962)]
def instr_517_defRefs : List (String × String × Nat) :=
  []
def instr_517 : Instr :=
  { code := "ORD-III-1979",
    title := "National Institute of Electronics Ordinance, 1979",
    year := 1979,
    sections := instr_517_sections,
    defs := instr_517_defs,
    internalRefs := instr_517_internalRefs,
    externalRefs := instr_517_externalRefs,
    defRefs := instr_517_defRefs }
theorem instr_517_internal : internalFaults instr_517 = [] := by decide +kernel
theorem instr_517_omitted : omittedRefFaults instr_517 = [] := by decide +kernel
theorem instr_517_external : externalFaults statuteIndex instr_517 = [("body:16", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_517_defrefs : defRefFaults instr_517 = [] := by decide +kernel

-- ORD-LIV-2002: National Institute of Folk and Traditional Heritage (Lok Virsa), Ordinance, 2002
def instr_518_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Board", "def:Chairman", "def:Executive committee", "def:Executive Director", "def:Fund", "def:Institute", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_518_defs : List String :=
  ["Board", "Chairman", "Executive committee", "Executive Director", "Fund", "Institute", "regulations", "rules"]
def instr_518_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5)]
def instr_518_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 652)]
def instr_518_defRefs : List (String × String × Nat) :=
  []
def instr_518 : Instr :=
  { code := "ORD-LIV-2002",
    title := "National Institute of Folk and Traditional Heritage (Lok Virsa), Ordinance, 2002",
    year := 2002,
    sections := instr_518_sections,
    defs := instr_518_defs,
    internalRefs := instr_518_internalRefs,
    externalRefs := instr_518_externalRefs,
    defRefs := instr_518_defRefs }
theorem instr_518_internal : internalFaults instr_518 = [] := by decide +kernel
theorem instr_518_omitted : omittedRefFaults instr_518 = [] := by decide +kernel
theorem instr_518_external : externalFaults statuteIndex instr_518 = [] := by decide +kernel
theorem instr_518_defrefs : defRefFaults instr_518 = [] := by decide +kernel

-- ACT-XIII-2021: National Institute of Health (Re-organization) Act, 2021.
def instr_519_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:Board", "def:center", "def:Chairperson", "def:Chief Executive Officer", "def:Chief Financial Officer", "def:confidential national data", "def:Executive Director", "def:Institute", "def:NIH", "def:prescribed", "def:rules", "def:regulations", "def:unit"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2A)", "cl:(f)", "ss:(2B)", "prov", "ss:(2C)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_519_defs : List String :=
  ["Board", "center", "Chairperson", "Chief Executive Officer", "Chief Financial Officer", "confidential national data", "Executive Director", "Institute", "NIH", "prescribed", "rules", "regulations", "unit"]
def instr_519_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "4", 3), ("body:2", "22", 22), ("body:2", "4", 3), ("body:2", "3", 2), ("body:6", "5", 4), ("body:6", "2", 1), ("body:6", "2", 1), ("body:10A", "4", 3), ("body:22", "10A", 10)]
def instr_519_externalRefs : List (String × String × Nat) :=
  [("body:8", "Drugs Ordinance, 1976", 962), ("body:21", "ORD-X-1961", 87), ("body:25", "Industrial Relations Ordinance, 1969", 962), ("body:28", "ACT-LXXI-1973", 102), ("body:33", "National Institute of Health Ordinance, 1980", 962), ("body:33", "Pakistan Health Research Council Act, 2016", 962)]
def instr_519_defRefs : List (String × String × Nat) :=
  []
def instr_519 : Instr :=
  { code := "ACT-XIII-2021",
    title := "National Institute of Health (Re-organization) Act, 2021.",
    year := 2021,
    sections := instr_519_sections,
    defs := instr_519_defs,
    internalRefs := instr_519_internalRefs,
    externalRefs := instr_519_externalRefs,
    defRefs := instr_519_defRefs }
theorem instr_519_internal : internalFaults instr_519 = [] := by decide +kernel
theorem instr_519_omitted : omittedRefFaults instr_519 = [] := by decide +kernel
theorem instr_519_external : externalFaults statuteIndex instr_519 = [("body:8", "Drugs Ordinance, 1976"), ("body:25", "Industrial Relations Ordinance, 1969"), ("body:33", "National Institute of Health Ordinance, 1980"), ("body:33", "Pakistan Health Research Council Act, 2016")] := by decide +kernel
theorem instr_519_defrefs : defRefFaults instr_519 = [] := by decide +kernel

-- ACT-III-2007: National Institute of Oceanography Act, 2007
def instr_520_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "def:Board", "def:Director General", "def:Executive Committee", "def:Government", "def:Institute", "def:Maritime Zone", "def:Member", "def:prescribed", "def:President", "def:regulations", "def:rules", "def:Technical Advisory Committee"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_520_defs : List String :=
  ["Board", "Director General", "Executive Committee", "Government", "Institute", "Maritime Zone", "Member", "prescribed", "President", "regulations", "rules", "Technical Advisory Committee"]
def instr_520_internalRefs : List (String × String × Nat) :=
  [("body:8", "6", 5), ("body:12", "8", 7), ("body:15", "25", 24)]
def instr_520_externalRefs : List (String × String × Nat) :=
  [("body:26", "ORD-XLIX-2001", 333), ("body:27", "Industrial Relational Ordinance, 2002", 962)]
def instr_520_defRefs : List (String × String × Nat) :=
  []
def instr_520 : Instr :=
  { code := "ACT-III-2007",
    title := "National Institute of Oceanography Act, 2007",
    year := 2007,
    sections := instr_520_sections,
    defs := instr_520_defs,
    internalRefs := instr_520_internalRefs,
    externalRefs := instr_520_externalRefs,
    defRefs := instr_520_defRefs }
theorem instr_520_internal : internalFaults instr_520 = [] := by decide +kernel
theorem instr_520_omitted : omittedRefFaults instr_520 = [] := by decide +kernel
theorem instr_520_external : externalFaults statuteIndex instr_520 = [("body:27", "Industrial Relational Ordinance, 2002")] := by decide +kernel
theorem instr_520_defrefs : defRefFaults instr_520 = [] := by decide +kernel

-- ACT-VI-2025: National Institute of Technology Act, 2025
def instr_521_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Academic Council", "def:Authority", "def:Board", "def:Board of Directors", "def:Chancellor", "def:Commission", "def:School", "def:Controller of Examinations", "def:Dean", "def:Department", "def:Director", "def:Government", "def:NIT", "def:Institute teacher", "def:prescribed", "def:Principal", "def:Professor Emeritus", "def:Registrar", "def:registered graduate", "def:Representation Committees", "def:Review Panel", "def:Schedule", "def:Search Committer", "def:sponsoring company", "def:rules", "def:Syndicate", "def:teachers", "def:Treasurer", "def:Pro-Vice-Chancellor", "def:Vice-Chanceller"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(6)", "ss:(7)"] }]
def instr_521_defs : List String :=
  ["Academic Council", "Authority", "Board", "Board of Directors", "Chancellor", "Commission", "School", "Controller of Examinations", "Dean", "Department", "Director", "Government", "NIT", "Institute teacher", "prescribed", "Principal", "Professor Emeritus", "Registrar", "registered graduate", "Representation Committees", "Review Panel", "Schedule", "Search Committer", "sponsoring company", "rules", "Syndicate", "teachers", "Treasurer", "Pro-Vice-Chancellor", "Vice-Chanceller"]
def instr_521_internalRefs : List (String × String × Nat) :=
  [("body:2", "22", 21), ("body:10", "23", 22), ("body:10", "23", 22), ("body:23", "30", 28), ("body:23", "8", 7), ("body:23", "10", 9), ("body:24", "27", 26), ("body:24", "29", 29), ("body:26", "30", 28), ("body:29", "23", 22), ("body:29", "26", 25), ("body:29", "28", 27), ("body:33", "6", 5), ("body:46", "32", 31), ("body:46", "33", 32)]
def instr_521_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:2", "ACT-XIX-2017", 113), ("body:3", "ORD-LIII-2002", 311), ("body:3", "the Constitution", 962), ("body:27", "ACT-II-1882", 882), ("body:37", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:37", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_521_defRefs : List (String × String × Nat) :=
  []
def instr_521 : Instr :=
  { code := "ACT-VI-2025",
    title := "National Institute of Technology Act, 2025",
    year := 2025,
    sections := instr_521_sections,
    defs := instr_521_defs,
    internalRefs := instr_521_internalRefs,
    externalRefs := instr_521_externalRefs,
    defRefs := instr_521_defRefs }
theorem instr_521_internal : internalFaults instr_521 = [] := by decide +kernel
theorem instr_521_omitted : omittedRefFaults instr_521 = [] := by decide +kernel
theorem instr_521_external : externalFaults statuteIndex instr_521 = [("body:3", "the Constitution"), ("body:37", "the Constitution of the Islamic Republic of Pakistan"), ("body:37", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_521_defrefs : defRefFaults instr_521 = [] := by decide +kernel

-- ORD-XXXVII-2000: National Insurance Corporation (Reorganization) Ordinance, 2000
def instr_522_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "def:Company", "def:Corporation", "def:effective date"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_522_defs : List String :=
  ["Company", "Corporation", "effective date"]
def instr_522_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_522_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "National Insurance Corporation Act, 1976", 962), ("body:2", "Insurance Act, 1938", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "Insurance Ordinance 2000", 962), ("body:9", "National Insurance Corporation Act, 1976", 962)]
def instr_522_defRefs : List (String × String × Nat) :=
  []
def instr_522 : Instr :=
  { code := "ORD-XXXVII-2000",
    title := "National Insurance Corporation (Reorganization) Ordinance, 2000",
    year := 2000,
    sections := instr_522_sections,
    defs := instr_522_defs,
    internalRefs := instr_522_internalRefs,
    externalRefs := instr_522_externalRefs,
    defRefs := instr_522_defRefs }
theorem instr_522_internal : internalFaults instr_522 = [] := by decide +kernel
theorem instr_522_omitted : omittedRefFaults instr_522 = [] := by decide +kernel
theorem instr_522_external : externalFaults statuteIndex instr_522 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "National Insurance Corporation Act, 1976"), ("body:2", "Insurance Act, 1938"), ("body:5", "Companies Ordinance, 1984"), ("body:6", "Insurance Ordinance 2000"), ("body:9", "National Insurance Corporation Act, 1976")] := by decide +kernel
theorem instr_522_defrefs : defRefFaults instr_522 = [] := by decide +kernel

-- ORD-VII-1965: National Investment (Unit) Trust Ordinance, 1965
def instr_523_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "def:Management Company", "def:rules", "def:Trust", "def:Trustee", "def:Trust Deed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_523_defs : List String :=
  ["Management Company", "rules", "Trust", "Trustee", "Trust Deed"]
def instr_523_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3)]
def instr_523_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ORD-XIX-1949", 490), ("body:5", "ACT-II-1882", 882), ("body:5", "Insurance Act, 1938", 962), ("body:5", "Companies Act, 1913", 962), ("body:8", "ACT-XVIII-1891", 48)]
def instr_523_defRefs : List (String × String × Nat) :=
  []
def instr_523 : Instr :=
  { code := "ORD-VII-1965",
    title := "National Investment (Unit) Trust Ordinance, 1965",
    year := 1965,
    sections := instr_523_sections,
    defs := instr_523_defs,
    internalRefs := instr_523_internalRefs,
    externalRefs := instr_523_externalRefs,
    defRefs := instr_523_defRefs }
theorem instr_523_internal : internalFaults instr_523 = [] := by decide +kernel
theorem instr_523_omitted : omittedRefFaults instr_523 = [] := by decide +kernel
theorem instr_523_external : externalFaults statuteIndex instr_523 = [("body:2", "Companies Act, 1913"), ("body:5", "Insurance Act, 1938"), ("body:5", "Companies Act, 1913")] := by decide +kernel
theorem instr_523_defrefs : defRefFaults instr_523 = [] := by decide +kernel

-- ORD-LXXI-2002: National Judicial (Policy Making) Committee Ordinance, 2002
def instr_524_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Commission", "def:Committee", "def:Chairman", "def:Fund"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_524_defs : List String :=
  ["Commission", "Committee", "Chairman", "Fund"]
def instr_524_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_524_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIV-1979", 415), ("body:2", "ORD-XIV-1979", 415)]
def instr_524_defRefs : List (String × String × Nat) :=
  []
def instr_524 : Instr :=
  { code := "ORD-LXXI-2002",
    title := "National Judicial (Policy Making) Committee Ordinance, 2002",
    year := 2002,
    sections := instr_524_sections,
    defs := instr_524_defs,
    internalRefs := instr_524_internalRefs,
    externalRefs := instr_524_externalRefs,
    defRefs := instr_524_defRefs }
theorem instr_524_internal : internalFaults instr_524 = [] := by decide +kernel
theorem instr_524_omitted : omittedRefFaults instr_524 = [] := by decide +kernel
theorem instr_524_external : externalFaults statuteIndex instr_524 = [] := by decide +kernel
theorem instr_524_defrefs : defRefFaults instr_524 = [] := by decide +kernel

-- ACT-LII-2023: National Logistics Corporation Act, 2023
def instr_525_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "def:Board", "def:Chairperson", "def:Corporation", "def:Director General", "def:Fund", "def:Infrastructure Development", "def:Logistics", "def:Logistics Management", "def:Member", "def:Multimodal", "def:OIC", "def:Prescribed", "def:Regulations", "def:Rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] }]
def instr_525_defs : List String :=
  ["Board", "Chairperson", "Corporation", "Director General", "Fund", "Infrastructure Development", "Logistics", "Logistics Management", "Member", "Multimodal", "OIC", "Prescribed", "Regulations", "Rules"]
def instr_525_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 6), ("body:2", "3", 2), ("body:2", "11", 11), ("body:2", "13", 13), ("body:9", "8", 8), ("body:19", "15", 15), ("body:19", "16", 16), ("body:19", "17", 17)]
def instr_525_externalRefs : List (String × String × Nat) :=
  [("body:13", "ORD-X-1961", 87), ("body:24", "ACT-LXXI-1973", 102), ("body:24", "ACT-X-2012", 338), ("body:24", "Employee Old- Age Benefits Act, 1976", 962), ("body:29", "ACT-X-2012", 338)]
def instr_525_defRefs : List (String × String × Nat) :=
  []
def instr_525 : Instr :=
  { code := "ACT-LII-2023",
    title := "National Logistics Corporation Act, 2023",
    year := 2023,
    sections := instr_525_sections,
    defs := instr_525_defs,
    internalRefs := instr_525_internalRefs,
    externalRefs := instr_525_externalRefs,
    defRefs := instr_525_defRefs }
theorem instr_525_internal : internalFaults instr_525 = [] := by decide +kernel
theorem instr_525_omitted : omittedRefFaults instr_525 = [] := by decide +kernel
theorem instr_525_external : externalFaults statuteIndex instr_525 = [("body:24", "Employee Old- Age Benefits Act, 1976")] := by decide +kernel
theorem instr_525_defrefs : defRefFaults instr_525 = [] := by decide +kernel

end PkLaw.Gen
