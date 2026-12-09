-- shard-weight: 85222 heavy=false
-- Generated shard pk-acts-13 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XIX-2022, ACT-XIV-1972, ACT-XV-2022, ORD-XCIX-2002, ACT-I-2004, ACT-VIII-2018, ORD-XXXIII-1980, ACT-XII-2015, ORD-CXXIV-2002, ORD-IX-1980, ORD-XXIII-2000, ACT-XVII-2015, ORD-XVIII-2000, ACT-XV-2023, ACT-XX-1997, ACT-VI-2018, ACT-XV-2011, ORD-XVIII-2001, ORD-I-1967, ORD-I-2000, ACT-VII-1926, ACT-VII-1923, ACT-V-2020, ACT-XXVI-1881, ORD-I-1983, ACT-XIX-2025-2, ACT-LVIII-1973, ORD-XI-1971, ACT-XIII-2012, ACT-XXI-2026, ORD-LVIII-2000, ACT-XIII-1915, ORD-XIX-1961, ACT-X-1873, ACT-XVI-1881, ACT-XIV-2025, ORD-VIII-1979, ORD-VII-1979, ORD-VI-1979, ORD-IX-1984, ACT-XIX-1923, ACT-II-1913, ORD-XXVIII-2001, ORD-V-2026, ORD-XVII-2002, ACT-IX-1946, ACT-XV-1977, ACT-XVI-2021, ACT-XLVII-1950, ORD-XII-1948, ACT-IV-2013, ORD-XXVIII-2000, ORD-XXXVIII-1981, ACT-VI-1953, ACT-L-2023, ACT-XLV-2023, ORD-XLIX-1979, ACT-XXXVI-1952, ORD-XX-1965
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

-- ACT-XIX-2022: National Metrology Institute of Pakistan Act, 2022
def instr_526_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "def:APMP", "def:BIPM", "def:Board", "def:calibration", "def:Chairman", "def:chemical standards", "def:Director-General", "def:Executive Committee", "def:Government", "def:General Conference of Weights and Measures", "def:Institute", "def:inter-laboratory comparison", "def:IPO-Pakistan", "def:IP assets", "def:ISO", "def:ISO/IEC 17025", "def:member", "def:metrology", "def:metrological traceability", "def:OIML", "def:PCSIR", "def:physical standards", "def:PNAC", "def:prescribed", "def:primary standards", "def:PSQCA", "def:quality", "def:quality assurance", "def:quality control", "def:reference standard", "def:regulations", "def:RMO", "def:rules", "def:secondary standards", "def:services", "def:SI", "def:standards", "def:testing", "def:training", "def:TDAP", "def:Technical Advisory Committee", "def:units of measurement"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_526_defs : List String :=
  ["APMP", "BIPM", "Board", "calibration", "Chairman", "chemical standards", "Director-General", "Executive Committee", "Government", "General Conference of Weights and Measures", "Institute", "inter-laboratory comparison", "IPO-Pakistan", "IP assets", "ISO", "ISO/IEC 17025", "member", "metrology", "metrological traceability", "OIML", "PCSIR", "physical standards", "PNAC", "prescribed", "primary standards", "PSQCA", "quality", "quality assurance", "quality control", "reference standard", "regulations", "RMO", "rules", "secondary standards", "services", "SI", "standards", "testing", "training", "TDAP", "Technical Advisory Committee", "units of measurement"]
def instr_526_internalRefs : List (String × String × Nat) :=
  [("body:13", "8", 7)]
def instr_526_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1996", 663), ("body:26", "ACT-V-1967", 900)]
def instr_526_defRefs : List (String × String × Nat) :=
  []
def instr_526 : Instr :=
  { code := "ACT-XIX-2022",
    title := "National Metrology Institute of Pakistan Act, 2022",
    year := 2022,
    sections := instr_526_sections,
    defs := instr_526_defs,
    internalRefs := instr_526_internalRefs,
    externalRefs := instr_526_externalRefs,
    defRefs := instr_526_defRefs }
theorem instr_526_internal : internalFaults instr_526 = [] := by decide +kernel
theorem instr_526_omitted : omittedRefFaults instr_526 = [] := by decide +kernel
theorem instr_526_external : externalFaults statuteIndex instr_526 = [] := by decide +kernel
theorem instr_526_defrefs : defRefFaults instr_526 = [] := by decide +kernel

-- ACT-XIV-1972: National Press Trust (Appointment of Chairman) Act, 1972
def instr_527_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:National Press Trust", "def:Trust Deed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_527_defs : List String :=
  ["National Press Trust", "Trust Deed"]
def instr_527_internalRefs : List (String × String × Nat) :=
  []
def instr_527_externalRefs : List (String × String × Nat) :=
  []
def instr_527_defRefs : List (String × String × Nat) :=
  []
def instr_527 : Instr :=
  { code := "ACT-XIV-1972",
    title := "National Press Trust (Appointment of Chairman) Act, 1972",
    year := 1972,
    sections := instr_527_sections,
    defs := instr_527_defs,
    internalRefs := instr_527_internalRefs,
    externalRefs := instr_527_externalRefs,
    defRefs := instr_527_defRefs }
theorem instr_527_internal : internalFaults instr_527 = [] := by decide +kernel
theorem instr_527_omitted : omittedRefFaults instr_527 = [] := by decide +kernel
theorem instr_527_external : externalFaults statuteIndex instr_527 = [] := by decide +kernel
theorem instr_527_defrefs : defRefFaults instr_527 = [] := by decide +kernel

-- ACT-XV-2022: National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022
def instr_528_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Authority", "def:Advisory Board", "def:Chairperson", "def:Director General", "def:Government", "def:member", "def:prescribed", "def:regulations", "def:rules", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_528_defs : List String :=
  ["Authority", "Advisory Board", "Chairperson", "Director General", "Government", "member", "prescribed", "regulations", "rules", "staff"]
def instr_528_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:3", "6", 5), ("body:11", "9", 8)]
def instr_528_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XLV-1860", 652), ("body:16", "the Constitution", 962)]
def instr_528_defRefs : List (String × String × Nat) :=
  []
def instr_528 : Instr :=
  { code := "ACT-XV-2022",
    title := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022",
    year := 2022,
    sections := instr_528_sections,
    defs := instr_528_defs,
    internalRefs := instr_528_internalRefs,
    externalRefs := instr_528_externalRefs,
    defRefs := instr_528_defRefs }
theorem instr_528_internal : internalFaults instr_528 = [] := by decide +kernel
theorem instr_528_omitted : omittedRefFaults instr_528 = [] := by decide +kernel
theorem instr_528_external : externalFaults statuteIndex instr_528 = [("body:16", "the Constitution")] := by decide +kernel
theorem instr_528_defrefs : defRefFaults instr_528 = [] := by decide +kernel

-- ORD-XCIX-2002: National School of Public Policy Ordinance, 2002
def instr_529_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Board", "def:directing staff", "def:member", "def:prescribed", "def:Rector", "def:School"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "16A", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_529_defs : List String :=
  ["Board", "directing staff", "member", "prescribed", "Rector", "School"]
def instr_529_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:7", "5", 4), ("body:12", "7", 6), ("body:18", "17", 17)]
def instr_529_externalRefs : List (String × String × Nat) :=
  [("body:19", "National School of Public Policy (Amendment) Ordinance, 2016", 962)]
def instr_529_defRefs : List (String × String × Nat) :=
  []
def instr_529 : Instr :=
  { code := "ORD-XCIX-2002",
    title := "National School of Public Policy Ordinance, 2002",
    year := 2002,
    sections := instr_529_sections,
    defs := instr_529_defs,
    internalRefs := instr_529_internalRefs,
    externalRefs := instr_529_externalRefs,
    defRefs := instr_529_defRefs }
theorem instr_529_internal : internalFaults instr_529 = [] := by decide +kernel
theorem instr_529_omitted : omittedRefFaults instr_529 = [] := by decide +kernel
theorem instr_529_external : externalFaults statuteIndex instr_529 = [("body:19", "National School of Public Policy (Amendment) Ordinance, 2016")] := by decide +kernel
theorem instr_529_defrefs : defRefFaults instr_529 = [] := by decide +kernel

-- ACT-I-2004: National Security Council Act, 2004
def instr_530_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Chairman", "def:Council", "def:Government", "def:President", "def:Rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_530_defs : List String :=
  ["Chairman", "Council", "Government", "President", "Rules"]
def instr_530_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_530_externalRefs : List (String × String × Nat) :=
  [("body:9", "National Security Council Order, 2001", 962)]
def instr_530_defRefs : List (String × String × Nat) :=
  []
def instr_530 : Instr :=
  { code := "ACT-I-2004",
    title := "National Security Council Act, 2004",
    year := 2004,
    sections := instr_530_sections,
    defs := instr_530_defs,
    internalRefs := instr_530_internalRefs,
    externalRefs := instr_530_externalRefs,
    defRefs := instr_530_defRefs }
theorem instr_530_internal : internalFaults instr_530 = [] := by decide +kernel
theorem instr_530_omitted : omittedRefFaults instr_530 = [] := by decide +kernel
theorem instr_530_external : externalFaults statuteIndex instr_530 = [("body:9", "National Security Council Order, 2001")] := by decide +kernel
theorem instr_530_defrefs : defRefFaults instr_530 = [] := by decide +kernel

-- ACT-VIII-2018: National Skills University Islamabad Act, 2018
def instr_531_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Campus", "def:chairperson", "def:Chancellor", "def:college", "def:Commission", "def:Dean", "def:Department", "def:Director", "def:employees", "def:faculty", "def:Government", "def:Institute", "def:prescribed", "def:Pro-Chancellor", "def:Principal", "def:Review Committee", "def:Representation Committee", "def:Schedule", "def:Search Committee", "def:Senate", "def:Rules", "def:Syndicate", "def:Teachers", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "ss:(3)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_531_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Campus", "chairperson", "Chancellor", "college", "Commission", "Dean", "Department", "Director", "employees", "faculty", "Government", "Institute", "prescribed", "Pro-Chancellor", "Principal", "Review Committee", "Representation Committee", "Schedule", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_531_internalRefs : List (String × String × Nat) :=
  [("body:2", "8", 7), ("body:2", "12", 11), ("body:8", "12", 11), ("body:8", "17", 16), ("body:9", "8", 7), ("body:18", "25", 24), ("body:18", "26", 25), ("body:26", "6", 5), ("body:39", "25", 24), ("body:39", "26", 25), ("body:39", "16", 15), ("sch1:8", "3", 45)]
def instr_531_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:21", "ACT-II-1882", 882), ("body:33", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:34", "ACT-XIX-1925", 734)]
def instr_531_defRefs : List (String × String × Nat) :=
  []
def instr_531 : Instr :=
  { code := "ACT-VIII-2018",
    title := "National Skills University Islamabad Act, 2018",
    year := 2018,
    sections := instr_531_sections,
    defs := instr_531_defs,
    internalRefs := instr_531_internalRefs,
    externalRefs := instr_531_externalRefs,
    defRefs := instr_531_defRefs }
theorem instr_531_internal : internalFaults instr_531 = [] := by decide +kernel
theorem instr_531_omitted : omittedRefFaults instr_531 = [] := by decide +kernel
theorem instr_531_external : externalFaults statuteIndex instr_531 = [("body:33", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_531_defrefs : defRefFaults instr_531 = [] := by decide +kernel

-- ORD-XXXIII-1980: National Sports Trust (Repeal) Ordinance, 1980
def instr_532_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] }]
def instr_532_defs : List String :=
  []
def instr_532_internalRefs : List (String × String × Nat) :=
  []
def instr_532_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Sports Trust Act, 1972", 962), ("body:2", "ORD-XVI-1962", 827)]
def instr_532_defRefs : List (String × String × Nat) :=
  []
def instr_532 : Instr :=
  { code := "ORD-XXXIII-1980",
    title := "National Sports Trust (Repeal) Ordinance, 1980",
    year := 1980,
    sections := instr_532_sections,
    defs := instr_532_defs,
    internalRefs := instr_532_internalRefs,
    externalRefs := instr_532_externalRefs,
    defRefs := instr_532_defRefs }
theorem instr_532_internal : internalFaults instr_532 = [] := by decide +kernel
theorem instr_532_omitted : omittedRefFaults instr_532 = [] := by decide +kernel
theorem instr_532_external : externalFaults statuteIndex instr_532 = [("body:2", "National Sports Trust Act, 1972")] := by decide +kernel
theorem instr_532_defrefs : defRefFaults instr_532 = [] := by decide +kernel

-- ACT-XII-2015: National Tariff Commission Act, 2015
def instr_533_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Commission", "def:Interested party", "def:Member", "def:prescribed", "def:Repealed Act", "def:Trade Remedy Laws"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] }]
def instr_533_defs : List String :=
  ["Commission", "Interested party", "Member", "prescribed", "Repealed Act", "Trade Remedy Laws"]
def instr_533_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:17", "8", 7), ("body:29", "28", 27)]
def instr_533_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Tariff Commission Act, 1990", 962), ("body:11", "ACT-V-1908", 108), ("body:17", "ACT-XLV-1860", 652), ("body:22", "ACT-V-1898", 109), ("body:28", "National Tariff Commission Act, 1990", 962)]
def instr_533_defRefs : List (String × String × Nat) :=
  []
def instr_533 : Instr :=
  { code := "ACT-XII-2015",
    title := "National Tariff Commission Act, 2015",
    year := 2015,
    sections := instr_533_sections,
    defs := instr_533_defs,
    internalRefs := instr_533_internalRefs,
    externalRefs := instr_533_externalRefs,
    defRefs := instr_533_defRefs }
theorem instr_533_internal : internalFaults instr_533 = [] := by decide +kernel
theorem instr_533_omitted : omittedRefFaults instr_533 = [] := by decide +kernel
theorem instr_533_external : externalFaults statuteIndex instr_533 = [("body:2", "National Tariff Commission Act, 1990"), ("body:28", "National Tariff Commission Act, 1990")] := by decide +kernel
theorem instr_533_defrefs : defRefFaults instr_533 = [] := by decide +kernel

-- ORD-CXXIV-2002: National Textile University Ordinance, 2002
def instr_534_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Academic Council", "def:Board", "def:Chancellor", "def:College", "def:Commission", "def:Committee", "def:Dean", "def:Director of Examination and Academics", "def:Director Finance", "def:Institute", "def:prescribed", "def:Pro-Chancellor", "def:Rector", "def:Registrar", "def:regulations", "def:Rules", "def:statures", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_534_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "College", "Commission", "Committee", "Dean", "Director of Examination and Academics", "Director Finance", "Institute", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "regulations", "Rules", "statures", "University"]
def instr_534_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 14), ("body:2", "11", 11), ("body:2", "8", 8), ("body:2", "19", 19), ("body:4", "4", 3), ("body:8", "4", 3)]
def instr_534_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:4", "National College of Textile Engineering (Governing Body and Cess) Order, 1983", 962), ("body:18", "ACT-XIX-1925", 734)]
def instr_534_defRefs : List (String × String × Nat) :=
  []
def instr_534 : Instr :=
  { code := "ORD-CXXIV-2002",
    title := "National Textile University Ordinance, 2002",
    year := 2002,
    sections := instr_534_sections,
    defs := instr_534_defs,
    internalRefs := instr_534_internalRefs,
    externalRefs := instr_534_externalRefs,
    defRefs := instr_534_defRefs }
theorem instr_534_internal : internalFaults instr_534 = [] := by decide +kernel
theorem instr_534_omitted : omittedRefFaults instr_534 = [] := by decide +kernel
theorem instr_534_external : externalFaults statuteIndex instr_534 = [("body:4", "National College of Textile Engineering (Governing Body and Cess) Order, 1983")] := by decide +kernel
theorem instr_534_defrefs : defRefFaults instr_534 = [] := by decide +kernel

-- ORD-IX-1980: National Training Ordinance, 1980
def instr_535_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(fb)", "cl:(fc)", "cl:(g)", "def:establishment", "def:industry", "def:institution", "def:National Board", "def:National Trade Testing Board", "def:Prescribed", "def:Provincial Board", "def:Provincial Trade Testing Board", "def:Skill Development Council", "def:Technical Education and Vocational Training Authority", "def:Vocational Training"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_535_defs : List String :=
  ["establishment", "industry", "institution", "National Board", "National Trade Testing Board", "Prescribed", "Provincial Board", "Provincial Trade Testing Board", "Skill Development Council", "Technical Education and Vocational Training Authority", "Vocational Training"]
def instr_535_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "5", 4), ("body:2", "4", 3)]
def instr_535_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-XLV-1860", 652)]
def instr_535_defRefs : List (String × String × Nat) :=
  []
def instr_535 : Instr :=
  { code := "ORD-IX-1980",
    title := "National Training Ordinance, 1980",
    year := 1980,
    sections := instr_535_sections,
    defs := instr_535_defs,
    internalRefs := instr_535_internalRefs,
    externalRefs := instr_535_externalRefs,
    defRefs := instr_535_defRefs }
theorem instr_535_internal : internalFaults instr_535 = [] := by decide +kernel
theorem instr_535_omitted : omittedRefFaults instr_535 = [] := by decide +kernel
theorem instr_535_external : externalFaults statuteIndex instr_535 = [] := by decide +kernel
theorem instr_535_defrefs : defRefFaults instr_535 = [] := by decide +kernel

-- ORD-XXIII-2000: National University of Computer and Emerging Sciences Ordinance, 2000
def instr_536_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:Academic Council", "def:Authority", "def:Board", "def:Board of Trustees", "def:Chancellor", "def:Dean", "def:Faculty", "def:Foundation", "def:Head", "def:Patron", "def:prescribed", "def:Rector", "def:Registrar", "def:Regulations and Rules", "def:teachers", "def:teaching department", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_536_defs : List String :=
  ["Academic Council", "Authority", "Board", "Board of Trustees", "Chancellor", "Dean", "Faculty", "Foundation", "Head", "Patron", "prescribed", "Rector", "Registrar", "Regulations and Rules", "teachers", "teaching department", "University"]
def instr_536_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6)]
def instr_536_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819)]
def instr_536_defRefs : List (String × String × Nat) :=
  []
def instr_536 : Instr :=
  { code := "ORD-XXIII-2000",
    title := "National University of Computer and Emerging Sciences Ordinance, 2000",
    year := 2000,
    sections := instr_536_sections,
    defs := instr_536_defs,
    internalRefs := instr_536_internalRefs,
    externalRefs := instr_536_externalRefs,
    defRefs := instr_536_defRefs }
theorem instr_536_internal : internalFaults instr_536 = [] := by decide +kernel
theorem instr_536_omitted : omittedRefFaults instr_536 = [] := by decide +kernel
theorem instr_536_external : externalFaults statuteIndex instr_536 = [] := by decide +kernel
theorem instr_536_defrefs : defRefFaults instr_536 = [] := by decide +kernel

-- ACT-XVII-2015: National University of Medical Sciences Act, 2015
def instr_537_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Affiliated College", "def:Authority", "def:Board of Governors", "def:Campus", "def:Chancellor", "def:College", "def:Commission", "def:Constituent College", "def:Controller of Examinations", "def:Commandant", "def:Dean", "def:Department", "def:Director", "def:Director General", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:Principal", "def:Pro-Vice Chancellor", "def:Registrar", "def:Regulation", "def:Representation Committees", "def:Search Committee", "def:Rules", "def:Syndicate", "def:Teachers", "def:University Hospitals or Institutes", "def:University", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "prov", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "cl:(e)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_537_defs : List String :=
  ["Affiliated College", "Authority", "Board of Governors", "Campus", "Chancellor", "College", "Commission", "Constituent College", "Controller of Examinations", "Commandant", "Dean", "Department", "Director", "Director General", "Faculty", "Government", "Institute", "prescribed", "Principal", "Pro-Vice Chancellor", "Registrar", "Regulation", "Representation Committees", "Search Committee", "Rules", "Syndicate", "Teachers", "University Hospitals or Institutes", "University", "Vice-Chancellor"]
def instr_537_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "23", 22), ("body:2", "11", 10), ("body:2", "10", 9), ("body:8", "17", 16), ("body:17", "23", 22), ("body:21", "23", 22), ("body:23", "17", 16), ("body:23", "19", 18), ("body:23", "21", 20)]
def instr_537_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:20", "Trusts Act, 1882", 962), ("body:28", "ACT-XIX-1925", 734)]
def instr_537_defRefs : List (String × String × Nat) :=
  []
def instr_537 : Instr :=
  { code := "ACT-XVII-2015",
    title := "National University of Medical Sciences Act, 2015",
    year := 2015,
    sections := instr_537_sections,
    defs := instr_537_defs,
    internalRefs := instr_537_internalRefs,
    externalRefs := instr_537_externalRefs,
    defRefs := instr_537_defRefs }
theorem instr_537_internal : internalFaults instr_537 = [] := by decide +kernel
theorem instr_537_omitted : omittedRefFaults instr_537 = [] := by decide +kernel
theorem instr_537_external : externalFaults statuteIndex instr_537 = [("body:2", "Higher Education Commission Act, 2002"), ("body:20", "Trusts Act, 1882")] := by decide +kernel
theorem instr_537_defrefs : defRefFaults instr_537 = [] := by decide +kernel

-- ORD-XVIII-2000: National University of Modern Languages Ordinance, 2000
def instr_538_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Academic Council", "def:Board", "def:Chancellor", "def:College", "def:Committee", "def:Constituent Colleges and Institutes", "def:Dean or Commandant", "def:Director of Examinations", "def:Director of Administration", "def:Director of Academics", "def:Director Finance", "def:Director-General", "def:Director of Technical and Library Facilities", "def:Institute", "def:Prescribed", "def:Pro-Chancellor", "def:Rector", "def:Registrar", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(m)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "cl:(m)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_538_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "College", "Committee", "Constituent Colleges and Institutes", "Dean or Commandant", "Director of Examinations", "Director of Administration", "Director of Academics", "Director Finance", "Director-General", "Director of Technical and Library Facilities", "Institute", "Prescribed", "Pro-Chancellor", "Rector", "Registrar", "University"]
def instr_538_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "13", 12), ("body:2", "15", 14), ("body:2", "8", 7), ("body:2", "10", 9)]
def instr_538_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-XIX-1925", 734)]
def instr_538_defRefs : List (String × String × Nat) :=
  []
def instr_538 : Instr :=
  { code := "ORD-XVIII-2000",
    title := "National University of Modern Languages Ordinance, 2000",
    year := 2000,
    sections := instr_538_sections,
    defs := instr_538_defs,
    internalRefs := instr_538_internalRefs,
    externalRefs := instr_538_externalRefs,
    defRefs := instr_538_defRefs }
theorem instr_538_internal : internalFaults instr_538 = [] := by decide +kernel
theorem instr_538_omitted : omittedRefFaults instr_538 = [] := by decide +kernel
theorem instr_538_external : externalFaults statuteIndex instr_538 = [] := by decide +kernel
theorem instr_538_defrefs : defRefFaults instr_538 = [] := by decide +kernel

-- ACT-XV-2023: National University of Pakistan Act, 2023
def instr_539_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Board", "def:campus", "def:Chancellor", "def:Chairman", "def:Chairperson", "def:college", "def:Commission", "def:constituent college", "def:Controller of Examinations", "def:Dean", "def:department", "def:Director", "def:division concerned", "def:faculty", "def:Government'", "def:institute", "def:prescribed", "def:principal", "def:Pro-Chancellor", "def:Pro-Rector", "def:Representation Committee", "def:Rector", "def:registered graduate", "def:Registrar", "def:Review Panel", "def:Schedule", "def:Search Committee", "def:rules", "def:sub-campus", "def:Syndicate", "def:teachers", "def:Treasurer", "def:University", "def:University teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] }]
def instr_539_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Board", "campus", "Chancellor", "Chairman", "Chairperson", "college", "Commission", "constituent college", "Controller of Examinations", "Dean", "department", "Director", "division concerned", "faculty", "Government'", "institute", "prescribed", "principal", "Pro-Chancellor", "Pro-Rector", "Representation Committee", "Rector", "registered graduate", "Registrar", "Review Panel", "Schedule", "Search Committee", "rules", "sub-campus", "Syndicate", "teachers", "Treasurer", "University", "University teacher"]
def instr_539_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 22), ("body:2", "25", 23), ("body:2", "32", 30), ("body:25", "32", 30), ("body:26", "33", 31), ("body:26", "34", 32), ("body:28", "32", 30), ("body:32", "26", 24), ("body:32", "28", 26), ("body:32", "30", 28), ("body:46", "33", 31), ("body:46", "34", 32)]
def instr_539_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:29", "ACT-V-2019-2", 743), ("body:29", "ACT-XXV-2020", 377), ("body:35", "ACT-XIX-1925", 734), ("body:39", "the Constitution", 962), ("body:44", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_539_defRefs : List (String × String × Nat) :=
  []
def instr_539 : Instr :=
  { code := "ACT-XV-2023",
    title := "National University of Pakistan Act, 2023",
    year := 2023,
    sections := instr_539_sections,
    defs := instr_539_defs,
    internalRefs := instr_539_internalRefs,
    externalRefs := instr_539_externalRefs,
    defRefs := instr_539_defRefs }
theorem instr_539_internal : internalFaults instr_539 = [] := by decide +kernel
theorem instr_539_omitted : omittedRefFaults instr_539 = [] := by decide +kernel
theorem instr_539_external : externalFaults statuteIndex instr_539 = [("body:39", "the Constitution"), ("body:44", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_539_defrefs : defRefFaults instr_539 = [] := by decide +kernel

-- ACT-XX-1997: National University of Science and Technology Act (NUST) , 1997
def instr_540_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Academic Council", "def:Board", "def:Chancellor", "def:college", "def:constituent colleges and institutes", "def:Committee", "def:Dean or Commandant", "def:Director of Examinations and Academics", "def:Director Finance", "def:Director General", "def:institute", "def:Patron-in-Chief", "def:prescribed", "def:Pro-Chancellor", "def:Rector", "def:Registrar", "def:regulations", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] }]
def instr_540_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "college", "constituent colleges and institutes", "Committee", "Dean or Commandant", "Director of Examinations and Academics", "Director Finance", "Director General", "institute", "Patron-in-Chief", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "regulations", "University"]
def instr_540_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "12", 11), ("body:2", "14", 13), ("body:2", "9", 8), ("body:2", "10", 9), ("body:10", "4", 3)]
def instr_540_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-XIX-1925", 734), ("body:27", "National University of Sciences and Technology Ordinance, 1996", 962)]
def instr_540_defRefs : List (String × String × Nat) :=
  []
def instr_540 : Instr :=
  { code := "ACT-XX-1997",
    title := "National University of Science and Technology Act (NUST) , 1997",
    year := 1997,
    sections := instr_540_sections,
    defs := instr_540_defs,
    internalRefs := instr_540_internalRefs,
    externalRefs := instr_540_externalRefs,
    defRefs := instr_540_defRefs }
theorem instr_540_internal : internalFaults instr_540 = [] := by decide +kernel
theorem instr_540_omitted : omittedRefFaults instr_540 = [] := by decide +kernel
theorem instr_540_external : externalFaults statuteIndex instr_540 = [("body:27", "National University of Sciences and Technology Ordinance, 1996")] := by decide +kernel
theorem instr_540_defrefs : defRefFaults instr_540 = [] := by decide +kernel

-- ACT-VI-2018: National University of Technology Act, 2018
def instr_541_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Board", "def:campus", "def:Chairman", "def:Chancellor", "def:Commission", "def:constituent institute", "def:convocation", "def:Dean", "def:department", "def:director", "def:faculty", "def:Government", "def:head of department", "def:institute", "def:Ministry", "def:prescribed", "def:principal", "def:Pro-Rector", "def:Rector", "def:search committee", "def:Syndicate", "def:teachers", "def:skills development department", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(1)", "prov", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "ss:(3)"] }]
def instr_541_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Board", "campus", "Chairman", "Chancellor", "Commission", "constituent institute", "convocation", "Dean", "department", "director", "faculty", "Government", "head of department", "institute", "Ministry", "prescribed", "principal", "Pro-Rector", "Rector", "search committee", "Syndicate", "teachers", "skills development department", "University"]
def instr_541_internalRefs : List (String × String × Nat) :=
  [("body:2", "21", 20), ("body:2", "17", 16), ("body:2", "12", 11), ("body:2", "10", 9), ("body:2", "11", 10), ("body:2", "3", 2), ("body:17", "27", 32), ("body:17", "28", 27)]
def instr_541_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882), ("body:26", "ACT-XIX-1925", 734)]
def instr_541_defRefs : List (String × String × Nat) :=
  []
def instr_541 : Instr :=
  { code := "ACT-VI-2018",
    title := "National University of Technology Act, 2018",
    year := 2018,
    sections := instr_541_sections,
    defs := instr_541_defs,
    internalRefs := instr_541_internalRefs,
    externalRefs := instr_541_externalRefs,
    defRefs := instr_541_defRefs }
theorem instr_541_internal : internalFaults instr_541 = [("body:17", "27")] := by decide +kernel
theorem instr_541_omitted : omittedRefFaults instr_541 = [] := by decide +kernel
theorem instr_541_external : externalFaults statuteIndex instr_541 = [] := by decide +kernel
theorem instr_541_defrefs : defRefFaults instr_541 = [] := by decide +kernel

-- ACT-XV-2011: National Vocational and Technical Training Commission (NAVTTC) Act, 2011
def instr_542_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Board", "def:Chairman", "def:Commission", "def:member", "def:prescribed", "def:regulations", "def:rules", "def:technical and vocational training"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] }]
def instr_542_defs : List String :=
  ["Board", "Chairman", "Commission", "member", "prescribed", "regulations", "rules", "technical and vocational training"]
def instr_542_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2)]
def instr_542_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 652), ("body:22", "ORD-IX-1980", 534), ("body:22", "National Vocational and Technical Training Commission (Amendment) Act, 2021", 962), ("body:22", "ORD-IX-1980", 534), ("body:22", "ORD-IX-1980", 534), ("body:23", "National Vocational and Training Commission (Amendment) Act, 2021", 962), ("body:23", "National Vocational and Technical Training Commission (Amendment) Act, 2021", 962)]
def instr_542_defRefs : List (String × String × Nat) :=
  []
def instr_542 : Instr :=
  { code := "ACT-XV-2011",
    title := "National Vocational and Technical Training Commission (NAVTTC) Act, 2011",
    year := 2011,
    sections := instr_542_sections,
    defs := instr_542_defs,
    internalRefs := instr_542_internalRefs,
    externalRefs := instr_542_externalRefs,
    defRefs := instr_542_defRefs }
theorem instr_542_internal : internalFaults instr_542 = [] := by decide +kernel
theorem instr_542_omitted : omittedRefFaults instr_542 = [] := by decide +kernel
theorem instr_542_external : externalFaults statuteIndex instr_542 = [("body:22", "National Vocational and Technical Training Commission (Amendment) Act, 2021"), ("body:23", "National Vocational and Training Commission (Amendment) Act, 2021"), ("body:23", "National Vocational and Technical Training Commission (Amendment) Act, 2021")] := by decide +kernel
theorem instr_542_defrefs : defRefFaults instr_542 = [] := by decide +kernel

-- ORD-XVIII-2001: National Zakat Foundation (Merger in Bait-ul-Mal) Ordinance, 2001
def instr_543_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:appointed day", "def:Bait-ul-Mal", "def:Foundation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)"] }]
def instr_543_defs : List String :=
  ["appointed day", "Bait-ul-Mal", "Foundation"]
def instr_543_internalRefs : List (String × String × Nat) :=
  []
def instr_543_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Bait-ul- Mal Act, 1991", 962)]
def instr_543_defRefs : List (String × String × Nat) :=
  []
def instr_543 : Instr :=
  { code := "ORD-XVIII-2001",
    title := "National Zakat Foundation (Merger in Bait-ul-Mal) Ordinance, 2001",
    year := 2001,
    sections := instr_543_sections,
    defs := instr_543_defs,
    internalRefs := instr_543_internalRefs,
    externalRefs := instr_543_externalRefs,
    defRefs := instr_543_defRefs }
theorem instr_543_internal : internalFaults instr_543 = [] := by decide +kernel
theorem instr_543_omitted : omittedRefFaults instr_543 = [] := by decide +kernel
theorem instr_543_external : externalFaults statuteIndex instr_543 = [("body:2", "Pakistan Bait-ul- Mal Act, 1991")] := by decide +kernel
theorem instr_543_defrefs : defRefFaults instr_543 = [] := by decide +kernel

-- ORD-I-1967: Natural Gas (Development Surcharge) Ordinance, 1967
def instr_544_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "def:company", "def:development surcharge", "def:differential margin", "def:fixed sale price", "def:natural gas", "def:prescribed price"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] }]
def instr_544_defs : List String :=
  ["company", "development surcharge", "differential margin", "fixed sale price", "natural gas", "prescribed price"]
def instr_544_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_544_externalRefs : List (String × String × Nat) :=
  []
def instr_544_defRefs : List (String × String × Nat) :=
  []
def instr_544 : Instr :=
  { code := "ORD-I-1967",
    title := "Natural Gas (Development Surcharge) Ordinance, 1967",
    year := 1967,
    sections := instr_544_sections,
    defs := instr_544_defs,
    internalRefs := instr_544_internalRefs,
    externalRefs := instr_544_externalRefs,
    defRefs := instr_544_defRefs }
theorem instr_544_internal : internalFaults instr_544 = [] := by decide +kernel
theorem instr_544_omitted : omittedRefFaults instr_544 = [] := by decide +kernel
theorem instr_544_external : externalFaults statuteIndex instr_544 = [] := by decide +kernel
theorem instr_544_defrefs : defRefFaults instr_544 = [] := by decide +kernel

-- ORD-I-2000: Natural Gas Regulatory Authority Ordinance, 2000
def instr_545_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Authority", "def:category of retail consumer", "def:Chairman", "def:consumers", "def:development surcharge", "def:distribution", "def:existing companies", "def:existing gas purification facilities", "def:financial year", "def:licence", "def:licensee", "def:Member", "def:minimum charges", "def:natural gas", "def:person", "def:prescribed period", "def:prescribed price", "def:public emergency", "def:purification", "def:regulated activity", "def:retail consumer", "def:rules", "def:sale", "def:sale price", "def:tariff", "def:total revenue requirement", "def:transmission", "def:wholesale consumer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] }]
def instr_545_defs : List String :=
  ["Authority", "category of retail consumer", "Chairman", "consumers", "development surcharge", "distribution", "existing companies", "existing gas purification facilities", "financial year", "licence", "licensee", "Member", "minimum charges", "natural gas", "person", "prescribed period", "prescribed price", "public emergency", "purification", "regulated activity", "retail consumer", "rules", "sale", "sale price", "tariff", "total revenue requirement", "transmission", "wholesale consumer"]
def instr_545_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "19", 18), ("body:2", "19", 18), ("body:2", "19", 18), ("body:2", "19", 18), ("body:6", "4", 3), ("body:9", "4", 3), ("body:17", "4", 3), ("body:19", "18", 17)]
def instr_545_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XLV-1860", 652), ("body:13", "Companies Ordinance, 1984", 962)]
def instr_545_defRefs : List (String × String × Nat) :=
  []
def instr_545 : Instr :=
  { code := "ORD-I-2000",
    title := "Natural Gas Regulatory Authority Ordinance, 2000",
    year := 2000,
    sections := instr_545_sections,
    defs := instr_545_defs,
    internalRefs := instr_545_internalRefs,
    externalRefs := instr_545_externalRefs,
    defRefs := instr_545_defRefs }
theorem instr_545_internal : internalFaults instr_545 = [] := by decide +kernel
theorem instr_545_omitted : omittedRefFaults instr_545 = [] := by decide +kernel
theorem instr_545_external : externalFaults statuteIndex instr_545 = [("body:13", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_545_defrefs : defRefFaults instr_545 = [] := by decide +kernel

-- ACT-VII-1926: Naturalization Act, 1926
def instr_546_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:certificate of naturalization", "def:minor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "14A", omitted := true, subs := [] },
   { ctx := "body", label := "14B", omitted := false, subs := [] },
   { ctx := "body", label := "14C", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] }]
def instr_546_defs : List String :=
  ["certificate of naturalization", "minor"]
def instr_546_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:7", "6", 5), ("body:7", "5", 4), ("body:7", "6", 5), ("body:8", "5", 4), ("body:8", "7", 6), ("body:9", "8", 7), ("body:9", "8", 7), ("body:10", "5", 4), ("body:10", "7", 6), ("body:11", "4", 3), ("body:11", "8", 7), ("body:12", "6", 5)]
def instr_546_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 439), ("body:3", "Indian Naturalization Act, 1852", 962), ("body:4", "Pakistan Citizenship Act, 1950", 962), ("body:6", "the Constitution", 962), ("body:7", "(Amendment) Act, 1935", 962), ("body:7", "ACT-II-1951", 591), ("body:9", "ACT-II-1951", 591), ("body:11", "ACT-XLV-1860", 652), ("body:11", "ACT-V-1908", 108), ("body:11", "ACT-XLV-1860", 652), ("body:14B", "Indian Naturalisation Act, 1852", 962), ("body:14C", "Indian Naturalization Act, 1852", 962), ("body:14C", "Naturalisation (Amendment) Act, 1952", 962), ("body:14C", "Naturalisation (Amendment) Act, 1952", 962)]
def instr_546_defRefs : List (String × String × Nat) :=
  []
def instr_546 : Instr :=
  { code := "ACT-VII-1926",
    title := "Naturalization Act, 1926",
    year := 1926,
    sections := instr_546_sections,
    defs := instr_546_defs,
    internalRefs := instr_546_internalRefs,
    externalRefs := instr_546_externalRefs,
    defRefs := instr_546_defRefs }
theorem instr_546_internal : internalFaults instr_546 = [] := by decide +kernel
theorem instr_546_omitted : omittedRefFaults instr_546 = [] := by decide +kernel
theorem instr_546_external : externalFaults statuteIndex instr_546 = [("body:3", "Indian Naturalization Act, 1852"), ("body:4", "Pakistan Citizenship Act, 1950"), ("body:6", "the Constitution"), ("body:7", "(Amendment) Act, 1935"), ("body:14B", "Indian Naturalisation Act, 1852"), ("body:14C", "Indian Naturalization Act, 1852"), ("body:14C", "Naturalisation (Amendment) Act, 1952"), ("body:14C", "Naturalisation (Amendment) Act, 1952")] := by decide +kernel
theorem instr_546_defrefs : defRefFaults instr_546 = [] := by decide +kernel

-- ACT-VII-1923: Naval Armaments Act, 1923
def instr_547_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:competent Court", "def:ship", "def:the Treaty"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_547_defs : List String :=
  ["competent Court", "ship", "the Treaty"]
def instr_547_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3), ("body:6", "3", 2), ("body:8", "3", 2), ("body:9", "8", 7), ("body:11", "7", 6), ("body:11", "8", 7)]
def instr_547_externalRefs : List (String × String × Nat) :=
  [("body:4", "Indian Naval Armament (Amendment) Act, 1937", 962), ("body:5", "ACT-V-1898", 109), ("body:8", "ACT-V-1908", 108), ("body:11", "ACT-V-1898", 109), ("body:12", "ACT-V-1898", 109)]
def instr_547_defRefs : List (String × String × Nat) :=
  []
def instr_547 : Instr :=
  { code := "ACT-VII-1923",
    title := "Naval Armaments Act, 1923",
    year := 1923,
    sections := instr_547_sections,
    defs := instr_547_defs,
    internalRefs := instr_547_internalRefs,
    externalRefs := instr_547_externalRefs,
    defRefs := instr_547_defRefs }
theorem instr_547_internal : internalFaults instr_547 = [] := by decide +kernel
theorem instr_547_omitted : omittedRefFaults instr_547 = [] := by decide +kernel
theorem instr_547_external : externalFaults statuteIndex instr_547 = [("body:4", "Indian Naval Armament (Amendment) Act, 1937")] := by decide +kernel
theorem instr_547_defrefs : defRefFaults instr_547 = [] := by decide +kernel

-- ACT-V-2020: Naya Pakistan Housing and Development Authority Act (NPHDA), 2020
def instr_548_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(u)", "cl:(w)", "def:Acting Chairman", "def:Adjudicator", "def:Appellate Tribunal", "def:Authority", "def:certificate of title", "def:Chairman", "def:enforcement inspector", "def:Federal Land Bank", "def:Fund", "def:house finance", "def:management association", "def:member", "def:Policy Board", "def:prescribed", "def:Patron", "def:Registrar", "def:Schedule", "def:scheme", "def:Secretary", "def:section", "def:specified area"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(l)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "expl", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/18", omitted := false, subs := [] }]
def instr_548_defs : List String :=
  ["Acting Chairman", "Adjudicator", "Appellate Tribunal", "Authority", "certificate of title", "Chairman", "enforcement inspector", "Federal Land Bank", "Fund", "house finance", "management association", "member", "Policy Board", "prescribed", "Patron", "Registrar", "Schedule", "scheme", "Secretary", "section", "specified area"]
def instr_548_internalRefs : List (String × String × Nat) :=
  [("body:3", "10", 9), ("body:3", "41", 40), ("body:3", "38", 37), ("body:3", "16", 15), ("body:3", "6", 5), ("body:4", "4", 3), ("body:6", "6", 5), ("body:6", "6", 5), ("body:9", "6", 5), ("body:10", "4", 3), ("body:17", "16", 15), ("body:28", "4", 3), ("body:36", "33", 32), ("body:37", "36", 35), ("body:43", "45", 44), ("body:44", "25", 24)]
def instr_548_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XLVI-2001", 265), ("body:3", "ORD-XLVI-2001", 265), ("body:12", "ACT-LXXI-1973", 102), ("body:20", "ACT-VIII-2017", 750), ("body:20", "ORD-XXII-2002", 751), ("body:22", "ACT-V-1908", 108), ("body:32", "ACT-V-1898", 109), ("body:34", "ACT-V-1898", 109), ("body:42", "ACT-V-1908", 108), ("body:42", "ACT-V-1908", 108), ("body:44", "ACT-XVII-1967", 926), ("body:44", "ACT-XVII-1967", 926), ("body:54", "ACT-XLV-1860", 652)]
def instr_548_defRefs : List (String × String × Nat) :=
  []
def instr_548 : Instr :=
  { code := "ACT-V-2020",
    title := "Naya Pakistan Housing and Development Authority Act (NPHDA), 2020",
    year := 2020,
    sections := instr_548_sections,
    defs := instr_548_defs,
    internalRefs := instr_548_internalRefs,
    externalRefs := instr_548_externalRefs,
    defRefs := instr_548_defRefs }
theorem instr_548_internal : internalFaults instr_548 = [] := by decide +kernel
theorem instr_548_omitted : omittedRefFaults instr_548 = [] := by decide +kernel
theorem instr_548_external : externalFaults statuteIndex instr_548 = [] := by decide +kernel
theorem instr_548_defrefs : defRefFaults instr_548 = [] := by decide +kernel

-- ACT-XXVI-1881: Negotiable Instruments Act, 1881
def instr_549_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "1A", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:accommodation party", "def:banker", "def:bearer", "def:delivery", "def:issue", "def:notary public"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "21B", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "27A", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29C", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "38A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "45A", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53A", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "57A", omitted := false, subs := [] },
   { ctx := "body", label := "57B", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "71A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "75A", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "scl:(i)", "scl:(ii)", "cl:(c)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "85A", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "104A", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := [] },
   { ctx := "body", label := "117", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "122A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "123A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "125A", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "131A", omitted := false, subs := [] },
   { ctx := "body", label := "131B", omitted := false, subs := [] },
   { ctx := "body", label := "131C", omitted := false, subs := [] },
   { ctx := "body", label := "131D", omitted := false, subs := [] },
   { ctx := "body", label := "131E", omitted := false, subs := [] },
   { ctx := "body", label := "131F", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "131H", omitted := false, subs := [] },
   { ctx := "body", label := "131I", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "prov", "cl:(b)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "135", omitted := true, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := [] }]
def instr_549_defs : List String :=
  ["accommodation party", "banker", "bearer", "delivery", "issue", "notary public"]
def instr_549_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 4), ("body:5", "4", 4), ("body:5", "4", 4), ("body:5", "4", 4), ("body:9", "58", 71), ("body:47", "58", 71), ("body:48", "58", 71), ("body:51", "50", 60), ("body:64", "76", 91), ("body:70", "68", 81), ("body:70", "69", 82), ("body:71", "68", 81), ("body:71", "69", 82), ("body:72", "84", 99), ("body:74", "31", 39), ("body:78", "82", 97), ("body:87", "20", 20), ("body:87", "49", 59), ("body:87", "86", 102), ("body:87", "125", 144), ("body:90", "39", 48), ("body:95", "93", 109), ("body:101", "100", 116), ("body:131A", "85A", 101), ("body:134", "136", 164)]
def instr_549_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XXXIII-1956", 833), ("body:3", "ORD-XIX-1961", 557), ("body:39", "ACT-IX-1872", 122), ("body:79", "ACT-V-1908", 108), ("body:139", "Amending Act, 1891", 962)]
def instr_549_defRefs : List (String × String × Nat) :=
  []
def instr_549 : Instr :=
  { code := "ACT-XXVI-1881",
    title := "Negotiable Instruments Act, 1881",
    year := 1881,
    sections := instr_549_sections,
    defs := instr_549_defs,
    internalRefs := instr_549_internalRefs,
    externalRefs := instr_549_externalRefs,
    defRefs := instr_549_defRefs }
theorem instr_549_internal : internalFaults instr_549 = [] := by decide +kernel
theorem instr_549_omitted : omittedRefFaults instr_549 = [] := by decide +kernel
theorem instr_549_external : externalFaults statuteIndex instr_549 = [("body:139", "Amending Act, 1891")] := by decide +kernel
theorem instr_549_defrefs : defRefFaults instr_549 = [] := by decide +kernel

-- ORD-I-1983: Net work Analyser Study Centre (Transfer to WAPD) Ordinance, 1983
def instr_550_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:appointed day", "def:Authority", "def:Centre"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)"] }]
def instr_550_defs : List String :=
  ["appointed day", "Authority", "Centre"]
def instr_550_internalRefs : List (String × String × Nat) :=
  []
def instr_550_externalRefs : List (String × String × Nat) :=
  []
def instr_550_defRefs : List (String × String × Nat) :=
  []
def instr_550 : Instr :=
  { code := "ORD-I-1983",
    title := "Net work Analyser Study Centre (Transfer to WAPD) Ordinance, 1983",
    year := 1983,
    sections := instr_550_sections,
    defs := instr_550_defs,
    internalRefs := instr_550_internalRefs,
    externalRefs := instr_550_externalRefs,
    defRefs := instr_550_defRefs }
theorem instr_550_internal : internalFaults instr_550 = [] := by decide +kernel
theorem instr_550_omitted : omittedRefFaults instr_550 = [] := by decide +kernel
theorem instr_550_external : externalFaults statuteIndex instr_550 = [] := by decide +kernel
theorem instr_550_defrefs : defRefFaults instr_550 = [] := by decide +kernel

-- ACT-XIX-2025-2: New Energy Vehicles Adoption Levy Act, 2025
def instr_551_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "def:bus", "def:division concerned", "def:internal combustion engine motor vehicle", "def:levy", "def:manufacturer", "def:motor vehicle", "def:truck"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_551_defs : List String :=
  ["bus", "division concerned", "internal combustion engine motor vehicle", "levy", "manufacturer", "motor vehicle", "truck"]
def instr_551_internalRefs : List (String × String × Nat) :=
  []
def instr_551_externalRefs : List (String × String × Nat) :=
  [("body:3", "Diplomatic and Consular Privileges Ordinance, 1972", 962), ("body:4", "ACT-IV-1969", 150), ("body:4", "ACT-VII-1990", 796), ("body:4", "ACT-IV-1969", 150), ("body:4", "ACT-VII-1990", 796)]
def instr_551_defRefs : List (String × String × Nat) :=
  []
def instr_551 : Instr :=
  { code := "ACT-XIX-2025-2",
    title := "New Energy Vehicles Adoption Levy Act, 2025",
    year := 2025,
    sections := instr_551_sections,
    defs := instr_551_defs,
    internalRefs := instr_551_internalRefs,
    externalRefs := instr_551_externalRefs,
    defRefs := instr_551_defRefs }
theorem instr_551_internal : internalFaults instr_551 = [] := by decide +kernel
theorem instr_551_omitted : omittedRefFaults instr_551 = [] := by decide +kernel
theorem instr_551_external : externalFaults statuteIndex instr_551 = [("body:3", "Diplomatic and Consular Privileges Ordinance, 1972")] := by decide +kernel
theorem instr_551_defrefs : defRefFaults instr_551 = [] := by decide +kernel

-- ACT-LVIII-1973: Newspaper Employees (Conditions of Service) Act, 1973
def instr_552_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(gg)", "cl:(h)", "def:Board", "def:Commission", "def:division concerned", "def:newspaper", "def:newspaper employee", "def:newspaper establishment", "def:Ordinance", "def:prescribed", "def:Tribunal", "def:wages"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13A", omitted := false, subs := [] },
   { ctx := "body", label := "13B", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16A", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(gg)", "cl:(h)"] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] }]
def instr_552_defs : List String :=
  ["Board", "Commission", "division concerned", "newspaper", "newspaper employee", "newspaper establishment", "Ordinance", "prescribed", "Tribunal", "wages"]
def instr_552_internalRefs : List (String × String × Nat) :=
  [("body:2", "9", 8), ("body:2", "12A", 12), ("body:12", "11", 10), ("body:12A", "11", 10), ("body:16", "11", 10), ("body:20", "11", 10), ("body:20", "11", 10), ("body:21", "6", 5)]
def instr_552_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:2", "ACT-IV-1936", 678), ("body:5", "ACT-XIX-1925", 734), ("body:6", "ACT-XXV-1934", 240), ("body:8", "Medical and Dental Council Ordinance, 1962", 962), ("body:17", "Commercial Employment (Standing Orders) Ordinance, 1968", 962), ("body:19", "ORD-X-1965", 735), ("body:21A", "ACT-XLV-1860", 652), ("body:24", "Working Journalists (Conditions of Service) Ordinance, 1960", 962), ("body:24", "ACT-X-1897", 287)]
def instr_552_defRefs : List (String × String × Nat) :=
  []
def instr_552 : Instr :=
  { code := "ACT-LVIII-1973",
    title := "Newspaper Employees (Conditions of Service) Act, 1973",
    year := 1973,
    sections := instr_552_sections,
    defs := instr_552_defs,
    internalRefs := instr_552_internalRefs,
    externalRefs := instr_552_externalRefs,
    defRefs := instr_552_defRefs }
theorem instr_552_internal : internalFaults instr_552 = [] := by decide +kernel
theorem instr_552_omitted : omittedRefFaults instr_552 = [] := by decide +kernel
theorem instr_552_external : externalFaults statuteIndex instr_552 = [("body:2", "Industrial Relations Ordinance, 1969"), ("body:8", "Medical and Dental Council Ordinance, 1962"), ("body:17", "Commercial Employment (Standing Orders) Ordinance, 1968"), ("body:24", "Working Journalists (Conditions of Service) Ordinance, 1960")] := by decide +kernel
theorem instr_552_defrefs : defRefFaults instr_552 = [] := by decide +kernel

-- ORD-XI-1971: Newsprint Control Ordinance, 1971
def instr_553_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:daily newspaper", "def:newspaper", "def:newsprint"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_553_defs : List String :=
  ["daily newspaper", "newspaper", "newsprint"]
def instr_553_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "4", 3)]
def instr_553_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXIX-1977", 714)]
def instr_553_defRefs : List (String × String × Nat) :=
  []
def instr_553 : Instr :=
  { code := "ORD-XI-1971",
    title := "Newsprint Control Ordinance, 1971",
    year := 1971,
    sections := instr_553_sections,
    defs := instr_553_defs,
    internalRefs := instr_553_internalRefs,
    externalRefs := instr_553_externalRefs,
    defRefs := instr_553_defRefs }
theorem instr_553_internal : internalFaults instr_553 = [] := by decide +kernel
theorem instr_553_omitted : omittedRefFaults instr_553 = [] := by decide +kernel
theorem instr_553_external : externalFaults statuteIndex instr_553 = [] := by decide +kernel
theorem instr_553_defrefs : defRefFaults instr_553 = [] := by decide +kernel

-- ACT-XIII-2012: NFC Institute of Engineering and Technology Multan Act, 2012
def instr_554_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chancellor", "def:college", "def:Commission", "def:constituent college", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:Institute", "def:Institute teacher", "def:NFC Institute", "def:prescribed", "def:Principal", "def:Prochancellor", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate", "def:teachers", "def:ViceChancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "cl:(p)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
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
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_554_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute teacher", "NFC Institute", "prescribed", "Principal", "Prochancellor", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "ViceChancellor"]
def instr_554_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "24", 23), ("body:2", "8", 7), ("body:2", "12", 11), ("body:3", "40", 39), ("body:3", "16", 15), ("body:8", "19", 18), ("body:17", "24", 23), ("body:18", "26", 25), ("body:18", "27", 26), ("body:20", "24", 23), ("body:22", "24", 23), ("body:24", "17", 16), ("body:24", "20", 19), ("body:24", "22", 21), ("body:27", "6", 5), ("body:39", "26", 25), ("body:39", "27", 26)]
def instr_554_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:3", "Act and the Higher Education Commission Act, 2002", 962), ("body:21", "ACT-II-1882", 882), ("body:34", "ACT-XIX-1925", 734), ("body:44", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_554_defRefs : List (String × String × Nat) :=
  []
def instr_554 : Instr :=
  { code := "ACT-XIII-2012",
    title := "NFC Institute of Engineering and Technology Multan Act, 2012",
    year := 2012,
    sections := instr_554_sections,
    defs := instr_554_defs,
    internalRefs := instr_554_internalRefs,
    externalRefs := instr_554_externalRefs,
    defRefs := instr_554_defRefs }
theorem instr_554_internal : internalFaults instr_554 = [] := by decide +kernel
theorem instr_554_omitted : omittedRefFaults instr_554 = [] := by decide +kernel
theorem instr_554_external : externalFaults statuteIndex instr_554 = [("body:2", "Higher Education Commission Act, 2002"), ("body:3", "Act and the Higher Education Commission Act, 2002"), ("body:44", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_554_defrefs : defRefFaults instr_554 = [] := by decide +kernel

-- ACT-XXI-2026: Nippon Institute of Advanced Sciences Act, 2026
def instr_555_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Board", "def:Chancellor", "def:Chairman", "def:Chairperson", "def:Council", "def:Company", "def:Commission", "def:Constituent College", "def:Dean", "def:department", "def:Director", "def:faculty", "def:Government", "def:NIAS", "def:Institute teacher", "def:Patron", "def:Prescribed", "def:Principal", "def:Pro vice-Chancellor", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Schedule", "def:Syndicate", "def:teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] }]
def instr_555_defs : List String :=
  ["Board", "Chancellor", "Chairman", "Chairperson", "Council", "Company", "Commission", "Constituent College", "Dean", "department", "Director", "faculty", "Government", "NIAS", "Institute teacher", "Patron", "Prescribed", "Principal", "Pro vice-Chancellor", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_555_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 19), ("body:2", "21", 20), ("body:2", "28", 27), ("body:9", "22", 21), ("body:21", "28", 27), ("body:22", "31", 30), ("body:22", "32", 31), ("body:24", "28", 27), ("body:26", "28", 27)]
def instr_555_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "Act and the Higher Education Commission Act, 2002", 962), ("body:25", "ACT-II-1882", 882)]
def instr_555_defRefs : List (String × String × Nat) :=
  []
def instr_555 : Instr :=
  { code := "ACT-XXI-2026",
    title := "Nippon Institute of Advanced Sciences Act, 2026",
    year := 2026,
    sections := instr_555_sections,
    defs := instr_555_defs,
    internalRefs := instr_555_internalRefs,
    externalRefs := instr_555_externalRefs,
    defRefs := instr_555_defRefs }
theorem instr_555_internal : internalFaults instr_555 = [] := by decide +kernel
theorem instr_555_omitted : omittedRefFaults instr_555 = [] := by decide +kernel
theorem instr_555_external : externalFaults statuteIndex instr_555 = [("body:3", "Act and the Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_555_defrefs : defRefFaults instr_555 = [] := by decide +kernel

-- ORD-LVIII-2000: Non-Performing Assets and Rehabilitation of Industrial Undertaking (Legal Proceedings) Ordinance, 2000
def instr_556_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "prov", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(2)", "def:chief Executive", "def:CIRC Ordinance", "def:Corporation", "def:industrial undertaking", "def:financial asset", "def:financial institution", "def:non-performing asset", "def:obligor", "def:rules", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "cl:(a)", "prov", "cl:(b)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_556_defs : List String :=
  ["chief Executive", "CIRC Ordinance", "Corporation", "industrial undertaking", "financial asset", "financial institution", "non-performing asset", "obligor", "rules", "Schedule"]
def instr_556_internalRefs : List (String × String × Nat) :=
  [("body:4", "6", 4), ("body:8", "6", 4)]
def instr_556_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-L-2000", 129), ("body:4", "ACT-V-1908", 108), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:4", "ACT-V-1898", 109), ("body:4", "ORD-IX-1984", 564), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finance) Act 1997", 962), ("body:5", "ACT-V-1908", 108), ("body:5", "ACT-V-1908", 108), ("body:5", "ACT-V-1898", 109), ("body:5", "ORD-IX-1984", 564), ("body:5", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "ACT-V-1908", 108), ("body:6", "Credits and Finances Act, 1997", 962), ("body:6", "Companies Ordinance, 1984", 962), ("body:6", "Companies Ordinance, 1984", 962), ("body:8", "ACT-V-1908", 108), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "ORD-IX-1984", 564), ("body:8", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "ORD-IX-1984", 564), ("body:9", "ACT-V-1908", 108), ("body:9", "Banking Companies (Recovery of Loans, Advances. Credits and Finances) Act, 1997", 962), ("body:9", "Companies Ordinance, 1984", 962), ("body:9", "ACT-V-1908", 108), ("body:9", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962)]
def instr_556_defRefs : List (String × String × Nat) :=
  []
def instr_556 : Instr :=
  { code := "ORD-LVIII-2000",
    title := "Non-Performing Assets and Rehabilitation of Industrial Undertaking (Legal Proceedings) Ordinance, 2000",
    year := 2000,
    sections := instr_556_sections,
    defs := instr_556_defs,
    internalRefs := instr_556_internalRefs,
    externalRefs := instr_556_externalRefs,
    defRefs := instr_556_defRefs }
theorem instr_556_internal : internalFaults instr_556 = [] := by decide +kernel
theorem instr_556_omitted : omittedRefFaults instr_556 = [] := by decide +kernel
theorem instr_556_external : externalFaults statuteIndex instr_556 = [("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:4", "Companies Ordinance, 1984"), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finance) Act 1997"), ("body:5", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:5", "Companies Ordinance, 1984"), ("body:6", "Credits and Finances Act, 1997"), ("body:6", "Companies Ordinance, 1984"), ("body:6", "Companies Ordinance, 1984"), ("body:8", "Companies Ordinance, 1984"), ("body:8", "Companies Ordinance, 1984"), ("body:8", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:8", "Companies Ordinance, 1984"), ("body:9", "Banking Companies (Recovery of Loans, Advances. Credits and Finances) Act, 1997"), ("body:9", "Companies Ordinance, 1984"), ("body:9", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_556_defrefs : defRefFaults instr_556 = [] := by decide +kernel

-- ACT-XIII-1915: North-West Frontier Constabulary Act, 1915
def instr_557_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "def:member of the Constabulary", "def:Commandant", "def:active service"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "22", omitted := true, subs := [] }]
def instr_557_defs : List String :=
  ["member of the Constabulary", "Commandant", "active service"]
def instr_557_internalRefs : List (String × String × Nat) :=
  [("body:3A", "3", 2), ("body:6", "5", 5), ("body:7", "3A", 3), ("body:8", "5", 5), ("body:8", "5", 5), ("body:12", "10", 10), ("body:12", "10", 10), ("body:21", "10", 10), ("body:21", "12", 12)]
def instr_557_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:17", "ACT-XXXIX-1952", 584), ("body:17", "ACT-VI-1953", 578), ("body:17", "ORD-XXXV-1961", 646), ("body:18", "ACT-V-1898", 109), ("body:19", "Code of Criminal Procedure, 1998", 962)]
def instr_557_defRefs : List (String × String × Nat) :=
  []
def instr_557 : Instr :=
  { code := "ACT-XIII-1915",
    title := "North-West Frontier Constabulary Act, 1915",
    year := 1915,
    sections := instr_557_sections,
    defs := instr_557_defs,
    internalRefs := instr_557_internalRefs,
    externalRefs := instr_557_externalRefs,
    defRefs := instr_557_defRefs }
theorem instr_557_internal : internalFaults instr_557 = [] := by decide +kernel
theorem instr_557_omitted : omittedRefFaults instr_557 = [] := by decide +kernel
theorem instr_557_external : externalFaults statuteIndex instr_557 = [("body:19", "Code of Criminal Procedure, 1998")] := by decide +kernel
theorem instr_557_defrefs : defRefFaults instr_557 = [] := by decide +kernel

-- ORD-XIX-1961: Notaries Ordinance, 1961
def instr_558_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "def:instrument", "def:Legal practitioner", "def:notary", "def:prescribed", "def:Register"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_558_defs : List String :=
  ["instrument", "Legal practitioner", "notary", "prescribed", "Register"]
def instr_558_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 2), ("body:5", "4", 2), ("body:9", "5", 3), ("body:10", "4", 2), ("body:11", "16", 14), ("body:12", "9", 7), ("body:15", "8", 6)]
def instr_558_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 423), ("body:8", "ACT-XXVI-1881", 548), ("body:16", "ACT-XXVI-1881", 548)]
def instr_558_defRefs : List (String × String × Nat) :=
  []
def instr_558 : Instr :=
  { code := "ORD-XIX-1961",
    title := "Notaries Ordinance, 1961",
    year := 1961,
    sections := instr_558_sections,
    defs := instr_558_defs,
    internalRefs := instr_558_internalRefs,
    externalRefs := instr_558_externalRefs,
    defRefs := instr_558_defRefs }
theorem instr_558_internal : internalFaults instr_558 = [] := by decide +kernel
theorem instr_558_omitted : omittedRefFaults instr_558 = [] := by decide +kernel
theorem instr_558_external : externalFaults statuteIndex instr_558 = [] := by decide +kernel
theorem instr_558_defrefs : defRefFaults instr_558 = [] := by decide +kernel

-- ACT-X-1873: Oath Act, 1873
def instr_559_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_559_defs : List String :=
  []
def instr_559_internalRefs : List (String × String × Nat) :=
  [("body:5", "6", 5), ("body:7", "5", 4), ("body:9", "8", 7), ("body:12", "8", 7), ("body:16", "3", 2), ("body:16", "5", 4)]
def instr_559_externalRefs : List (String × String × Nat) :=
  []
def instr_559_defRefs : List (String × String × Nat) :=
  []
def instr_559 : Instr :=
  { code := "ACT-X-1873",
    title := "Oath Act, 1873",
    year := 1873,
    sections := instr_559_sections,
    defs := instr_559_defs,
    internalRefs := instr_559_internalRefs,
    externalRefs := instr_559_externalRefs,
    defRefs := instr_559_defRefs }
theorem instr_559_internal : internalFaults instr_559 = [] := by decide +kernel
theorem instr_559_omitted : omittedRefFaults instr_559 = [] := by decide +kernel
theorem instr_559_external : externalFaults statuteIndex instr_559 = [] := by decide +kernel
theorem instr_559_defrefs : defRefFaults instr_559 = [] := by decide +kernel

-- ACT-XVI-1881: Obstructions in Fairways Act, 1881
def instr_560_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_560_defs : List String :=
  []
def instr_560_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:4", "2", 1), ("body:9", "8", 7), ("body:10", "2", 1), ("body:10", "8", 7)]
def instr_560_externalRefs : List (String × String × Nat) :=
  []
def instr_560_defRefs : List (String × String × Nat) :=
  []
def instr_560 : Instr :=
  { code := "ACT-XVI-1881",
    title := "Obstructions in Fairways Act, 1881",
    year := 1881,
    sections := instr_560_sections,
    defs := instr_560_defs,
    internalRefs := instr_560_internalRefs,
    externalRefs := instr_560_externalRefs,
    defRefs := instr_560_defRefs }
theorem instr_560_internal : internalFaults instr_560 = [] := by decide +kernel
theorem instr_560_omitted : omittedRefFaults instr_560 = [] := by decide +kernel
theorem instr_560_external : externalFaults statuteIndex instr_560 = [] := by decide +kernel
theorem instr_560_defrefs : defRefFaults instr_560 = [] := by decide +kernel

-- ACT-XIV-2025: Off the Grid (Captive Power Plants) Levy Act, 2025
def instr_561_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "ss:(1)", "cl:(m)", "def:agent", "def:bulk-power consumer", "def:captive power plant", "def:distribution company", "def:levy", "def:LNG", "def:natural gas", "def:NEPRA", "def:prescribed", "def:RLNG", "def:rules", "def:Schedule", "def:self-power generation cost"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] }]
def instr_561_defs : List String :=
  ["agent", "bulk-power consumer", "captive power plant", "distribution company", "levy", "LNG", "natural gas", "NEPRA", "prescribed", "RLNG", "rules", "Schedule", "self-power generation cost"]
def instr_561_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:3", "4", 3), ("body:4", "3", 2)]
def instr_561_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XL-1997", 772), ("body:2", "ACT-XL-1997", 772), ("body:2", "Transmission and Distribution of Electric Power Act, 1997", 962), ("body:3", "ORD-XVII-2002", 569), ("body:6", "ACT-V-2019-2", 743), ("body:7", "ORD-XLIX-2001", 333)]
def instr_561_defRefs : List (String × String × Nat) :=
  []
def instr_561 : Instr :=
  { code := "ACT-XIV-2025",
    title := "Off the Grid (Captive Power Plants) Levy Act, 2025",
    year := 2025,
    sections := instr_561_sections,
    defs := instr_561_defs,
    internalRefs := instr_561_internalRefs,
    externalRefs := instr_561_externalRefs,
    defRefs := instr_561_defRefs }
theorem instr_561_internal : internalFaults instr_561 = [] := by decide +kernel
theorem instr_561_omitted : omittedRefFaults instr_561 = [] := by decide +kernel
theorem instr_561_external : externalFaults statuteIndex instr_561 = [("body:2", "Transmission and Distribution of Electric Power Act, 1997")] := by decide +kernel
theorem instr_561_defrefs : defRefFaults instr_561 = [] := by decide +kernel

-- ORD-VIII-1979: Offence of Qazf (Enforcement of Hadd) Ordinance, 1979
def instr_562_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl", "ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_562_defs : List String :=
  []
def instr_562_internalRefs : List (String × String × Nat) :=
  [("body:17", "7", 4)]
def instr_562_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1979", 562), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:5", "Offence of Zina (Enforcement of Hadood) Ordinance, 1979", 962), ("body:7", "ACT-V-1898", 109), ("body:17", "ACT-V-1898", 109), ("body:17", "ACT-V-1898", 109)]
def instr_562_defRefs : List (String × String × Nat) :=
  []
def instr_562 : Instr :=
  { code := "ORD-VIII-1979",
    title := "Offence of Qazf (Enforcement of Hadd) Ordinance, 1979",
    year := 1979,
    sections := instr_562_sections,
    defs := instr_562_defs,
    internalRefs := instr_562_internalRefs,
    externalRefs := instr_562_externalRefs,
    defRefs := instr_562_defRefs }
theorem instr_562_internal : internalFaults instr_562 = [] := by decide +kernel
theorem instr_562_omitted : omittedRefFaults instr_562 = [] := by decide +kernel
theorem instr_562_external : externalFaults statuteIndex instr_562 = [("body:5", "Offence of Zina (Enforcement of Hadood) Ordinance, 1979")] := by decide +kernel
theorem instr_562_defrefs : defRefFaults instr_562 = [] := by decide +kernel

-- ORD-VII-1979: Offence of Zina (Enforcement of Hudood) Ordinance,1979
def instr_563_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "ss:(3)", "def:adult", "def:confession", "def:Muhsan"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_563_defs : List String :=
  ["adult", "confession", "Muhsan"]
def instr_563_internalRefs : List (String × String × Nat) :=
  [("body:5A", "5", 3), ("body:17", "5", 3)]
def instr_563_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:5A", "ACT-V-1898", 109), ("body:5A", "ACT-XLV-1860", 652), ("body:20", "ACT-V-1898", 109), ("body:20", "ACT-V-1898", 109)]
def instr_563_defRefs : List (String × String × Nat) :=
  []
def instr_563 : Instr :=
  { code := "ORD-VII-1979",
    title := "Offence of Zina (Enforcement of Hudood) Ordinance,1979",
    year := 1979,
    sections := instr_563_sections,
    defs := instr_563_defs,
    internalRefs := instr_563_internalRefs,
    externalRefs := instr_563_externalRefs,
    defRefs := instr_563_defRefs }
theorem instr_563_internal : internalFaults instr_563 = [] := by decide +kernel
theorem instr_563_omitted : omittedRefFaults instr_563 = [] := by decide +kernel
theorem instr_563_external : externalFaults statuteIndex instr_563 = [] := by decide +kernel
theorem instr_563_defrefs : defRefFaults instr_563 = [] := by decide +kernel

-- ORD-VI-1979: Offences Against Property (Enforcement of Hudood) Ordinance, 1979
def instr_564_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "cl:(e)", "cl:(f)", "cl:(g)", "def:adult", "def:authorised medical officer", "def:Hadd", "def:Hirz", "def:Imprisonment for life", "def:tazir"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl", "cl:(h)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_564_defs : List String :=
  ["adult", "authorised medical officer", "Hadd", "Hirz", "Imprisonment for life", "tazir"]
def instr_564_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:13", "7", 6), ("body:16", "7", 6), ("body:17", "9", 8), ("body:18", "10", 9), ("body:18", "11", 10), ("body:19", "12", 11), ("body:20", "17", 16), ("body:20", "7", 6), ("body:24", "9", 8), ("body:24", "17", 16), ("body:24", "17", 16)]
def instr_564_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:14", "ACT-XLV-1860", 652), ("body:20", "ACT-XLV-1860", 652), ("body:23", "ACT-XLV-1860", 652), ("body:23", "ACT-XLV-1860", 652), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109)]
def instr_564_defRefs : List (String × String × Nat) :=
  [("body:19", "Hadd", 2)]
def instr_564 : Instr :=
  { code := "ORD-VI-1979",
    title := "Offences Against Property (Enforcement of Hudood) Ordinance, 1979",
    year := 1979,
    sections := instr_564_sections,
    defs := instr_564_defs,
    internalRefs := instr_564_internalRefs,
    externalRefs := instr_564_externalRefs,
    defRefs := instr_564_defRefs }
theorem instr_564_internal : internalFaults instr_564 = [] := by decide +kernel
theorem instr_564_omitted : omittedRefFaults instr_564 = [] := by decide +kernel
theorem instr_564_external : externalFaults statuteIndex instr_564 = [] := by decide +kernel
theorem instr_564_defrefs : defRefFaults instr_564 = [] := by decide +kernel

-- ORD-IX-1984: Offences in Respect of Banks (Special Courts) Ordinance, 1984
def instr_565_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(d)", "cl:(e)", "def:Code", "def:scheduled offence", "def:Special Court"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_565_defs : List String :=
  ["Code", "scheduled offence", "Special Court"]
def instr_565_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_565_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-1974", 51), ("body:2", "ACT-XXXIII-1956", 833), ("body:2", "ACT-V-1873", 298), ("body:2", "ACT-V-1898", 109), ("body:6", "ACT-XLV-1860", 652)]
def instr_565_defRefs : List (String × String × Nat) :=
  []
def instr_565 : Instr :=
  { code := "ORD-IX-1984",
    title := "Offences in Respect of Banks (Special Courts) Ordinance, 1984",
    year := 1984,
    sections := instr_565_sections,
    defs := instr_565_defs,
    internalRefs := instr_565_internalRefs,
    externalRefs := instr_565_externalRefs,
    defRefs := instr_565_defRefs }
theorem instr_565_internal : internalFaults instr_565 = [] := by decide +kernel
theorem instr_565_omitted : omittedRefFaults instr_565 = [] := by decide +kernel
theorem instr_565_external : externalFaults statuteIndex instr_565 = [] := by decide +kernel
theorem instr_565_defrefs : defRefFaults instr_565 = [] := by decide +kernel

-- ACT-XIX-1923: Official Secrets Act, 1923
def instr_566_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "ss:(8A)", "ss:(9)", "ss:(10)", "ss:(11)", "def:appropriate Government", "def:document", "def:intelligence agency", "def:model", "def:Munitions of war", "def:photograph", "def:prohibited place", "def:sketch", "def:Superintendent of Police", "def:unauthorized access"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_566_defs : List String :=
  ["appropriate Government", "document", "intelligence agency", "model", "Munitions of war", "photograph", "prohibited place", "sketch", "Superintendent of Police", "unauthorized access"]
def instr_566_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:6", "3", 2), ("body:8", "3", 2), ("body:8", "3", 2), ("body:8", "9", 10), ("body:10", "3", 2), ("body:10", "3", 2), ("body:10", "9", 10), ("body:12", "3", 2), ("body:12", "3", 2), ("body:12", "9", 10), ("body:12", "5", 5), ("body:12", "6", 6), ("body:12A", "13", 15), ("body:13", "3", 2), ("body:13", "3", 2), ("body:13", "9", 10), ("body:13", "5", 5), ("body:13", "6", 6)]
def instr_566_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:12", "ACT-V-1898", 109), ("body:13", "ORD-I-1943", 209)]
def instr_566_defRefs : List (String × String × Nat) :=
  []
def instr_566 : Instr :=
  { code := "ACT-XIX-1923",
    title := "Official Secrets Act, 1923",
    year := 1923,
    sections := instr_566_sections,
    defs := instr_566_defs,
    internalRefs := instr_566_internalRefs,
    externalRefs := instr_566_externalRefs,
    defRefs := instr_566_defRefs }
theorem instr_566_internal : internalFaults instr_566 = [] := by decide +kernel
theorem instr_566_omitted : omittedRefFaults instr_566 = [] := by decide +kernel
theorem instr_566_external : externalFaults statuteIndex instr_566 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_566_defrefs : defRefFaults instr_566 = [] := by decide +kernel

-- ACT-II-1913: Official Trustee's Act, 1913
def instr_567_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(4)", "def:the Government", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "32A", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := true, subs := [] }]
def instr_567_defs : List String :=
  ["the Government", "Prescribed"]
def instr_567_internalRefs : List (String × String × Nat) :=
  [("body:30", "20", 19)]
def instr_567_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-II-1882", 882), ("body:16", "ACT-V-1908", 108), ("body:17", "Official Trustees Act, 1864", 962), ("body:20", "ACT-V-1908", 108), ("body:20", "ACT-XLV-1860", 652), ("body:22", "Trusts Act, 1882", 962), ("body:32", "ACT-XVI-1908", 770), ("body:32", "ACT-XVI-1908", 770)]
def instr_567_defRefs : List (String × String × Nat) :=
  []
def instr_567 : Instr :=
  { code := "ACT-II-1913",
    title := "Official Trustee's Act, 1913",
    year := 1913,
    sections := instr_567_sections,
    defs := instr_567_defs,
    internalRefs := instr_567_internalRefs,
    externalRefs := instr_567_externalRefs,
    defRefs := instr_567_defRefs }
theorem instr_567_internal : internalFaults instr_567 = [] := by decide +kernel
theorem instr_567_omitted : omittedRefFaults instr_567 = [] := by decide +kernel
theorem instr_567_external : externalFaults statuteIndex instr_567 = [("body:17", "Official Trustees Act, 1864"), ("body:22", "Trusts Act, 1882")] := by decide +kernel
theorem instr_567_defrefs : defRefFaults instr_567 = [] := by decide +kernel

-- ORD-XXVIII-2001: Oil and Gas Development Corporation (Re-Organization) Ordinance, 2001
def instr_568_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Company", "def:Corporation", "def:effective date", "def:OGDC Ordinance"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)"] }]
def instr_568_defs : List String :=
  ["Company", "Corporation", "effective date", "OGDC Ordinance"]
def instr_568_internalRefs : List (String × String × Nat) :=
  []
def instr_568_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:7", "Oil and Gas Development Corporation Ordinance, 1961", 962)]
def instr_568_defRefs : List (String × String × Nat) :=
  []
def instr_568 : Instr :=
  { code := "ORD-XXVIII-2001",
    title := "Oil and Gas Development Corporation (Re-Organization) Ordinance, 2001",
    year := 2001,
    sections := instr_568_sections,
    defs := instr_568_defs,
    internalRefs := instr_568_internalRefs,
    externalRefs := instr_568_externalRefs,
    defRefs := instr_568_defRefs }
theorem instr_568_internal : internalFaults instr_568 = [] := by decide +kernel
theorem instr_568_omitted : omittedRefFaults instr_568 = [] := by decide +kernel
theorem instr_568_external : externalFaults statuteIndex instr_568 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961"), ("body:3", "Companies Ordinance, 1984"), ("body:7", "Oil and Gas Development Corporation Ordinance, 1961")] := by decide +kernel
theorem instr_568_defrefs : defRefFaults instr_568 = [] := by decide +kernel

-- ORD-V-2026: Oil and Gas Regulatory Authority (Amendment) Ordinance, 2026
def instr_569_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_569_defs : List String :=
  []
def instr_569_internalRefs : List (String × String × Nat) :=
  []
def instr_569_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-2002", 569)]
def instr_569_defRefs : List (String × String × Nat) :=
  []
def instr_569 : Instr :=
  { code := "ORD-V-2026",
    title := "Oil and Gas Regulatory Authority (Amendment) Ordinance, 2026",
    year := 2026,
    sections := instr_569_sections,
    defs := instr_569_defs,
    internalRefs := instr_569_internalRefs,
    externalRefs := instr_569_externalRefs,
    defRefs := instr_569_defRefs }
theorem instr_569_internal : internalFaults instr_569 = [] := by decide +kernel
theorem instr_569_omitted : omittedRefFaults instr_569 = [] := by decide +kernel
theorem instr_569_external : externalFaults statuteIndex instr_569 = [] := by decide +kernel
theorem instr_569_defrefs : defRefFaults instr_569 = [] := by decide +kernel

-- ORD-XVII-2002: Oil and Gas Regulatory Authority (OGRA) Ordinance , 2002
def instr_570_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "def:Authority", "def:Chairman", "def:CNG", "def:consumer", "def:crude oil", "def:decision", "def:decide", "def:distribution", "def:facility", "def:financial year", "def:installation", "def:licence", "def:licensee", "def:LPG", "def:LNG", "def:marketing of refined oil products", "def:Member", "def:natural gas", "def:NGRA", "def:NGRA Ordinance", "def:offshore area", "def:oil", "def:person", "def:petroleum", "def:petroleum rights", "def:pipeline", "def:policy guidelines", "def:prescribe", "def:public emergency", "def:record", "def:refined oil products", "def:refinery", "def:regulated activity", "def:regulations", "def:retail consumer for natural gas", "def:retail consumer for oil", "def:RLNG", "def:rules", "def:sale", "def:strategic petroleum storage", "def:tariff", "def:transmission", "def:transportation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "scl:(ii)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "43B", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] }]
def instr_570_defs : List String :=
  ["Authority", "Chairman", "CNG", "consumer", "crude oil", "decision", "decide", "distribution", "facility", "financial year", "installation", "licence", "licensee", "LPG", "LNG", "marketing of refined oil products", "Member", "natural gas", "NGRA", "NGRA Ordinance", "offshore area", "oil", "person", "petroleum", "petroleum rights", "pipeline", "policy guidelines", "prescribe", "public emergency", "record", "refined oil products", "refinery", "regulated activity", "regulations", "retail consumer for natural gas", "retail consumer for oil", "RLNG", "rules", "sale", "strategic petroleum storage", "tariff", "transmission", "transportation"]
def instr_570_internalRefs : List (String × String × Nat) :=
  [("body:1", "6", 5), ("body:1", "23", 22), ("body:1", "23", 22), ("body:1", "44", 45), ("body:1", "44", 45), ("body:1", "6", 5), ("body:1", "23", 22), ("body:1", "23", 22), ("body:1", "44", 45), ("body:1", "44", 45), ("body:2", "3", 2), ("body:6", "41", 40), ("body:6", "42", 41), ("body:6", "21", 20), ("body:8", "43B", 44), ("body:8", "23", 22), ("body:12", "10", 9), ("body:19", "38", 37), ("body:21", "8", 7), ("body:42", "10", 9), ("body:44", "3", 2), ("body:44", "5", 4), ("body:44", "43", 42)]
def instr_570_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-I-2000", 544), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Regulation of Mines and Mineral Development (Government Control) Act, 1948", 962), ("body:8", "ORD-I-1967", 543), ("body:8", "ORD-XLIX-2001", 333), ("body:15", "ACT-LXXI-1973", 102), ("body:16", "ACT-XLV-1860", 652), ("body:17", "ORD-X-1961", 87), ("body:21", "Petroleum Products (Petroleum Development Levy) Ordinance, 1961", 962), ("body:33", "ACT-I-1894", 409), ("body:44", "ORD-I-2000", 544), ("body:46", "ORD-I-2000", 544)]
def instr_570_defRefs : List (String × String × Nat) :=
  []
def instr_570 : Instr :=
  { code := "ORD-XVII-2002",
    title := "Oil and Gas Regulatory Authority (OGRA) Ordinance , 2002",
    year := 2002,
    sections := instr_570_sections,
    defs := instr_570_defs,
    internalRefs := instr_570_internalRefs,
    externalRefs := instr_570_externalRefs,
    defRefs := instr_570_defRefs }
theorem instr_570_internal : internalFaults instr_570 = [] := by decide +kernel
theorem instr_570_omitted : omittedRefFaults instr_570 = [] := by decide +kernel
theorem instr_570_external : externalFaults statuteIndex instr_570 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Regulation of Mines and Mineral Development (Government Control) Act, 1948"), ("body:21", "Petroleum Products (Petroleum Development Levy) Ordinance, 1961")] := by decide +kernel
theorem instr_570_defrefs : defRefFaults instr_570 = [] := by decide +kernel

-- ACT-IX-1946: Oil Seeds Committee Act, 1946
def instr_571_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Collector", "def:grower", "def:mill", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "17A", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_571_defs : List String :=
  ["Collector", "grower", "mill", "prescribed"]
def instr_571_internalRefs : List (String × String × Nat) :=
  [("body:11", "10", 9), ("body:11", "3", 2), ("body:11", "10", 9), ("body:12", "11", 10), ("body:12", "11", 10), ("body:17A", "17", 16), ("body:19", "17", 16)]
def instr_571_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240)]
def instr_571_defRefs : List (String × String × Nat) :=
  []
def instr_571 : Instr :=
  { code := "ACT-IX-1946",
    title := "Oil Seeds Committee Act, 1946",
    year := 1946,
    sections := instr_571_sections,
    defs := instr_571_defs,
    internalRefs := instr_571_internalRefs,
    externalRefs := instr_571_externalRefs,
    defRefs := instr_571_defRefs }
theorem instr_571_internal : internalFaults instr_571 = [] := by decide +kernel
theorem instr_571_omitted : omittedRefFaults instr_571 = [] := by decide +kernel
theorem instr_571_external : externalFaults statuteIndex instr_571 = [] := by decide +kernel
theorem instr_571_defrefs : defRefFaults instr_571 = [] := by decide +kernel

-- ACT-XV-1977: Organization of the Islamic Conference (Immunities and Privileges) Act, 1977
def instr_572_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] }]
def instr_572_defs : List String :=
  []
def instr_572_internalRefs : List (String × String × Nat) :=
  []
def instr_572_externalRefs : List (String × String × Nat) :=
  []
def instr_572_defRefs : List (String × String × Nat) :=
  []
def instr_572 : Instr :=
  { code := "ACT-XV-1977",
    title := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977",
    year := 1977,
    sections := instr_572_sections,
    defs := instr_572_defs,
    internalRefs := instr_572_internalRefs,
    externalRefs := instr_572_externalRefs,
    defRefs := instr_572_defRefs }
theorem instr_572_internal : internalFaults instr_572 = [] := by decide +kernel
theorem instr_572_omitted : omittedRefFaults instr_572 = [] := by decide +kernel
theorem instr_572_external : externalFaults statuteIndex instr_572 = [] := by decide +kernel
theorem instr_572_defrefs : defRefFaults instr_572 = [] := by decide +kernel

-- ACT-XVI-2021: PAF Air War College Institute Act, 2021
def instr_573_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:Academic Council", "def:Advance Studies and Research Board", "def:affiliated college", "def:Authority", "def:Board of Faculty", "def:Board of Studies", "def:Chancellor", "def:Chairman", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Deputy President", "def:faculty", "def:Finance and Planning Committee", "def:Government", "def:institute", "def:Patron", "def:President", "def:prescribed", "def:Representation Committee", "def:Selection Board", "def:Senate", "def:rules", "def:Syndicate", "def:teachers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_573_defs : List String :=
  ["Academic Council", "Advance Studies and Research Board", "affiliated college", "Authority", "Board of Faculty", "Board of Studies", "Chancellor", "Chairman", "Commission", "constituent college", "Dean", "department", "Deputy President", "faculty", "Finance and Planning Committee", "Government", "institute", "Patron", "President", "prescribed", "Representation Committee", "Selection Board", "Senate", "rules", "Syndicate", "teachers"]
def instr_573_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:8", "24", 22), ("body:8", "18", 17), ("body:9", "18", 17), ("body:17", "24", 22), ("body:18", "26", 25), ("body:20", "24", 22), ("body:23", "17", 16), ("body:23", "20", 19), ("body:23", "22", 21), ("body:27", "6", 5), ("body:40", "26", 25), ("body:40", "27", 26), ("body:41", "17", 16)]
def instr_573_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:21", "ACT-II-1882", 882), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 734)]
def instr_573_defRefs : List (String × String × Nat) :=
  []
def instr_573 : Instr :=
  { code := "ACT-XVI-2021",
    title := "PAF Air War College Institute Act, 2021",
    year := 2021,
    sections := instr_573_sections,
    defs := instr_573_defs,
    internalRefs := instr_573_internalRefs,
    externalRefs := instr_573_externalRefs,
    defRefs := instr_573_defRefs }
theorem instr_573_internal : internalFaults instr_573 = [] := by decide +kernel
theorem instr_573_omitted : omittedRefFaults instr_573 = [] := by decide +kernel
theorem instr_573_external : externalFaults statuteIndex instr_573 = [("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_573_defrefs : defRefFaults instr_573 = [] := by decide +kernel

-- ACT-XLVII-1950: Pakistan (Army and Air Force) Reserves Act, 1950
def instr_574_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:prescribed", "def:Reserves", "def:reservist"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] }]
def instr_574_defs : List String :=
  ["prescribed", "Reserves", "reservist"]
def instr_574_internalRefs : List (String × String × Nat) :=
  []
def instr_574_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1952", 584), ("body:4", "ACT-VI-1953", 578)]
def instr_574_defRefs : List (String × String × Nat) :=
  []
def instr_574 : Instr :=
  { code := "ACT-XLVII-1950",
    title := "Pakistan (Army and Air Force) Reserves Act, 1950",
    year := 1950,
    sections := instr_574_sections,
    defs := instr_574_defs,
    internalRefs := instr_574_internalRefs,
    externalRefs := instr_574_externalRefs,
    defRefs := instr_574_defRefs }
theorem instr_574_internal : internalFaults instr_574 = [] := by decide +kernel
theorem instr_574_omitted : omittedRefFaults instr_574 = [] := by decide +kernel
theorem instr_574_external : externalFaults statuteIndex instr_574 = [] := by decide +kernel
theorem instr_574_defrefs : defRefFaults instr_574 = [] := by decide +kernel

-- ORD-XII-1948: Pakistan (Exchange of Prisoners) Ordinance, 1948
def instr_575_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:prison", "def:prisoner", "def:transferable prisoner", "def:repatriated prisoner", "def:prescribed"] }]
def instr_575_defs : List String :=
  ["prison", "prisoner", "transferable prisoner", "repatriated prisoner", "prescribed"]
def instr_575_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:8", "7", 6), ("body:9", "8", 7), ("body:16", "11", 10), ("body:17", "3", 2), ("body:17", "7", 6), ("body:18", "6", 5), ("body:18", "9", 8)]
def instr_575_externalRefs : List (String × String × Nat) :=
  [("body:6", "Code of Criminal Procedure, 1908", 962), ("body:11", "ACT-V-1898", 109), ("body:16", "ACT-V-1898", 109)]
def instr_575_defRefs : List (String × String × Nat) :=
  []
def instr_575 : Instr :=
  { code := "ORD-XII-1948",
    title := "Pakistan (Exchange of Prisoners) Ordinance, 1948",
    year := 1948,
    sections := instr_575_sections,
    defs := instr_575_defs,
    internalRefs := instr_575_internalRefs,
    externalRefs := instr_575_externalRefs,
    defRefs := instr_575_defRefs }
theorem instr_575_internal : internalFaults instr_575 = [] := by decide +kernel
theorem instr_575_omitted : omittedRefFaults instr_575 = [] := by decide +kernel
theorem instr_575_external : externalFaults statuteIndex instr_575 = [("body:6", "Code of Criminal Procedure, 1908")] := by decide +kernel
theorem instr_575_defrefs : defRefFaults instr_575 = [] := by decide +kernel

-- ACT-IV-2013: Pakistan Academy of Letters' Act, 2013
def instr_576_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:Academy", "def:Board", "def:Chairman of the Board", "def:Chairman of the Academy", "def:Director-General", "def:employees", "def:Member", "def:prescribed", "def:rules", "def:regulations", "def:secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_576_defs : List String :=
  ["Academy", "Board", "Chairman of the Board", "Chairman of the Academy", "Director-General", "employees", "Member", "prescribed", "rules", "regulations", "secretary"]
def instr_576_internalRefs : List (String × String × Nat) :=
  [("body:5", "12", 11)]
def instr_576_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 652)]
def instr_576_defRefs : List (String × String × Nat) :=
  []
def instr_576 : Instr :=
  { code := "ACT-IV-2013",
    title := "Pakistan Academy of Letters' Act, 2013",
    year := 2013,
    sections := instr_576_sections,
    defs := instr_576_defs,
    internalRefs := instr_576_internalRefs,
    externalRefs := instr_576_externalRefs,
    defRefs := instr_576_defRefs }
theorem instr_576_internal : internalFaults instr_576 = [] := by decide +kernel
theorem instr_576_omitted : omittedRefFaults instr_576 = [] := by decide +kernel
theorem instr_576_external : externalFaults statuteIndex instr_576 = [] := by decide +kernel
theorem instr_576_defrefs : defRefFaults instr_576 = [] := by decide +kernel

-- ORD-XXVIII-2000: Pakistan Aeronautical Complex Board Ordinance, 2000
def instr_577_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Board", "def:Chairman", "def:factory", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_577_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_577_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_577_externalRefs : List (String × String × Nat) :=
  []
def instr_577_defRefs : List (String × String × Nat) :=
  []
def instr_577 : Instr :=
  { code := "ORD-XXVIII-2000",
    title := "Pakistan Aeronautical Complex Board Ordinance, 2000",
    year := 2000,
    sections := instr_577_sections,
    defs := instr_577_defs,
    internalRefs := instr_577_internalRefs,
    externalRefs := instr_577_externalRefs,
    defRefs := instr_577_defRefs }
theorem instr_577_internal : internalFaults instr_577 = [] := by decide +kernel
theorem instr_577_omitted : omittedRefFaults instr_577 = [] := by decide +kernel
theorem instr_577_external : externalFaults statuteIndex instr_577 = [] := by decide +kernel
theorem instr_577_defrefs : defRefFaults instr_577 = [] := by decide +kernel

-- ORD-XXXVIII-1981: Pakistan Agricultural Research Council Ordinance, 1981
def instr_578_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:agriculture", "def:Board", "def:Chairman", "def:Council", "def:Executive Committee", "def:Prescribed", "def:President", "def:research establishment", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "prov", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] }]
def instr_578_defs : List String :=
  ["agriculture", "Board", "Chairman", "Council", "Executive Committee", "Prescribed", "President", "research establishment", "regulations", "rules"]
def instr_578_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_578_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XXVII-1940", 12), ("body:19", "ORD-X-1961", 87), ("body:20", "Business Profits Tax Act, 1947", 962), ("body:20", "Gift-tax Act, 1963", 962), ("body:20", "Wealth-tax Act, 1963", 962), ("body:20", "Income Tax Ordinance, 1979", 962), ("body:21", "Trusts Act, 1882", 962), ("body:27", "ACT-XLV-1860", 652), ("body:28", "Industrial Relations Ordinance, 1969", 962), ("body:30", "ACT-IX-1908", 431)]
def instr_578_defRefs : List (String × String × Nat) :=
  []
def instr_578 : Instr :=
  { code := "ORD-XXXVIII-1981",
    title := "Pakistan Agricultural Research Council Ordinance, 1981",
    year := 1981,
    sections := instr_578_sections,
    defs := instr_578_defs,
    internalRefs := instr_578_internalRefs,
    externalRefs := instr_578_externalRefs,
    defRefs := instr_578_defRefs }
theorem instr_578_internal : internalFaults instr_578 = [] := by decide +kernel
theorem instr_578_omitted : omittedRefFaults instr_578 = [] := by decide +kernel
theorem instr_578_external : externalFaults statuteIndex instr_578 = [("body:20", "Business Profits Tax Act, 1947"), ("body:20", "Gift-tax Act, 1963"), ("body:20", "Wealth-tax Act, 1963"), ("body:20", "Income Tax Ordinance, 1979"), ("body:21", "Trusts Act, 1882"), ("body:28", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_578_defrefs : defRefFaults instr_578 = [] := by decide +kernel

-- ACT-VI-1953: Pakistan Air Force (PAF) Act, 1953
def instr_579_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "scl:(i)", "scl:(ii)", "cl:(e)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xa)", "cl:(xb)", "cl:(xi)", "cl:(xii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "cl:(xixa)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:aircraft", "def:aircraft material", "def:Air Force", "def:Air Force custody", "def:Air Force law", "def:Air Force reward", "def:airman", "def:air officer", "def:air signal", "def:Chief of the Air Staff", "def:civil offence", "def:civil prison", "def:court-martial", "def:criminal court", "def:enemy", "def:the Forces", "def:the Government", "def:Islamic Law", "def:Judge Advocate General", "def:non-commissioned officer", "def:notification", "def:offence", "def:officer", "def:prescribed", "def:provost-marshal", "def:regulation", "def:unit", "def:Warrant officer"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10C", omitted := false, subs := [] },
   { ctx := "body", label := "10D", omitted := true, subs := [] },
   { ctx := "body", label := "10E", omitted := true, subs := [] },
   { ctx := "body", label := "10F", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "prov", "expl"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "106A", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "125", omitted := true, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "126A", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "136", omitted := true, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "160", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "161", omitted := false, subs := [] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "162A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "162B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "163", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "163A", omitted := false, subs := [] },
   { ctx := "body", label := "163B", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "166", omitted := false, subs := [] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "169", omitted := false, subs := [] },
   { ctx := "body", label := "170", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := ["scl:(i)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "178", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := [] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "186", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "187", omitted := false, subs := [] },
   { ctx := "body", label := "188", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "189", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "190", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "191", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "192", omitted := false, subs := [] },
   { ctx := "body", label := "193", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "194", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "195", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "196", omitted := false, subs := [] },
   { ctx := "body", label := "197", omitted := false, subs := [] },
   { ctx := "body", label := "198", omitted := false, subs := [] },
   { ctx := "body", label := "199", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "200", omitted := false, subs := [] },
   { ctx := "body", label := "201", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "def:service and other debts in camp or quarters", "def:representation", "def:representative"] },
   { ctx := "body", label := "202", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "203", omitted := false, subs := [] },
   { ctx := "body", label := "204", omitted := true, subs := [] }]
def instr_579_defs : List String :=
  ["aircraft", "aircraft material", "Air Force", "Air Force custody", "Air Force law", "Air Force reward", "airman", "air officer", "air signal", "Chief of the Air Staff", "civil offence", "civil prison", "court-martial", "criminal court", "enemy", "the Forces", "the Government", "Islamic Law", "Judge Advocate General", "non-commissioned officer", "notification", "offence", "officer", "prescribed", "provost-marshal", "regulation", "unit", "Warrant officer", "service and other debts in camp or quarters", "representation", "representative"]
def instr_579_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3", "2", 1), ("body:3A", "2", 1), ("body:4", "10A", 11), ("body:5", "2", 1), ("body:6", "2", 1), ("body:7", "2", 1), ("body:7", "2", 1), ("body:10", "4", 4), ("body:14", "13", 19), ("body:18", "10A", 11), ("body:18", "10B", 12), ("body:18", "10C", 13), ("body:18", "10D", 14), ("body:18", "10E", 15), ("body:18", "10F", 16), ("body:31", "28", 34), ("body:31", "29", 35), ("body:55", "54", 60), ("body:56", "26", 32), ("body:56", "27", 33), ("body:67", "34", 40), ("body:67", "66", 72), ("body:68", "34", 40), ("body:68", "66", 72), ("body:69", "34", 40), ("body:69", "37", 43), ("body:70", "34", 40), ("body:70", "66", 72), ("body:71", "72", 78), ("body:71", "82", 88), ("body:71", "86", 92), ("body:71", "2", 1), ("body:73", "71", 77), ("body:74", "34", 40), ("body:74", "70", 76), ("body:74", "73", 79), ("body:75", "73", 79), ("body:78", "73", 79), ("body:81", "82", 88), ("body:81", "86", 92), ("body:82", "83", 89), ("body:82", "84", 90), ("body:82", "91", 97), ("body:83", "82", 88), ("body:83", "34", 40), ("body:83", "35", 41), ("body:83", "36", 42), ("body:83", "37", 43), ("body:83", "38", 44), ("body:83", "40", 46), ("body:83", "42", 48), ("body:83", "34", 40), ("body:83", "71", 77), ("body:84", "82", 88), ("body:84", "82", 88), ("body:85", "82", 88), ("body:85", "82", 88), ("body:86", "42", 48), ("body:86", "62", 68), ("body:86", "63", 69), ("body:87", "86", 92), ("body:87", "89", 95), ("body:88", "82", 88), ("body:88", "86", 92), ("body:88", "89", 95), ("body:89", "87", 93), ("body:89", "88", 94), ("body:89", "82", 88), ("body:90", "94", 100), ("body:90", "86", 92), ("body:90", "86", 92), ("body:90", "86", 92), ("body:90", "71", 77), ("body:91", "94", 100), ("body:91", "82", 88), ("body:91", "82", 88), ("body:91", "82", 88), ("body:91", "86", 92), ("body:91", "71", 77), ("body:91", "82", 88), ("body:92", "91", 97), ("body:93", "90", 96), ("body:93", "91", 97), ("body:94", "90", 96), ("body:94", "91", 97), ("body:98", "90", 96), ("body:98", "91", 97), ("body:98", "97", 103), ("body:100", "98", 104), ("body:100", "99", 105), ("body:100", "96", 102), ("body:103", "101", 107), ("body:107", "82", 88), ("body:111", "109", 116), ("body:111", "110", 117), ("body:119", "82", 88), ("body:119", "86", 92), ("body:119", "161", 169), ("body:119", "161", 169), ("body:120", "37", 43), ("body:120", "52", 58), ("body:120", "71", 77), ("body:121", "37", 43), ("body:121", "52", 58), ("body:123", "82", 88), ("body:123", "86", 92), ("body:134", "133", 141), ("body:137", "52", 58), ("body:137", "71", 77), ("body:142", "82", 88), ("body:142", "86", 92), ("body:144", "143", 151), ("body:144", "143", 151), ("body:145", "144", 152), ("body:145", "144", 152), ("body:146", "143", 151), ("body:146", "144", 152), ("body:147", "143", 151), ("body:154", "152", 160), ("body:154", "153", 161), ("body:156", "152", 160), ("body:156", "153", 161), ("body:156", "73", 79), ("body:159", "177", 189), ("body:166", "165", 177), ("body:169", "165", 177), ("body:169", "167", 179), ("body:172", "71", 77), ("body:175", "174", 186), ("body:179", "79", 85), ("body:179", "177", 189), ("body:181", "180", 192), ("body:181", "180", 192), ("body:182", "180", 192), ("body:184", "180", 192), ("body:185", "180", 192), ("body:185", "180", 192), ("body:185", "180", 192), ("body:186", "184", 196), ("body:186", "185", 197), ("body:187", "180", 192), ("body:187", "184", 196), ("body:188", "180", 192), ("body:188", "180", 192), ("body:188", "184", 196), ("body:190", "189", 201), ("body:191", "189", 201), ("body:191", "190", 202), ("body:191", "189", 201), ("body:191", "190", 202), ("body:191", "189", 201), ("body:192", "193", 205), ("body:192", "198", 210), ("body:194", "193", 205), ("body:195", "193", 205), ("body:195", "194", 206), ("body:196", "193", 205), ("body:196", "194", 206), ("body:196", "195", 207), ("body:197", "193", 205), ("body:198", "193", 205), ("body:198", "193", 205), ("body:199", "193", 205), ("body:199", "198", 210), ("body:199", "193", 205), ("body:199", "198", 210), ("body:199", "193", 205), ("body:202", "99", 105), ("body:203", "202", 214)]
def instr_579_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Air Force Act, 1932", 962), ("body:2", "ACT-XLVII-1950", 573), ("body:2", "Secrets Act, 1923", 962), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ORD-XXXV-1961", 646), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-IX-1894", 717), ("body:4", "ACT-XLV-1860", 652), ("body:17", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:107", "ACT-XXXIX-1952", 584), ("body:107", "ORD-XXXV-1961", 646), ("body:134", "Evidence Act, 1872", 962), ("body:135", "ACT-V-1898", 109), ("body:135", "ACT-V-1898", 109), ("body:137", "ACT-V-1898", 109), ("body:149", "ACT-V-1898", 109), ("body:150", "ACT-XLV-1860", 652), ("body:150", "ACT-V-1898", 109), ("body:162B", "Pakistan Air Force (Amendment) Act, 1992", 962), ("body:163", "ORD-VII-1979", 562), ("body:163A", "ORD-VI-1979", 563), ("body:163B", "ORD-IX-1979", 230), ("body:172", "ACT-V-1898", 109), ("body:174", "ACT-IX-1894", 717), ("body:191", "Lunacy Act, 1912", 962), ("body:199", "Lunacy Act, 1912", 962)]
def instr_579_defRefs : List (String × String × Nat) :=
  []
def instr_579 : Instr :=
  { code := "ACT-VI-1953",
    title := "Pakistan Air Force (PAF) Act, 1953",
    year := 1953,
    sections := instr_579_sections,
    defs := instr_579_defs,
    internalRefs := instr_579_internalRefs,
    externalRefs := instr_579_externalRefs,
    defRefs := instr_579_defRefs }
theorem instr_579_internal : internalFaults instr_579 = [] := by decide +kernel
theorem instr_579_omitted : omittedRefFaults instr_579 = [("body:18", "10D"), ("body:18", "10E"), ("body:18", "10F")] := by decide +kernel
theorem instr_579_external : externalFaults statuteIndex instr_579 = [("body:2", "Indian Air Force Act, 1932"), ("body:2", "Secrets Act, 1923"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:17", "the Constitution of the Islamic Republic of Pakistan"), ("body:134", "Evidence Act, 1872"), ("body:162B", "Pakistan Air Force (Amendment) Act, 1992"), ("body:191", "Lunacy Act, 1912"), ("body:199", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_579_defrefs : defRefFaults instr_579 = [] := by decide +kernel

-- ACT-L-2023: Pakistan Air Safety Investigation Act, 2023
def instr_580_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:accident", "def:accredited representative", "def:Act", "def:advisor", "def:aircraft", "def:Authority", "def:Aviation undertaking", "def:Bureau", "def:Convention", "def:Director", "def:Federal Investigation Agency", "def:incident", "def:information", "def:investigation", "def:investigator", "def:Minister", "def:operator", "def:rules", "def:Secretary", "def:serious incident", "def:State"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "cl:(d)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] }]
def instr_580_defs : List String :=
  ["accident", "accredited representative", "Act", "advisor", "aircraft", "Authority", "Aviation undertaking", "Bureau", "Convention", "Director", "Federal Investigation Agency", "incident", "information", "investigation", "investigator", "Minister", "operator", "rules", "Secretary", "serious incident", "State"]
def instr_580_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "11", 10), ("body:14", "13", 12), ("body:16", "15", 14), ("body:24", "20", 19), ("body:25", "13", 12), ("body:30", "21", 20), ("body:30", "23", 22), ("body:30", "24", 23), ("body:30", "26", 25), ("body:34", "32", 31)]
def instr_580_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Air Safety Investigations Act, 2023", 962), ("body:2", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:2", "ACT-VIII-1975", 251), ("body:30", "ACT-V-1898", 109), ("body:43", "ORD-XXXII-1960", 98)]
def instr_580_defRefs : List (String × String × Nat) :=
  []
def instr_580 : Instr :=
  { code := "ACT-L-2023",
    title := "Pakistan Air Safety Investigation Act, 2023",
    year := 2023,
    sections := instr_580_sections,
    defs := instr_580_defs,
    internalRefs := instr_580_internalRefs,
    externalRefs := instr_580_externalRefs,
    defRefs := instr_580_defRefs }
theorem instr_580_internal : internalFaults instr_580 = [] := by decide +kernel
theorem instr_580_omitted : omittedRefFaults instr_580 = [] := by decide +kernel
theorem instr_580_external : externalFaults statuteIndex instr_580 = [("body:2", "Pakistan Air Safety Investigations Act, 2023"), ("body:2", "Pakistan Civil Aviation Ordinance, 1982")] := by decide +kernel
theorem instr_580_defrefs : defRefFaults instr_580 = [] := by decide +kernel

-- ACT-XLV-2023: Pakistan Airports Authority Act, 2023
def instr_581_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "def:Act", "def:aircraft", "def:air navigation services", "def:airport", "def:airport manager", "def:Airport Order", "def:Airport Security Force", "def:Authority", "def:authorized officer", "def:Board", "def:Chairperson", "def:Collector", "def:Director General", "def:Federal Government", "def:member", "def:member of a committee", "def:meteorological services", "def:Minister", "def:Pakistan Civil Aviation Authority", "def:prescribed", "def:Prime Minister", "def:private Member", "def:regulations", "def:rules", "def:Schedule", "def:Secretary", "def:Secretary of the Board"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(h)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(1a)", "ss:(1b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "17A", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(c)", "cl:(d)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(in)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] }]
def instr_581_defs : List String :=
  ["Act", "aircraft", "air navigation services", "airport", "airport manager", "Airport Order", "Airport Security Force", "Authority", "authorized officer", "Board", "Chairperson", "Collector", "Director General", "Federal Government", "member", "member of a committee", "meteorological services", "Minister", "Pakistan Civil Aviation Authority", "prescribed", "Prime Minister", "private Member", "regulations", "rules", "Schedule", "Secretary", "Secretary of the Board"]
def instr_581_internalRefs : List (String × String × Nat) :=
  [("body:2", "68", 68), ("body:2", "6", 5), ("body:13", "65", 65), ("body:15", "34", 34), ("body:15", "9", 8), ("body:49", "39", 39), ("body:49", "43", 43), ("body:49", "40", 40), ("body:49", "41", 41), ("body:49", "42", 42), ("body:50", "39", 39), ("body:51", "39", 39), ("body:54", "59", 59), ("body:54", "60", 60), ("body:62", "59", 59), ("body:62", "60", 60)]
def instr_581_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXVII-1975", 16), ("body:2", "Civil Aviation Ordinance, 1982", 962), ("body:17", "ACT-XLV-1860", 652), ("body:21", "ACT-I-1894", 409), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-XLV-1860", 652), ("body:24", "ACT-V-1898", 109), ("body:38", "Income Tax Act, 2001", 962), ("body:53", "Part XII of the Merchant Shipping Ordinance, 2001", 962), ("body:56", "ACT-X-2012", 338), ("body:64", "ACT-VIII-1975", 251), ("body:71", "ACT-LXXVII-1975", 16), ("body:72", "ACT-XLIX-2023", 592), ("body:72", "ORD-XXXII-1960", 98), ("body:72", "ORD-XXX-1982", 593)]
def instr_581_defRefs : List (String × String × Nat) :=
  []
def instr_581 : Instr :=
  { code := "ACT-XLV-2023",
    title := "Pakistan Airports Authority Act, 2023",
    year := 2023,
    sections := instr_581_sections,
    defs := instr_581_defs,
    internalRefs := instr_581_internalRefs,
    externalRefs := instr_581_externalRefs,
    defRefs := instr_581_defRefs }
theorem instr_581_internal : internalFaults instr_581 = [] := by decide +kernel
theorem instr_581_omitted : omittedRefFaults instr_581 = [] := by decide +kernel
theorem instr_581_external : externalFaults statuteIndex instr_581 = [("body:2", "Civil Aviation Ordinance, 1982"), ("body:38", "Income Tax Act, 2001"), ("body:53", "Part XII of the Merchant Shipping Ordinance, 2001")] := by decide +kernel
theorem instr_581_defrefs : defRefFaults instr_581 = [] := by decide +kernel

-- ORD-XLIX-1979: Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979
def instr_582_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:animal", "def:animal product", "def:carcase", "def:diseased", "def:fodder", "def:health certificate", "def:litter", "def:prescribed", "def:points of exit", "def:quarantine", "def:Quarantine Officer", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] }]
def instr_582_defs : List String :=
  ["animal", "animal product", "carcase", "diseased", "fodder", "health certificate", "litter", "prescribed", "points of exit", "quarantine", "Quarantine Officer", "rules"]
def instr_582_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_582_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IV-1969", 150), ("body:8", "ACT-IV-1969", 150)]
def instr_582_defRefs : List (String × String × Nat) :=
  []
def instr_582 : Instr :=
  { code := "ORD-XLIX-1979",
    title := "Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979",
    year := 1979,
    sections := instr_582_sections,
    defs := instr_582_defs,
    internalRefs := instr_582_internalRefs,
    externalRefs := instr_582_externalRefs,
    defRefs := instr_582_defRefs }
theorem instr_582_internal : internalFaults instr_582 = [] := by decide +kernel
theorem instr_582_omitted : omittedRefFaults instr_582 = [] := by decide +kernel
theorem instr_582_external : externalFaults statuteIndex instr_582 = [] := by decide +kernel
theorem instr_582_defrefs : defRefFaults instr_582 = [] := by decide +kernel

-- ACT-XXXVI-1952: Pakistan Armed Forces Nursing Service Act, 1952
def instr_583_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:prescribed", "def:regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_583_defs : List String :=
  ["prescribed", "regulations"]
def instr_583_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:8", "4", 3)]
def instr_583_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1952", 584), ("body:4", "ACT-VI-1953", 578), ("body:4", "ORD-XXXV-1961", 646), ("body:9", "ACT-XXXIX-1952", 584), ("body:9", "ACT-VI-1953", 578), ("body:9", "ORD-XXXV-1961", 646), ("body:9", "ACT-XXXIX-1952", 584), ("body:9", "ACT-VI-1953", 578), ("body:9", "ORD-XXXV-1961", 646)]
def instr_583_defRefs : List (String × String × Nat) :=
  []
def instr_583 : Instr :=
  { code := "ACT-XXXVI-1952",
    title := "Pakistan Armed Forces Nursing Service Act, 1952",
    year := 1952,
    sections := instr_583_sections,
    defs := instr_583_defs,
    internalRefs := instr_583_internalRefs,
    externalRefs := instr_583_externalRefs,
    defRefs := instr_583_defRefs }
theorem instr_583_internal : internalFaults instr_583 = [] := by decide +kernel
theorem instr_583_omitted : omittedRefFaults instr_583 = [] := by decide +kernel
theorem instr_583_external : externalFaults statuteIndex instr_583 = [] := by decide +kernel
theorem instr_583_defrefs : defRefFaults instr_583 = [] := by decide +kernel

-- ORD-XX-1965: Pakistan Arms Ordinance, 1965
def instr_584_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "def:ammunition", "def:arms", "def:cannon", "def:Government", "def:flick-knife", "def:licence", "def:military stores", "def:rules"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_584_defs : List String :=
  ["ammunition", "arms", "cannon", "Government", "flick-knife", "licence", "military stores", "rules"]
def instr_584_internalRefs : List (String × String × Nat) :=
  [("body:11", "4", 3), ("body:11", "11", 10), ("body:13", "4", 3), ("body:13", "5", 4), ("body:13", "8", 7), ("body:13", "11", 10), ("body:13", "4", 3), ("body:13", "4", 3), ("body:13", "5", 4), ("body:13", "8", 7), ("body:13", "9", 8), ("body:13", "10", 9), ("body:13", "11", 10), ("body:13", "11", 10), ("body:13", "11B", 11), ("body:14", "4", 3), ("body:14", "5", 4), ("body:14", "9", 8), ("body:14", "21", 21), ("body:14", "21", 21), ("body:15", "14", 14), ("body:16", "4", 3), ("body:18", "23", 23), ("body:19", "26", 26)]
def instr_584_externalRefs : List (String × String × Nat) :=
  [("body:11", "Pakistan Arms (Amendment) Act, 2021", 962), ("body:14", "ACT-V-1898", 109), ("body:14", "Pakistan Arms (Amendment) Ordinance, 1976", 962), ("body:24", "ACT-V-1898", 109), ("body:29", "ACT-XI-1878", 38)]
def instr_584_defRefs : List (String × String × Nat) :=
  []
def instr_584 : Instr :=
  { code := "ORD-XX-1965",
    title := "Pakistan Arms Ordinance, 1965",
    year := 1965,
    sections := instr_584_sections,
    defs := instr_584_defs,
    internalRefs := instr_584_internalRefs,
    externalRefs := instr_584_externalRefs,
    defRefs := instr_584_defRefs }
theorem instr_584_internal : internalFaults instr_584 = [] := by decide +kernel
theorem instr_584_omitted : omittedRefFaults instr_584 = [] := by decide +kernel
theorem instr_584_external : externalFaults statuteIndex instr_584 = [("body:11", "Pakistan Arms (Amendment) Act, 2021"), ("body:14", "Pakistan Arms (Amendment) Ordinance, 1976")] := by decide +kernel
theorem instr_584_defrefs : defRefFaults instr_584 = [] := by decide +kernel

end PkLaw.Gen
