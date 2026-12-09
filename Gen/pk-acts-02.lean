-- shard-weight: 84044 heavy=false
-- Generated shard pk-acts-02 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VI-1886, ORD-XV-2001, ORD-CXXI-2002, ACT-III-1992, ACT-VIII-1873, ACT-XXIV-2024, ACT-VI-1923, ORD-IV-1948, ACT-II-1924, ACT-XVI-1966, ACT-XI-1963, ACT-XXVII-1975, ORD-XXIII-1960, ORD-VI-1963, ACT-XVI-2015, ACT-IV-2012, ACT-XXVI-1925, ACT-III-1865, ACT-XXI-1850, ACT-I-1871, ACT-XIX-1997, ORD-XXXIV-1979, ACT-I-1944, ORD-VII-1970, ACT-XXIV-1974, ORD-XXII-1981, ACT-LXXXII-1975, ACT-XIV-1920, ACT-VI-1890, ACT-XXXI-1953, ORD-X-1961, ACT-XLI-1973, ORD-LIV-2000, ACT-LV-1975, ACT-XIX-1929, ACT-II-1933, ACT-V-2021, ACT-XV-1872, ACT-XXIII-1899, ORD-LXXIII-1979, ACT-XI-1972, ORD-XXXII-1960, ACT-XXXI-1952, ORD-XXVII-1965, ORD-II-2001, ACT-LXXI-1973, ACT-XXI-1965, ORD-L-1959, ACT-II-1912, ORD-XXXIX-1960, ACT-X-1944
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

-- ACT-VI-1886: Births, Deaths and Marriages Registration Act, 1886
def instr_58_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:sign", "def:prescribed", "def:Registrar of Births and Deaths"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] }]
def instr_58_defs : List String :=
  ["sign", "prescribed", "Registrar of Births and Deaths"]
def instr_58_internalRefs : List (String × String × Nat) :=
  [("body:26", "19", 18), ("body:32", "11", 10), ("body:33", "32", 28), ("body:34", "32", 28), ("body:35A", "33", 29), ("body:35A", "32", 28)]
def instr_58_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XV-1872", 94), ("body:6", "Parsi Marriage and Divorce Act, 1865", 962), ("body:7", "ACT-XV-1872", 94), ("body:7", "Parsi Marriage and Divorce Act, 1865", 962), ("body:11", "Indian Succession Act, 1865", 962), ("body:14", "ACT-XLV-1860", 652), ("body:28", "Repealing Act, 1938", 962), ("body:32", "ACT-XV-1872", 94), ("body:32", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_58_defRefs : List (String × String × Nat) :=
  []
def instr_58 : Instr :=
  { code := "ACT-VI-1886",
    title := "Births, Deaths and Marriages Registration Act, 1886",
    year := 1886,
    sections := instr_58_sections,
    defs := instr_58_defs,
    internalRefs := instr_58_internalRefs,
    externalRefs := instr_58_externalRefs,
    defRefs := instr_58_defRefs }
theorem instr_58_internal : internalFaults instr_58 = [] := by decide +kernel
theorem instr_58_omitted : omittedRefFaults instr_58 = [] := by decide +kernel
theorem instr_58_external : externalFaults statuteIndex instr_58 = [("body:6", "Parsi Marriage and Divorce Act, 1865"), ("body:7", "Parsi Marriage and Divorce Act, 1865"), ("body:11", "Indian Succession Act, 1865"), ("body:28", "Repealing Act, 1938"), ("body:32", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_58_defrefs : defRefFaults instr_58 = [] := by decide +kernel

-- ORD-XV-2001: Board of Investment Ordinance, 2001
def instr_59_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:BOI", "def:Chairman", "def:CCOI", "def:Investment Policy", "def:member", "def:National Industrial Zone", "def:President", "def:Provincial Investment Committee", "def:regulations", "def:rules", "def:Secretary", "def:Vice-President"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10C", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)"] },
   { ctx := "body", label := "10D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10F", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10G", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10H", omitted := false, subs := [] },
   { ctx := "body", label := "10I", omitted := false, subs := [] },
   { ctx := "body", label := "10J", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_59_defs : List String :=
  ["BOI", "Chairman", "CCOI", "Investment Policy", "member", "National Industrial Zone", "President", "Provincial Investment Committee", "regulations", "rules", "Secretary", "Vice-President"]
def instr_59_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "16", 27), ("body:10C", "10B", 12), ("body:21", "23", 34)]
def instr_59_externalRefs : List (String × String × Nat) :=
  [("body:10H", "Board of Investment (Amendment) Act, 2023", 962), ("body:18", "ACT-XLV-1860", 652)]
def instr_59_defRefs : List (String × String × Nat) :=
  []
def instr_59 : Instr :=
  { code := "ORD-XV-2001",
    title := "Board of Investment Ordinance, 2001",
    year := 2001,
    sections := instr_59_sections,
    defs := instr_59_defs,
    internalRefs := instr_59_internalRefs,
    externalRefs := instr_59_externalRefs,
    defRefs := instr_59_defRefs }
theorem instr_59_internal : internalFaults instr_59 = [] := by decide +kernel
theorem instr_59_omitted : omittedRefFaults instr_59 = [] := by decide +kernel
theorem instr_59_external : externalFaults statuteIndex instr_59 = [("body:10H", "Board of Investment (Amendment) Act, 2023")] := by decide +kernel
theorem instr_59_defrefs : defRefFaults instr_59 = [] := by decide +kernel

-- ORD-CXXI-2002: Boilers and Pressure Vessels Ordinance, 2002
def instr_60_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "def:accident", "def:Ad hoc Technical Committee", "def:Board", "def:boiler", "def:Chief Inspector and Deputy Chief Inspector", "def:department", "def:design specification", "def:economizer", "def:Inspector", "def:Inspection Authority", "def:manufacturer", "def:owner", "def:prescribed", "def:pressure vessel", "def:Registration Certificate"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_60_defs : List String :=
  ["accident", "Ad hoc Technical Committee", "Board", "boiler", "Chief Inspector and Deputy Chief Inspector", "department", "design specification", "economizer", "Inspector", "Inspection Authority", "manufacturer", "owner", "prescribed", "pressure vessel", "Registration Certificate"]
def instr_60_internalRefs : List (String × String × Nat) :=
  [("body:2", "26", 25), ("body:2", "25", 24), ("body:2", "7", 6), ("body:9", "8", 7), ("body:9", "8", 7), ("body:9", "8", 7), ("body:10", "8", 7), ("body:13", "7", 6), ("body:13", "8", 7), ("body:13", "10", 9), ("body:18", "17", 16), ("body:19", "9", 8), ("body:19", "14", 13), ("body:19", "14", 13), ("body:21", "6", 5), ("body:21", "7", 6), ("body:21", "12", 11), ("body:21", "16", 15), ("body:31", "29", 28), ("body:31", "30", 29), ("body:32", "29", 28), ("body:32", "30", 29)]
def instr_60_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XLV-1860", 652), ("body:24", "ACT-V-1898", 109), ("body:38", "Boilers Act, 1923", 962), ("body:38", "Boilers Act, 1923", 962), ("body:38", "Boilers Act, 1923", 962)]
def instr_60_defRefs : List (String × String × Nat) :=
  []
def instr_60 : Instr :=
  { code := "ORD-CXXI-2002",
    title := "Boilers and Pressure Vessels Ordinance, 2002",
    year := 2002,
    sections := instr_60_sections,
    defs := instr_60_defs,
    internalRefs := instr_60_internalRefs,
    externalRefs := instr_60_externalRefs,
    defRefs := instr_60_defRefs }
theorem instr_60_internal : internalFaults instr_60 = [] := by decide +kernel
theorem instr_60_omitted : omittedRefFaults instr_60 = [] := by decide +kernel
theorem instr_60_external : externalFaults statuteIndex instr_60 = [("body:38", "Boilers Act, 1923"), ("body:38", "Boilers Act, 1923"), ("body:38", "Boilers Act, 1923")] := by decide +kernel
theorem instr_60_defrefs : defRefFaults instr_60 = [] := by decide +kernel

-- ACT-III-1992: Bonded Labour System (Abolition) Act, 1992
def instr_61_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(f)", "cl:(g)", "cl:(h)", "def:bonded debt", "def:bonded labour", "def:bonded labourer", "def:bonded labour system", "def:family", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_61_defs : List String :=
  ["bonded debt", "bonded labour", "bonded labourer", "bonded labour system", "family", "prescribed"]
def instr_61_internalRefs : List (String × String × Nat) :=
  [("body:10", "9", 8), ("body:10", "9", 8)]
def instr_61_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 652)]
def instr_61_defRefs : List (String × String × Nat) :=
  []
def instr_61 : Instr :=
  { code := "ACT-III-1992",
    title := "Bonded Labour System (Abolition) Act, 1992",
    year := 1992,
    sections := instr_61_sections,
    defs := instr_61_defs,
    internalRefs := instr_61_internalRefs,
    externalRefs := instr_61_externalRefs,
    defRefs := instr_61_defRefs }
theorem instr_61_internal : internalFaults instr_61 = [] := by decide +kernel
theorem instr_61_omitted : omittedRefFaults instr_61 = [] := by decide +kernel
theorem instr_61_external : externalFaults statuteIndex instr_61 = [] := by decide +kernel
theorem instr_61_defrefs : defRefFaults instr_61 = [] := by decide +kernel

-- ACT-VIII-1873: Canal and Drainage Act,1873
def instr_62_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "def:Canal", "def:water-course", "def:drainage-work", "def:vessel", "def:Commissioner", "def:Collector", "def:Canal-officer", "def:Superintending Canal-officer", "def:Divisional Canal-officer", "def:Sub-Divisional Canal-officer", "def:district"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "ss:(1)", "ss:(2)", "ss:(3)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)"] },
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
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["def:labourer"] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_62_defs : List String :=
  ["Canal", "water-course", "drainage-work", "vessel", "Commissioner", "Collector", "Canal-officer", "Superintending Canal-officer", "Divisional Canal-officer", "Sub-Divisional Canal-officer", "district", "labourer"]
def instr_62_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:7", "8", 7), ("body:11", "8", 7), ("body:22", "28", 27), ("body:23", "28", 27), ("body:24", "22", 21), ("body:24", "23", 22), ("body:26", "21", 20), ("body:26", "22", 21), ("body:27", "28", 27), ("body:29", "22", 21), ("body:35", "33", 32), ("body:35", "34", 33), ("body:35", "33", 32), ("body:35", "34", 33), ("body:35", "75", 74), ("body:46", "45", 44), ("body:48", "45", 44), ("body:48", "46", 45), ("body:48", "47", 46), ("body:48", "45", 44), ("body:48", "46", 45), ("body:48", "47", 46), ("body:53", "51", 50), ("body:53", "52", 51), ("body:55", "3", 2), ("body:58", "14", 13), ("body:60", "45", 44), ("body:60", "46", 45), ("body:60", "47", 46), ("body:61", "55", 54), ("body:61", "57", 56), ("body:61", "10", 9)]
def instr_62_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-IX-1908", 431), ("body:8", "ACT-IX-1908", 431), ("body:10", "ACT-I-1894", 409), ("body:15", "ACT-I-1894", 409), ("body:28", "ACT-I-1894", 409), ("body:32", "Indian Limitation Act, 1877", 962), ("body:50", "ACT-V-1898", 109), ("body:69", "ACT-V-1908", 108)]
def instr_62_defRefs : List (String × String × Nat) :=
  [("body:74", "Canal", 0)]
def instr_62 : Instr :=
  { code := "ACT-VIII-1873",
    title := "Canal and Drainage Act,1873",
    year := 1873,
    sections := instr_62_sections,
    defs := instr_62_defs,
    internalRefs := instr_62_internalRefs,
    externalRefs := instr_62_externalRefs,
    defRefs := instr_62_defRefs }
theorem instr_62_internal : internalFaults instr_62 = [] := by decide +kernel
theorem instr_62_omitted : omittedRefFaults instr_62 = [] := by decide +kernel
theorem instr_62_external : externalFaults statuteIndex instr_62 = [("body:32", "Indian Limitation Act, 1877")] := by decide +kernel
theorem instr_62_defrefs : defRefFaults instr_62 = [] := by decide +kernel

-- ACT-XXIV-2024: Cannabis Control and Regulatory Authority Act, 2024
def instr_63_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "def:Authority", "def:cannabis", "def:cannabis plant", "def:cannabis resin", "def:cultivation", "def:derivative", "def:Director General", "def:Division concerned", "def:DRAP", "def:Force", "def:hemp", "def:licence", "def:licensee", "def:manufacture", "def:Member", "def:policy", "def:PCSIR", "def:prescribed", "def:production", "def:regulated activity", "def:Regulation", "def:THC content"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] }]
def instr_63_defs : List String :=
  ["Authority", "cannabis", "cannabis plant", "cannabis resin", "cultivation", "derivative", "Director General", "Division concerned", "DRAP", "Force", "hemp", "licence", "licensee", "manufacture", "Member", "policy", "PCSIR", "prescribed", "production", "regulated activity", "Regulation", "THC content"]
def instr_63_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_63_externalRefs : List (String × String × Nat) :=
  [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:2", "Anti-Narcotics Force Act, 1997", 962), ("body:2", "ACT-XXX-1973", 602), ("body:2", "ACT-XXXI-1976", 191), ("body:2", "Anti-Narcotics Force Act, 1997", 962), ("body:2", "ACT-XXV-1997", 124), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:8", "ACT-XLV-1860", 652), ("body:8", "ACT-LXXI-1973", 102), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "ACT-V-2019-2", 743), ("body:19", "ACT-V-2019-2", 743), ("body:20", "ACT-XIX-2017", 113), ("body:21", "ACT-XXXI-1976", 191), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:25", "ACT-XXV-1997", 124), ("body:30", "ACT-XXV-1997", 124), ("body:30", "Anti- Narcotics Act, 1997", 962), ("body:30", "ACT-XXV-1997", 124), ("body:34", "Anti-Narcotics Act, 1997", 962), ("body:34", "ACT-XXV-1997", 124)]
def instr_63_defRefs : List (String × String × Nat) :=
  []
def instr_63 : Instr :=
  { code := "ACT-XXIV-2024",
    title := "Cannabis Control and Regulatory Authority Act, 2024",
    year := 2024,
    sections := instr_63_sections,
    defs := instr_63_defs,
    internalRefs := instr_63_internalRefs,
    externalRefs := instr_63_externalRefs,
    defRefs := instr_63_defRefs }
theorem instr_63_internal : internalFaults instr_63 = [] := by decide +kernel
theorem instr_63_omitted : omittedRefFaults instr_63 = [] := by decide +kernel
theorem instr_63_external : externalFaults statuteIndex instr_63 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:2", "Anti-Narcotics Force Act, 1997"), ("body:2", "Anti-Narcotics Force Act, 1997"), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:30", "Anti- Narcotics Act, 1997"), ("body:34", "Anti-Narcotics Act, 1997")] := by decide +kernel
theorem instr_63_defrefs : defRefFaults instr_63 = [] := by decide +kernel

-- ACT-VI-1923: Cantonments (House-Accommodation) Act, 1923
def instr_64_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "def:Brigade area", "def:Cantonment Board", "def:Command", "def:District", "def:house", "def:military officer", "def:owner"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := true, subs := [] }]
def instr_64_defs : List String :=
  ["Brigade area", "Cantonment Board", "Command", "District", "house", "military officer", "owner"]
def instr_64_internalRefs : List (String × String × Nat) :=
  [("body:1", "3", 2), ("body:1", "3", 2), ("body:5", "3", 2), ("body:6", "5", 4), ("body:10", "7", 6), ("body:10", "9", 8), ("body:11", "7", 6), ("body:11", "7", 6), ("body:11", "7", 6), ("body:12", "7", 6), ("body:14", "7", 6), ("body:14", "7", 6), ("body:15", "7", 6), ("body:15", "30", 22), ("body:15", "32", 24), ("body:16", "7", 6), ("body:16", "30", 22), ("body:16", "32", 24), ("body:17", "16", 15), ("body:18", "3", 2), ("body:30", "7", 6), ("body:31", "30", 22), ("body:31", "30", 22), ("body:33", "30", 22), ("body:36", "35", 28), ("body:36", "35", 28), ("body:36", "35", 28), ("body:36", "35", 28)]
def instr_64_externalRefs : List (String × String × Nat) :=
  [("body:1", "Cantonments (House- Accommodation) Act, 1902", 962), ("body:2", "ACT-II-1924", 65), ("body:7", "ACT-IV-1882", 875), ("body:9", "Act or the Cantonments (House-Accommodation) Act, 1902", 962), ("body:10", "Act or the Cantonments (House-Accommodation) Act 1902", 962), ("body:20", "ACT-V-1908", 108), ("body:29", "ACT-V-1908", 108), ("body:34", "Cantonment Act, 1924", 962), ("body:34A", "ACT-IX-1908", 431), ("body:36", "ACT-XLV-1860", 652), ("body:37", "ACT-V-1898", 109), ("body:37", "ACT-V-1898", 109)]
def instr_64_defRefs : List (String × String × Nat) :=
  []
def instr_64 : Instr :=
  { code := "ACT-VI-1923",
    title := "Cantonments (House-Accommodation) Act, 1923",
    year := 1923,
    sections := instr_64_sections,
    defs := instr_64_defs,
    internalRefs := instr_64_internalRefs,
    externalRefs := instr_64_externalRefs,
    defRefs := instr_64_defRefs }
theorem instr_64_internal : internalFaults instr_64 = [] := by decide +kernel
theorem instr_64_omitted : omittedRefFaults instr_64 = [] := by decide +kernel
theorem instr_64_external : externalFaults statuteIndex instr_64 = [("body:1", "Cantonments (House- Accommodation) Act, 1902"), ("body:9", "Act or the Cantonments (House-Accommodation) Act, 1902"), ("body:10", "Act or the Cantonments (House-Accommodation) Act 1902"), ("body:34", "Cantonment Act, 1924")] := by decide +kernel
theorem instr_64_defrefs : defRefFaults instr_64 = [] := by decide +kernel

-- ORD-IV-1948: Cantonments (Requisitioning of Immoveable Property) Ordinance, 1948
def instr_65_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2A", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_65_defs : List String :=
  []
def instr_65_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_65_externalRefs : List (String × String × Nat) :=
  []
def instr_65_defRefs : List (String × String × Nat) :=
  []
def instr_65 : Instr :=
  { code := "ORD-IV-1948",
    title := "Cantonments (Requisitioning of Immoveable Property) Ordinance, 1948",
    year := 1948,
    sections := instr_65_sections,
    defs := instr_65_defs,
    internalRefs := instr_65_internalRefs,
    externalRefs := instr_65_externalRefs,
    defRefs := instr_65_defRefs }
theorem instr_65_internal : internalFaults instr_65 = [] := by decide +kernel
theorem instr_65_omitted : omittedRefFaults instr_65 = [] := by decide +kernel
theorem instr_65_external : externalFaults statuteIndex instr_65 = [] := by decide +kernel
theorem instr_65_defrefs : defRefFaults instr_65 = [] := by decide +kernel

-- ACT-II-1924: Cantonments Act, 1924
def instr_66_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "cl:(ia)", "cl:(ib)", "cl:(ic)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(viia)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xia)", "cl:(xib)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xiva)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "cl:(xixa)", "cl:(xixb)", "cl:(xixc)", "cl:(xixd)", "scl:(xx)", "cl:(xxa)", "cl:(xxi)", "cl:(a)", "cl:(b)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "prov", "cl:(xxxv)", "cl:(xl)", "def:administrative division", "def:advertisement", "def:armed forces", "def:Assistant Health Officer", "def:Board", "def:brigade area", "def:building", "def:casual vacancy", "def:sub-classification", "def:Competent Authority", "def:dairy", "def:dairyman", "def:elected member", "def:entitled consumer", "def:deputy executive officer", "def:fee", "def:Health Officer", "def:garrison area", "def:hut", "def:infectious or contagious disease", "def:intoxicating drug", "def:land use", "def:land use plan", "def:lay out plan", "def:Maintenance Engineer", "def:market", "def:Military Estates Officer", "def:military lands", "def:Military officer", "def:nuisance", "def:occupier", "def:Officer Commanding the District", "def:Officer Commanding the station", "def:owner", "def:party wall", "def:peasant", "def:prescribed", "def:private market", "def:private slaughter-house", "def:public market", "def:public place", "def:public slaughter-house", "def:regulations", "def:right of way", "def:rules", "def:scheme", "def:shed", "def:slaughter-house", "def:soldier", "def:spirituous liquor", "def:street", "def:vehicle", "def:water-works", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "19B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "19C", omitted := false, subs := [] },
   { ctx := "body", label := "19D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19F", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)"] },
   { ctx := "body", label := "19G", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19H", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19I", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19J", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19K", omitted := false, subs := [] },
   { ctx := "body", label := "19L", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "19M", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19N", omitted := false, subs := [] },
   { ctx := "body", label := "19O", omitted := false, subs := [] },
   { ctx := "body", label := "19P", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "expl", "ss:(3)", "ss:(4)", "cl:(c)", "ss:(5)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "19Q", omitted := false, subs := [] },
   { ctx := "body", label := "19R", omitted := false, subs := [] },
   { ctx := "body", label := "19S", omitted := false, subs := [] },
   { ctx := "body", label := "19T", omitted := false, subs := [] },
   { ctx := "body", label := "19U", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := true, subs := [] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := true, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36A", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43B", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "45A", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "def:annual value"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "77A", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "89A", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "92A", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "99A", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "103", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "116A", omitted := false, subs := [] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "117A", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "137", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "167", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "168", omitted := false, subs := [] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "171", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "173", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "176", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "177", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "178A", omitted := false, subs := [] },
   { ctx := "body", label := "178AA", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "179", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "179A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "180", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "181", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "182", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "183A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "184", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "186", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "187", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "188", omitted := false, subs := [] },
   { ctx := "body", label := "189", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "190", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := [] },
   { ctx := "body", label := "192", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "193", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "194", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "body", label := "195", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "196", omitted := false, subs := [] },
   { ctx := "body", label := "197", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "198", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "199", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "200", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "201", omitted := false, subs := [] },
   { ctx := "body", label := "202", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "203", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "204", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "207", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "208", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "209", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "210", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "211", omitted := false, subs := [] },
   { ctx := "body", label := "212", omitted := false, subs := [] },
   { ctx := "body", label := "213", omitted := false, subs := [] },
   { ctx := "body", label := "214", omitted := false, subs := [] },
   { ctx := "body", label := "215", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "prov", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "216", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "217", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "218", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "219", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "220", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "221", omitted := false, subs := [] },
   { ctx := "body", label := "222", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "223", omitted := false, subs := [] },
   { ctx := "body", label := "224", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "225", omitted := false, subs := [] },
   { ctx := "body", label := "226", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "227", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "228", omitted := false, subs := [] },
   { ctx := "body", label := "229", omitted := false, subs := [] },
   { ctx := "body", label := "230", omitted := false, subs := [] },
   { ctx := "body", label := "231", omitted := false, subs := [] },
   { ctx := "body", label := "232", omitted := false, subs := [] },
   { ctx := "body", label := "233", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "234", omitted := false, subs := [] },
   { ctx := "body", label := "234A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "234B", omitted := false, subs := [] },
   { ctx := "body", label := "235", omitted := false, subs := [] },
   { ctx := "body", label := "236", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "237", omitted := false, subs := [] },
   { ctx := "body", label := "238", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "239", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "240", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "241", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "242", omitted := false, subs := [] },
   { ctx := "body", label := "243", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "244", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "245", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "246", omitted := false, subs := [] },
   { ctx := "body", label := "247", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "248", omitted := false, subs := [] },
   { ctx := "body", label := "249", omitted := false, subs := [] },
   { ctx := "body", label := "250", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "251", omitted := false, subs := [] },
   { ctx := "body", label := "252", omitted := false, subs := [] },
   { ctx := "body", label := "253", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "254", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "255", omitted := false, subs := [] },
   { ctx := "body", label := "256", omitted := false, subs := [] },
   { ctx := "body", label := "257", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "258", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "259", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "260", omitted := false, subs := [] },
   { ctx := "body", label := "261", omitted := false, subs := [] },
   { ctx := "body", label := "262", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "263", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "264", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "265", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "266", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "267", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "268", omitted := false, subs := [] },
   { ctx := "body", label := "268A", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "269", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "270", omitted := false, subs := [] },
   { ctx := "body", label := "271", omitted := false, subs := [] },
   { ctx := "body", label := "272", omitted := false, subs := [] },
   { ctx := "body", label := "273", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "274", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "275", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "276", omitted := false, subs := [] },
   { ctx := "body", label := "277", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "278", omitted := false, subs := [] },
   { ctx := "body", label := "279", omitted := false, subs := [] },
   { ctx := "body", label := "280", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(ba)", "cl:(bb)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(hh)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "281", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "281A", omitted := false, subs := [] },
   { ctx := "body", label := "282", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "ss:(33)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)"] },
   { ctx := "body", label := "283", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "284", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "285", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "286", omitted := false, subs := [] },
   { ctx := "body", label := "286A", omitted := false, subs := [] },
   { ctx := "body", label := "286B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "287", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "288", omitted := false, subs := [] },
   { ctx := "body", label := "289", omitted := false, subs := [] },
   { ctx := "body", label := "290", omitted := false, subs := [] },
   { ctx := "body", label := "291", omitted := false, subs := [] },
   { ctx := "body", label := "292", omitted := true, subs := [] },
   { ctx := "body", label := "292A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "sch4", label := "sectionSUBJECT", omitted := false, subs := [] },
   { ctx := "sch4", label := "partA", omitted := false, subs := [] },
   { ctx := "sch4", label := "partB", omitted := false, subs := [] }]
def instr_66_defs : List String :=
  ["administrative division", "advertisement", "armed forces", "Assistant Health Officer", "Board", "brigade area", "building", "casual vacancy", "sub-classification", "Competent Authority", "dairy", "dairyman", "elected member", "entitled consumer", "deputy executive officer", "fee", "Health Officer", "garrison area", "hut", "infectious or contagious disease", "intoxicating drug", "land use", "land use plan", "lay out plan", "Maintenance Engineer", "market", "Military Estates Officer", "military lands", "Military officer", "nuisance", "occupier", "Officer Commanding the District", "Officer Commanding the station", "owner", "party wall", "peasant", "prescribed", "private market", "private slaughter-house", "public market", "public place", "public slaughter-house", "regulations", "right of way", "rules", "scheme", "shed", "slaughter-house", "soldier", "spirituous liquor", "street", "vehicle", "water-works", "year", "annual value"]
def instr_66_internalRefs : List (String × String × Nat) :=
  [("body:2", "280", 320), ("body:5", "4", 3), ("body:6", "3", 2), ("body:7", "4", 3), ("body:8", "6", 5), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "7", 6), ("body:9", "54", 80), ("body:14", "13A", 15), ("body:14", "13A", 15), ("body:19E", "19C", 23), ("body:19L", "19F", 26), ("body:19M", "19L", 32), ("body:20", "13A", 15), ("body:23", "22", 44), ("body:23", "22", 44), ("body:39", "13A", 15), ("body:39", "14", 16), ("body:40", "13A", 15), ("body:40", "14", 16), ("body:43A", "13A", 15), ("body:43A", "44", 69), ("body:49", "46", 72), ("body:49", "47", 73), ("body:49", "48", 74), ("body:50", "49", 75), ("body:50", "49", 75), ("body:52", "51", 77), ("body:52", "51", 77), ("body:52", "51", 77), ("body:53", "51", 77), ("body:53", "51", 77), ("body:57", "56", 82), ("body:58", "56", 82), ("body:58", "57", 83), ("body:58", "56", 82), ("body:58", "56", 82), ("body:58", "57", 83), ("body:61", "60", 86), ("body:61", "255", 294), ("body:62", "61", 87), ("body:62", "61", 87), ("body:62", "61", 87), ("body:63", "62", 88), ("body:69", "68", 94), ("body:70", "69", 95), ("body:72", "66", 92), ("body:72", "71", 97), ("body:74", "179", 213), ("body:77A", "76", 102), ("body:77A", "77", 103), ("body:78", "76", 102), ("body:78", "77", 103), ("body:78", "75", 101), ("body:78", "76", 102), ("body:78", "77", 103), ("body:79", "76", 102), ("body:79", "77", 103), ("body:87", "69", 95), ("body:87", "71", 97), ("body:89A", "89", 116), ("body:92A", "91", 119), ("body:92A", "259", 298), ("body:92A", "84", 111), ("body:93", "92", 120), ("body:94", "93", 122), ("body:99", "98", 127), ("body:116A", "280", 320), ("body:117", "116", 146), ("body:148", "145", 177), ("body:148", "147", 179), ("body:148", "145", 177), ("body:148", "146", 178), ("body:148", "147", 179), ("body:155", "154", 186), ("body:156", "152", 184), ("body:156", "153", 185), ("body:159", "157", 189), ("body:159", "158", 190), ("body:163", "161", 193), ("body:163", "162", 194), ("body:172", "171", 203), ("body:173", "171", 203), ("body:174", "173", 205), ("body:175", "171", 203), ("body:176", "171", 203), ("body:176", "175", 207), ("body:176", "175", 207), ("body:179A", "183", 218), ("body:179A", "183A", 219), ("body:179A", "184", 220), ("body:179A", "185", 221), ("body:180", "179", 213), ("body:182", "181", 216), ("body:184", "179", 213), ("body:184", "180", 215), ("body:184", "181", 216), ("body:184", "52", 78), ("body:185", "184", 220), ("body:185", "184", 220), ("body:185", "181", 216), ("body:185", "52", 78), ("body:211", "210", 246), ("body:213", "212", 248), ("body:213", "212", 248), ("body:223", "222", 259), ("body:224", "222", 259), ("body:233", "219", 256), ("body:233", "220", 257), ("body:233", "222", 259), ("body:233", "223", 260), ("body:233", "224", 261), ("body:233", "226", 263), ("body:233", "227", 264), ("body:233", "228", 265), ("body:233", "229", 266), ("body:233", "230", 267), ("body:233", "231", 268), ("body:233", "232", 269), ("body:233", "222", 259), ("body:234", "233", 270), ("body:234", "234A", 272), ("body:234", "233", 270), ("body:234A", "233", 270), ("body:234B", "234A", 272), ("body:241", "207", 243), ("body:241", "215", 251), ("body:250", "236", 275), ("body:257", "256", 295), ("body:257", "256", 295), ("body:257", "256", 295), ("body:261", "262", 301), ("body:262", "261", 300), ("body:263", "262", 301), ("body:275", "274", 314), ("body:276", "137", 169), ("body:276", "140", 172), ("body:276", "176", 208), ("body:276", "238", 277), ("body:278", "277", 317), ("body:280", "116A", 147), ("body:281", "280", 320), ("body:282", "210", 246), ("body:290", "289", 332)]
def instr_66_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ORD-XXXV-1961", 646), ("body:2", "ACT-VI-1953", 578), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ORD-XXXV-1961", 646), ("body:2", "ACT-VI-1953", 578), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:9A", "ACT-LXXI-1973", 102), ("body:9A", "ACT-LXXI-1973", 102), ("body:9A", "ORD-XLV-1977", 257), ("body:19B", "ACT-XXXIII-2017", 197), ("body:19G", "ACT-XXXIII-2017", 197), ("body:19Q", "ACT-V-1898", 109), ("body:36", "ACT-XLV-1860", 652), ("body:36A", "ACT-XLV-1860", 652), ("body:58", "ACT-V-1898", 109), ("body:84", "ACT-V-1908", 108), ("body:97", "ACT-XI-1881", 478), ("body:106", "Cantonments Act, 1910", 962), ("body:109", "ACT-IX-1914", 436), ("body:110", "ACT-I-1894", 409), ("body:124", "ORD-XLIII-1979", 474), ("body:136", "ACT-XXV-1934", 240), ("body:151", "ACT-XLV-1860", 652), ("body:173", "ACT-V-1908", 108), ("body:210", "ACT-XXX-1934", 682), ("body:210", "ACT-XII-1919", 687), ("body:238", "ACT-XLV-1860", 652), ("body:238", "ACT-V-1898", 109), ("body:249", "ACT-XLV-1860", 652), ("body:274", "ACT-IX-1908", 431), ("body:287", "ACT-IV-1882", 875), ("body:287", "ACT-XVI-1908", 770), ("body:291", "ACT-IV-1899", 294), ("body:292A", "Cantonments Ordinance, 2002", 962), ("body:292A", "Cantonments Local Government (Elections) Ordinance, 2002", 962), ("body:292A", "Cantonments (Amendment) Act, 2023", 962)]
def instr_66_defRefs : List (String × String × Nat) :=
  [("body:14", "Military officer", 28)]
def instr_66 : Instr :=
  { code := "ACT-II-1924",
    title := "Cantonments Act, 1924",
    year := 1924,
    sections := instr_66_sections,
    defs := instr_66_defs,
    internalRefs := instr_66_internalRefs,
    externalRefs := instr_66_externalRefs,
    defRefs := instr_66_defRefs }
theorem instr_66_internal : internalFaults instr_66 = [] := by decide +kernel
theorem instr_66_omitted : omittedRefFaults instr_66 = [] := by decide +kernel
theorem instr_66_external : externalFaults statuteIndex instr_66 = [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:2", "Industrial Relations Ordinance, 1969"), ("body:106", "Cantonments Act, 1910"), ("body:292A", "Cantonments Ordinance, 2002"), ("body:292A", "Cantonments Local Government (Elections) Ordinance, 2002"), ("body:292A", "Cantonments (Amendment) Act, 2023")] := by decide +kernel
theorem instr_66_defrefs : defRefFaults instr_66 = [] := by decide +kernel

-- ACT-XVI-1966: Cantonments Pure Food Act, 1966
def instr_67_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "def:adulterated food", "def:banaspati", "def:butter", "def:charbi", "def:Chemical Examiner", "def:cream", "def:dahi", "def:Director", "def:food", "def:ghee", "def:godown", "def:Health Officer", "def:Inspector", "def:local authority", "def:margarine", "def:milk", "def:misbranded food", "def:occupier", "def:package", "def:prepacked", "def:prescribed", "def:Public Analyst", "def:retail sale", "def:rules", "def:standardized milk", "def:toned milk", "def:transit", "def:wholesale"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] }]
def instr_67_defs : List String :=
  ["adulterated food", "banaspati", "butter", "charbi", "Chemical Examiner", "cream", "dahi", "Director", "food", "ghee", "godown", "Health Officer", "Inspector", "local authority", "margarine", "milk", "misbranded food", "occupier", "package", "prepacked", "prescribed", "Public Analyst", "retail sale", "rules", "standardized milk", "toned milk", "transit", "wholesale"]
def instr_67_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "17", 16), ("body:11", "12", 11), ("body:16", "18", 17), ("body:23", "3", 2), ("body:23", "4", 3), ("body:23", "5", 4), ("body:23", "6", 5), ("body:23", "7", 6), ("body:23", "8", 7), ("body:23", "9", 8), ("body:23", "10", 9), ("body:23", "11", 10), ("body:23", "13", 12), ("body:23", "12", 11), ("body:23", "18", 17), ("body:23", "21", 20), ("body:23", "28", 27), ("body:24", "23", 22), ("body:26", "18", 17), ("body:26", "18", 17), ("body:35", "11", 10), ("body:35", "12", 11), ("body:35", "11", 10), ("body:35", "13", 12)]
def instr_67_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1924", 65), ("body:24", "ACT-V-1898", 109), ("body:34", "ACT-XLV-1860", 652)]
def instr_67_defRefs : List (String × String × Nat) :=
  []
def instr_67 : Instr :=
  { code := "ACT-XVI-1966",
    title := "Cantonments Pure Food Act, 1966",
    year := 1966,
    sections := instr_67_sections,
    defs := instr_67_defs,
    internalRefs := instr_67_internalRefs,
    externalRefs := instr_67_externalRefs,
    defRefs := instr_67_defRefs }
theorem instr_67_internal : internalFaults instr_67 = [] := by decide +kernel
theorem instr_67_omitted : omittedRefFaults instr_67 = [] := by decide +kernel
theorem instr_67_external : externalFaults statuteIndex instr_67 = [] := by decide +kernel
theorem instr_67_defrefs : defRefFaults instr_67 = [] := by decide +kernel

-- ACT-XI-1963: Cantonments Rent Restriction Act, 1963
def instr_68_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(g)", "cl:(h)", "cl:(j)", "def:Additional Controller", "def:Cantonment Board", "def:commercial building", "def:Controller", "def:Landlord", "def:prescribed", "def:residential building", "def:tenant"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "6B", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(l)", "ss:(2)", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "17A", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(l)", "ss:(2)", "expl", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] }]
def instr_68_defs : List String :=
  ["Additional Controller", "Cantonment Board", "commercial building", "Controller", "Landlord", "prescribed", "residential building", "tenant"]
def instr_68_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "6", 5), ("body:8", "7", 8), ("body:9", "8", 9), ("body:9", "7", 8), ("body:22", "17", 18), ("body:22", "17A", 19), ("body:22", "21", 23), ("body:23", "17", 18), ("body:23", "17A", 19), ("body:24", "17A", 19), ("body:25", "13", 14), ("body:25", "17", 18), ("body:25", "17A", 19), ("body:25", "24", 26), ("body:27", "7", 8), ("body:27", "8", 9), ("body:27", "13", 14), ("body:27", "15", 16), ("body:27", "17", 18), ("body:27", "19", 21)]
def instr_68_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1924", 65), ("body:3", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:7", "ACT-II-1924", 65), ("body:12", "ACT-II-1924", 65), ("body:25", "ACT-V-1908", 108), ("body:27", "ACT-V-1908", 108), ("body:27", "ACT-XLV-1860", 652), ("body:27", "ACT-V-1898", 109), ("body:30", "ACT-XLV-1860", 652)]
def instr_68_defRefs : List (String × String × Nat) :=
  []
def instr_68 : Instr :=
  { code := "ACT-XI-1963",
    title := "Cantonments Rent Restriction Act, 1963",
    year := 1963,
    sections := instr_68_sections,
    defs := instr_68_defs,
    internalRefs := instr_68_internalRefs,
    externalRefs := instr_68_externalRefs,
    defRefs := instr_68_defRefs }
theorem instr_68_internal : internalFaults instr_68 = [] := by decide +kernel
theorem instr_68_omitted : omittedRefFaults instr_68 = [] := by decide +kernel
theorem instr_68_external : externalFaults statuteIndex instr_68 = [("body:3", "Pakistan (Administration of Evacuee Property) Act, 1957")] := by decide +kernel
theorem instr_68_defrefs : defRefFaults instr_68 = [] := by decide +kernel

-- ACT-XXVII-1975: Capital Development Authority (Abatement of Arbitration Proceedings) Act, 1975
def instr_69_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "def:Authority", "def:contractor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] }]
def instr_69_defs : List String :=
  ["Authority", "contractor"]
def instr_69_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_69_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 69), ("body:2", "ACT-X-1940", 33)]
def instr_69_defRefs : List (String × String × Nat) :=
  []
def instr_69 : Instr :=
  { code := "ACT-XXVII-1975",
    title := "Capital Development Authority (Abatement of Arbitration Proceedings) Act, 1975",
    year := 1975,
    sections := instr_69_sections,
    defs := instr_69_defs,
    internalRefs := instr_69_internalRefs,
    externalRefs := instr_69_externalRefs,
    defRefs := instr_69_defRefs }
theorem instr_69_internal : internalFaults instr_69 = [] := by decide +kernel
theorem instr_69_omitted : omittedRefFaults instr_69 = [] := by decide +kernel
theorem instr_69_external : externalFaults statuteIndex instr_69 = [] := by decide +kernel
theorem instr_69_defrefs : defRefFaults instr_69 = [] := by decide +kernel

-- ORD-XXIII-1960: Capital Development Authority Ordinance (CDA), 1960
def instr_70_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:agency", "def:Authority", "def:Board", "def:building", "def:Capital Site", "def:Chairman", "def:Commissioner", "def:Deputy Commissioner", "def:land", "def:local body", "def:market value", "def:Member", "def:regulations", "def:rules", "def:scheme", "def:Specified Areas", "def:Vice-Chairman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32A", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "36B", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "46A", omitted := false, subs := [] },
   { ctx := "body", label := "46B", omitted := false, subs := [] },
   { ctx := "body", label := "46C", omitted := false, subs := [] },
   { ctx := "body", label := "46D", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "49A", omitted := false, subs := [] },
   { ctx := "body", label := "49B", omitted := false, subs := [] },
   { ctx := "body", label := "49C", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "49D", omitted := false, subs := [] },
   { ctx := "body", label := "49E", omitted := false, subs := [] },
   { ctx := "body", label := "49F", omitted := false, subs := [] },
   { ctx := "body", label := "49G", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(2)", "cl:(a)", "scl:(ii)", "scl:(i)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_70_defs : List String :=
  ["agency", "Authority", "Board", "building", "Capital Site", "Chairman", "Commissioner", "Deputy Commissioner", "land", "local body", "market value", "Member", "regulations", "rules", "scheme", "Specified Areas", "Vice-Chairman"]
def instr_70_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "6", 5), ("body:2", "3", 2), ("body:13", "12", 11), ("body:14", "12", 11), ("body:14", "13", 12), ("body:15", "13", 12), ("body:24", "23", 22), ("body:26", "25", 24), ("body:27", "23", 22), ("body:28", "27", 26), ("body:29", "30", 30), ("body:29", "31", 31), ("body:30", "25", 24), ("body:32", "28", 27), ("body:32A", "29", 28), ("body:32A", "30", 30), ("body:33", "27", 26), ("body:36A", "36", 39), ("body:46B", "46", 51), ("body:50", "38", 43)]
def instr_70_externalRefs : List (String × String × Nat) :=
  [("body:2", "Basic Democracies Order, 1959", 962), ("body:2", "ACT-I-1894", 409), ("body:36", "Capital Development Authority (Amendment) Act, 1966", 962), ("body:36A", "ACT-V-1908", 108), ("body:36A", "ACT-V-1898", 109), ("body:36A", "ACT-XLV-1860", 652), ("body:39", "ACT-XLV-1860", 652), ("body:44", "Companies Act, 1913", 962), ("body:46D", "ACT-V-1898", 109)]
def instr_70_defRefs : List (String × String × Nat) :=
  []
def instr_70 : Instr :=
  { code := "ORD-XXIII-1960",
    title := "Capital Development Authority Ordinance (CDA), 1960",
    year := 1960,
    sections := instr_70_sections,
    defs := instr_70_defs,
    internalRefs := instr_70_internalRefs,
    externalRefs := instr_70_externalRefs,
    defRefs := instr_70_defRefs }
theorem instr_70_internal : internalFaults instr_70 = [] := by decide +kernel
theorem instr_70_omitted : omittedRefFaults instr_70 = [] := by decide +kernel
theorem instr_70_external : externalFaults statuteIndex instr_70 = [("body:2", "Basic Democracies Order, 1959"), ("body:36", "Capital Development Authority (Amendment) Act, 1966"), ("body:44", "Companies Act, 1913")] := by decide +kernel
theorem instr_70_defrefs : defRefFaults instr_70 = [] := by decide +kernel

-- ORD-VI-1963: Capital of the Republic (Determination of Area) Ordinance, 1963
def instr_71_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_71_defs : List String :=
  []
def instr_71_internalRefs : List (String × String × Nat) :=
  []
def instr_71_externalRefs : List (String × String × Nat) :=
  []
def instr_71_defRefs : List (String × String × Nat) :=
  []
def instr_71 : Instr :=
  { code := "ORD-VI-1963",
    title := "Capital of the Republic (Determination of Area) Ordinance, 1963",
    year := 1963,
    sections := instr_71_sections,
    defs := instr_71_defs,
    internalRefs := instr_71_internalRefs,
    externalRefs := instr_71_externalRefs,
    defRefs := instr_71_defRefs }
theorem instr_71_internal : internalFaults instr_71 = [] := by decide +kernel
theorem instr_71_omitted : omittedRefFaults instr_71 = [] := by decide +kernel
theorem instr_71_external : externalFaults statuteIndex instr_71 = [] := by decide +kernel
theorem instr_71_defrefs : defRefFaults instr_71 = [] := by decide +kernel

-- ACT-XVI-2015: Capital University of Science and Technology Act, 2015
def instr_72_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(ab)", "cl:(ac)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:College", "def:Commission", "def:Constituent College", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:Prescribed", "def:Professor Emeritus", "def:Principal", "def:Registrar", "def:Review Panel", "def:Representation Committees", "def:Search Committee", "def:Rules", "def:Teacher", "def:Trust", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zd)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "ss:(4)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_72_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Constituent College", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committee", "Rules", "Teacher", "Trust", "University", "University Teacher", "Vice-Chancellor"]
def instr_72_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "10", 9), ("body:2", "25", 23), ("body:2", "13", 12), ("body:10", "19", 18), ("body:19", "25", 23), ("body:20", "27", 26), ("body:20", "28", 27), ("body:21", "25", 23), ("body:24", "19", 18), ("body:24", "22", 21), ("body:24", "24", 24), ("body:28", "6", 5), ("body:41", "19", 18)]
def instr_72_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882), ("body:36", "ACT-XIX-1925", 734)]
def instr_72_defRefs : List (String × String × Nat) :=
  []
def instr_72 : Instr :=
  { code := "ACT-XVI-2015",
    title := "Capital University of Science and Technology Act, 2015",
    year := 2015,
    sections := instr_72_sections,
    defs := instr_72_defs,
    internalRefs := instr_72_internalRefs,
    externalRefs := instr_72_externalRefs,
    defRefs := instr_72_defRefs }
theorem instr_72_internal : internalFaults instr_72 = [] := by decide +kernel
theorem instr_72_omitted : omittedRefFaults instr_72 = [] := by decide +kernel
theorem instr_72_external : externalFaults statuteIndex instr_72 = [] := by decide +kernel
theorem instr_72_defrefs : defRefFaults instr_72 = [] := by decide +kernel

-- ACT-IV-2012: Carriage by Air Act, 2012
def instr_73_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "def:applicable provisions", "def:Carriage by Air Conventions", "def:Court", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5B", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "part1", omitted := false, subs := [] },
   { ctx := "sch1", label := "part1/3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)"] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "partIII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/e", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/f", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/g", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/h", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/i", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/j", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/k", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/l", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/m", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/n", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/o", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/p", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/q", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/q", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "partIII/13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partIII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "sch1", label := "partIII/16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partIII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "partIII/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partIII/31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partIII/32", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/33", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/34", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/35", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/36", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partI", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch2", label := "partII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch2", label := "partIII/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/9", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch2", label := "partIII/13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "partIII/14", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "sch2", label := "partIII/16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/17", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "partIII/19", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/20", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/21", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch2", label := "partIII/23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/25", omitted := false, subs := ["prov"] },
   { ctx := "sch2", label := "partIII/25A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "partIII/26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch2", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/29", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "partIII/31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partIII/32", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/33", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/34", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/35", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/36", omitted := false, subs := [] },
   { ctx := "sch2", label := "partIII/37", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := [] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
   { ctx := "sch3", label := "9", omitted := false, subs := [] },
   { ctx := "sch3", label := "10", omitted := false, subs := [] },
   { ctx := "sch3", label := "11", omitted := false, subs := [] },
   { ctx := "sch3", label := "12", omitted := false, subs := [] },
   { ctx := "sch3", label := "13", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch4", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch4", label := "6", omitted := false, subs := [] },
   { ctx := "sch4", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "9", omitted := false, subs := [] },
   { ctx := "sch4", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch4", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "14", omitted := false, subs := [] },
   { ctx := "sch4", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "sch4", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "19", omitted := false, subs := [] },
   { ctx := "sch4", label := "20", omitted := false, subs := [] },
   { ctx := "sch4", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "sch4", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "24", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch4", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "25", omitted := false, subs := [] },
   { ctx := "sch4", label := "26", omitted := false, subs := [] },
   { ctx := "sch4", label := "27", omitted := false, subs := [] },
   { ctx := "sch4", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "29", omitted := false, subs := [] },
   { ctx := "sch4", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "32", omitted := false, subs := [] },
   { ctx := "sch4", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "35", omitted := false, subs := [] },
   { ctx := "sch4", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "37", omitted := false, subs := [] },
   { ctx := "sch4", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "39", omitted := false, subs := [] },
   { ctx := "sch4", label := "40", omitted := false, subs := [] },
   { ctx := "sch4", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "42", omitted := false, subs := [] },
   { ctx := "sch4", label := "43", omitted := false, subs := [] },
   { ctx := "sch4", label := "44", omitted := false, subs := [] },
   { ctx := "sch4", label := "45", omitted := false, subs := [] },
   { ctx := "sch4", label := "46", omitted := false, subs := [] },
   { ctx := "sch4", label := "47", omitted := false, subs := [] },
   { ctx := "sch4", label := "48", omitted := false, subs := [] },
   { ctx := "sch4", label := "49", omitted := false, subs := [] },
   { ctx := "sch4", label := "50", omitted := false, subs := [] },
   { ctx := "sch4", label := "51", omitted := false, subs := [] },
   { ctx := "sch4", label := "52", omitted := false, subs := [] },
   { ctx := "sch4", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch4", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "sch4", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch5", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "2", omitted := false, subs := [] },
   { ctx := "sch5", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch5", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch5", label := "6", omitted := false, subs := [] },
   { ctx := "sch5", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch5", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch5", label := "9", omitted := false, subs := [] },
   { ctx := "sch5", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch5", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch5", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "14", omitted := false, subs := [] },
   { ctx := "sch5", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "sch5", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch5", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch5", label := "19", omitted := false, subs := [] },
   { ctx := "sch5", label := "20", omitted := false, subs := [] },
   { ctx := "sch5", label := "21", omitted := false, subs := ["ss:(1)", "cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch5", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch5", label := "23", omitted := false, subs := [] },
   { ctx := "sch5", label := "24", omitted := false, subs := [] },
   { ctx := "sch5", label := "25", omitted := false, subs := [] },
   { ctx := "sch5", label := "26", omitted := false, subs := [] },
   { ctx := "sch5", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "28", omitted := false, subs := [] },
   { ctx := "sch5", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch5", label := "31", omitted := false, subs := [] },
   { ctx := "sch5", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "33", omitted := false, subs := [] },
   { ctx := "sch5", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch5", label := "35", omitted := false, subs := [] },
   { ctx := "sch5", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "37", omitted := false, subs := [] },
   { ctx := "sch5", label := "38", omitted := false, subs := [] },
   { ctx := "sch5", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch5", label := "40", omitted := false, subs := [] },
   { ctx := "sch5", label := "41", omitted := false, subs := [] },
   { ctx := "sch5", label := "42", omitted := false, subs := [] },
   { ctx := "sch5", label := "43", omitted := false, subs := [] },
   { ctx := "sch5", label := "44", omitted := false, subs := [] },
   { ctx := "sch5", label := "45", omitted := false, subs := [] },
   { ctx := "sch5", label := "46", omitted := false, subs := [] },
   { ctx := "sch5", label := "47", omitted := false, subs := [] },
   { ctx := "sch5", label := "5", omitted := false, subs := [] },
   { ctx := "sch5", label := "48", omitted := false, subs := [] },
   { ctx := "sch5", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := ["prov"] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch6", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch6", label := "7", omitted := true, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] }]
def instr_73_defs : List String :=
  ["applicable provisions", "Carriage by Air Conventions", "Court", "Schedule"]
def instr_73_internalRefs : List (String × String × Nat) :=
  [("sch5:23", "5", 188)]
def instr_73_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XIII-1855", 241), ("body:4", "ACT-V-1908", 108), ("body:5", "ACT-XIII-1855", 241), ("body:6", "ACT-XXVI-1881", 548), ("body:6", "ORD-LI-2002", 200), ("body:6", "ORD-LI-2002", 200), ("body:6", "ORD-LI-2002", 200), ("body:7", "Carriage by Air Act, 1934", 962), ("body:7", "Carriage by Air (International Convention) Act, 1966", 962), ("body:7", "Carriage by Air (Supplementary Convention) Act, 1968", 962), ("sch1:partIII/15", "ACT-XXVI-1881", 548), ("sch1:partIII/15", "ORD-LI-2002", 200), ("sch1:partIII/15", "ORD-LI-2002", 200), ("sch2:partIII/15", "ACT-XXVI-1881", 548), ("sch2:partIII/15", "ORD-LI-2002", 200), ("sch2:partIII/15", "ORD-LI-2002", 200), ("sch4:15", "ACT-XXVI-1881", 548), ("sch4:15", "ORD-LI-2002", 200), ("sch4:15", "ORD-LI-2002", 200), ("sch5:15", "ACT-XXVI-1881", 548), ("sch5:15", "ORD-LI-2002", 200), ("sch5:15", "ORD-LI-2002", 200), ("sch6:6", "ACT-XXXIX-1925", 838)]
def instr_73_defRefs : List (String × String × Nat) :=
  []
def instr_73 : Instr :=
  { code := "ACT-IV-2012",
    title := "Carriage by Air Act, 2012",
    year := 2012,
    sections := instr_73_sections,
    defs := instr_73_defs,
    internalRefs := instr_73_internalRefs,
    externalRefs := instr_73_externalRefs,
    defRefs := instr_73_defRefs }
theorem instr_73_internal : internalFaults instr_73 = [] := by decide +kernel
theorem instr_73_omitted : omittedRefFaults instr_73 = [] := by decide +kernel
theorem instr_73_external : externalFaults statuteIndex instr_73 = [("body:7", "Carriage by Air Act, 1934"), ("body:7", "Carriage by Air (International Convention) Act, 1966"), ("body:7", "Carriage by Air (Supplementary Convention) Act, 1968")] := by decide +kernel
theorem instr_73_defrefs : defRefFaults instr_73 = [] := by decide +kernel

-- ACT-XXVI-1925: Carriage of Goods by Sea Act, 1925
def instr_74_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["prov"] }]
def instr_74_defs : List String :=
  []
def instr_74_internalRefs : List (String × String × Nat) :=
  []
def instr_74_externalRefs : List (String × String × Nat) :=
  [("body:7", "Merchant Shipping Act, 1894", 962)]
def instr_74_defRefs : List (String × String × Nat) :=
  []
def instr_74 : Instr :=
  { code := "ACT-XXVI-1925",
    title := "Carriage of Goods by Sea Act, 1925",
    year := 1925,
    sections := instr_74_sections,
    defs := instr_74_defs,
    internalRefs := instr_74_internalRefs,
    externalRefs := instr_74_externalRefs,
    defRefs := instr_74_defRefs }
theorem instr_74_internal : internalFaults instr_74 = [] := by decide +kernel
theorem instr_74_omitted : omittedRefFaults instr_74 = [] := by decide +kernel
theorem instr_74_external : externalFaults statuteIndex instr_74 = [("body:7", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_74_defrefs : defRefFaults instr_74 = [] := by decide +kernel

-- ACT-III-1865: Carriers Act, 1865
def instr_75_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:person"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_75_defs : List String :=
  ["person"]
def instr_75_internalRefs : List (String × String × Nat) :=
  [("body:8", "3", 2)]
def instr_75_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-I-1894", 409), ("body:7", "ACT-I-1894", 409)]
def instr_75_defRefs : List (String × String × Nat) :=
  []
def instr_75 : Instr :=
  { code := "ACT-III-1865",
    title := "Carriers Act, 1865",
    year := 1865,
    sections := instr_75_sections,
    defs := instr_75_defs,
    internalRefs := instr_75_internalRefs,
    externalRefs := instr_75_externalRefs,
    defRefs := instr_75_defRefs }
theorem instr_75_internal : internalFaults instr_75 = [] := by decide +kernel
theorem instr_75_omitted : omittedRefFaults instr_75 = [] := by decide +kernel
theorem instr_75_external : externalFaults statuteIndex instr_75 = [] := by decide +kernel
theorem instr_75_defrefs : defRefFaults instr_75 = [] := by decide +kernel

-- ACT-XXI-1850: Caste Disabilities Removal Act, 1850
def instr_76_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] }]
def instr_76_defs : List String :=
  []
def instr_76_internalRefs : List (String × String × Nat) :=
  []
def instr_76_externalRefs : List (String × String × Nat) :=
  []
def instr_76_defRefs : List (String × String × Nat) :=
  []
def instr_76 : Instr :=
  { code := "ACT-XXI-1850",
    title := "Caste Disabilities Removal Act, 1850",
    year := 1850,
    sections := instr_76_sections,
    defs := instr_76_defs,
    internalRefs := instr_76_internalRefs,
    externalRefs := instr_76_externalRefs,
    defRefs := instr_76_defRefs }
theorem instr_76_internal : internalFaults instr_76 = [] := by decide +kernel
theorem instr_76_omitted : omittedRefFaults instr_76 = [] := by decide +kernel
theorem instr_76_external : externalFaults statuteIndex instr_76 = [] := by decide +kernel
theorem instr_76_defrefs : defRefFaults instr_76 = [] := by decide +kernel

-- ACT-I-1871: Cattle-trespass Act, 1871
def instr_77_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:officer of police", "def:local authority", "def:local fund"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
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
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)"] }]
def instr_77_defs : List String :=
  ["officer of police", "local authority", "local fund"]
def instr_77_internalRefs : List (String × String × Nat) :=
  [("body:15", "20", 18), ("body:16", "15", 13), ("body:16", "14", 12), ("body:17", "16", 14), ("body:17", "13", 11), ("body:23", "22", 20), ("body:27", "19", 17), ("body:28", "25", 23), ("body:28", "26", 24), ("body:28", "27", 25), ("body:28", "25", 23), ("body:28", "26", 24), ("body:28", "27", 25)]
def instr_77_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 652)]
def instr_77_defRefs : List (String × String × Nat) :=
  []
def instr_77 : Instr :=
  { code := "ACT-I-1871",
    title := "Cattle-trespass Act, 1871",
    year := 1871,
    sections := instr_77_sections,
    defs := instr_77_defs,
    internalRefs := instr_77_internalRefs,
    externalRefs := instr_77_externalRefs,
    defRefs := instr_77_defRefs }
theorem instr_77_internal : internalFaults instr_77 = [] := by decide +kernel
theorem instr_77_omitted : omittedRefFaults instr_77 = [] := by decide +kernel
theorem instr_77_external : externalFaults statuteIndex instr_77 = [] := by decide +kernel
theorem instr_77_defrefs : defRefFaults instr_77 = [] := by decide +kernel

-- ACT-XIX-1997: Central Depositories Act, 1997
def instr_78_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(18)", "ss:(19)", "cl:(c)", "cl:(d)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "def:account", "def:account-holder", "def:Authority", "def:central depository", "def:central depository register", "def:central depository system", "def:debenture", "def:document evidencing title", "def:eligible pledgee", "def:information", "def:issuer", "def:jumbo certificates", "def:member", "def:participant", "def:prescribed", "def:record", "def:register of members", "def:register of debenture-holders", "def:Registrar", "def:regulations", "def:security", "def:State Bank", "def:stock exchange", "def:sub-account", "def:sub-account holder"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "scl:(ii)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "expl"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "prov", "ss:(4)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_78_defs : List String :=
  ["account", "account-holder", "Authority", "central depository", "central depository register", "central depository system", "debenture", "document evidencing title", "eligible pledgee", "information", "issuer", "jumbo certificates", "member", "participant", "prescribed", "record", "register of members", "register of debenture-holders", "Registrar", "regulations", "security", "State Bank", "stock exchange", "sub-account", "sub-account holder"]
def instr_78_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 13), ("body:2", "12", 11), ("body:4", "12", 11), ("body:7", "6", 5), ("body:9", "5", 4), ("body:21", "20", 19), ("body:28", "24", 23), ("body:32", "31", 30), ("body:32", "31", 30), ("body:35", "9", 8), ("body:35", "9", 8), ("body:35", "9", 8)]
def instr_78_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:9", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:12", "ACT-IX-1872", 122), ("body:12", "ACT-IX-1872", 122), ("body:25", "Companies Ordinance, 1984", 962), ("body:27", "Companies Ordinance, 1984", 962), ("body:27", "Companies Ordinance, 1984", 962), ("body:27", "ACT-V-1908", 108), ("body:27", "ACT-XLV-1860", 652), ("body:27", "ACT-V-1908", 108), ("body:27", "ACT-XLV-1860", 652), ("body:30", "ACT-V-1898", 109), ("body:33", "ACT-V-1908", 108), ("body:33", "ACT-XLV-1860", 652), ("body:33", "ACT-V-1898", 109), ("body:34", "Companies Ordinance, 1984", 962)]
def instr_78_defRefs : List (String × String × Nat) :=
  []
def instr_78 : Instr :=
  { code := "ACT-XIX-1997",
    title := "Central Depositories Act, 1997",
    year := 1997,
    sections := instr_78_sections,
    defs := instr_78_defs,
    internalRefs := instr_78_internalRefs,
    externalRefs := instr_78_externalRefs,
    defRefs := instr_78_defRefs }
theorem instr_78_internal : internalFaults instr_78 = [] := by decide +kernel
theorem instr_78_omitted : omittedRefFaults instr_78 = [] := by decide +kernel
theorem instr_78_external : externalFaults statuteIndex instr_78 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:3", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:9", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:25", "Companies Ordinance, 1984"), ("body:27", "Companies Ordinance, 1984"), ("body:27", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_78_defrefs : defRefFaults instr_78 = [] := by decide +kernel

-- ORD-XXXIV-1979: Central Excise Duty on Sugar (Validation) Ordinance, 1979
def instr_79_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_79_defs : List String :=
  []
def instr_79_internalRefs : List (String × String × Nat) :=
  []
def instr_79_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-I-1944", 79)]
def instr_79_defRefs : List (String × String × Nat) :=
  []
def instr_79 : Instr :=
  { code := "ORD-XXXIV-1979",
    title := "Central Excise Duty on Sugar (Validation) Ordinance, 1979",
    year := 1979,
    sections := instr_79_sections,
    defs := instr_79_defs,
    internalRefs := instr_79_internalRefs,
    externalRefs := instr_79_externalRefs,
    defRefs := instr_79_defRefs }
theorem instr_79_internal : internalFaults instr_79 = [] := by decide +kernel
theorem instr_79_omitted : omittedRefFaults instr_79 = [] := by decide +kernel
theorem instr_79_external : externalFaults statuteIndex instr_79 = [] := by decide +kernel
theorem instr_79_defrefs : defRefFaults instr_79 = [] := by decide +kernel

-- ACT-I-1944: Central Excises And Salt Act,1944)
def instr_80_sections : List Section :=
  []
def instr_80_defs : List String :=
  []
def instr_80_internalRefs : List (String × String × Nat) :=
  []
def instr_80_externalRefs : List (String × String × Nat) :=
  []
def instr_80_defRefs : List (String × String × Nat) :=
  []
def instr_80 : Instr :=
  { code := "ACT-I-1944",
    title := "Central Excises And Salt Act,1944)",
    year := 1944,
    sections := instr_80_sections,
    defs := instr_80_defs,
    internalRefs := instr_80_internalRefs,
    externalRefs := instr_80_externalRefs,
    defRefs := instr_80_defRefs }
theorem instr_80_internal : internalFaults instr_80 = [] := by decide +kernel
theorem instr_80_omitted : omittedRefFaults instr_80 = [] := by decide +kernel
theorem instr_80_external : externalFaults statuteIndex instr_80 = [] := by decide +kernel
theorem instr_80_defrefs : defRefFaults instr_80 = [] := by decide +kernel

-- ORD-VII-1970: Central Law Officers Ordinance, 1970
def instr_81_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] }]
def instr_81_defs : List String :=
  []
def instr_81_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3A", "2", 1)]
def instr_81_externalRefs : List (String × String × Nat) :=
  [("body:3A", "Central Law Officers (Amendment) Ordinance, 1979", 962)]
def instr_81_defRefs : List (String × String × Nat) :=
  []
def instr_81 : Instr :=
  { code := "ORD-VII-1970",
    title := "Central Law Officers Ordinance, 1970",
    year := 1970,
    sections := instr_81_sections,
    defs := instr_81_defs,
    internalRefs := instr_81_internalRefs,
    externalRefs := instr_81_externalRefs,
    defRefs := instr_81_defRefs }
theorem instr_81_internal : internalFaults instr_81 = [] := by decide +kernel
theorem instr_81_omitted : omittedRefFaults instr_81 = [] := by decide +kernel
theorem instr_81_external : externalFaults statuteIndex instr_81 = [("body:3A", "Central Law Officers (Amendment) Ordinance, 1979")] := by decide +kernel
theorem instr_81_defrefs : defRefFaults instr_81 = [] := by decide +kernel

-- ACT-XXIV-1974: Centres of Excellence Act, 1974
def instr_82_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Board", "def:Centre", "def:Commission", "def:Director", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_82_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "regulations", "rules"]
def instr_82_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "11", 11), ("body:2", "10", 10)]
def instr_82_externalRefs : List (String × String × Nat) :=
  []
def instr_82_defRefs : List (String × String × Nat) :=
  []
def instr_82 : Instr :=
  { code := "ACT-XXIV-1974",
    title := "Centres of Excellence Act, 1974",
    year := 1974,
    sections := instr_82_sections,
    defs := instr_82_defs,
    internalRefs := instr_82_internalRefs,
    externalRefs := instr_82_externalRefs,
    defRefs := instr_82_defRefs }
theorem instr_82_internal : internalFaults instr_82 = [] := by decide +kernel
theorem instr_82_omitted : omittedRefFaults instr_82 = [] := by decide +kernel
theorem instr_82_external : externalFaults statuteIndex instr_82 = [] := by decide +kernel
theorem instr_82_defrefs : defRefFaults instr_82 = [] := by decide +kernel

-- ORD-XXII-1981: Chairman and Members of Federal Land Commission (Validation of Orders) Ordinance, 1981
def instr_83_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_83_defs : List String :=
  []
def instr_83_internalRefs : List (String × String × Nat) :=
  []
def instr_83_externalRefs : List (String × String × Nat) :=
  [("body:2", "Dir and Swat (Devolution and Distribution of Property) Regulation, 1972", 962), ("body:2", "Dir and Swat (Settlement of Disputes of Immovable Property) Regulation, 1972", 962), ("body:2", "Distribution of Property (Chitral) Regulation, 1974", 962), ("body:2", "Settlement of Disputes of Immovable Property (Chitral) Regulation, 1974", 962)]
def instr_83_defRefs : List (String × String × Nat) :=
  []
def instr_83 : Instr :=
  { code := "ORD-XXII-1981",
    title := "Chairman and Members of Federal Land Commission (Validation of Orders) Ordinance, 1981",
    year := 1981,
    sections := instr_83_sections,
    defs := instr_83_defs,
    internalRefs := instr_83_internalRefs,
    externalRefs := instr_83_externalRefs,
    defRefs := instr_83_defRefs }
theorem instr_83_internal : internalFaults instr_83 = [] := by decide +kernel
theorem instr_83_omitted : omittedRefFaults instr_83 = [] := by decide +kernel
theorem instr_83_external : externalFaults statuteIndex instr_83 = [("body:2", "Dir and Swat (Devolution and Distribution of Property) Regulation, 1972"), ("body:2", "Dir and Swat (Settlement of Disputes of Immovable Property) Regulation, 1972"), ("body:2", "Distribution of Property (Chitral) Regulation, 1974"), ("body:2", "Settlement of Disputes of Immovable Property (Chitral) Regulation, 1974")] := by decide +kernel
theorem instr_83_defrefs : defRefFaults instr_83 = [] := by decide +kernel

-- ACT-LXXXII-1975: Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975
def instr_84_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Assembly", "def:Chairman", "def:official residence", "def:Speaker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "cl:(f)", "cl:(g)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17A", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "19AA", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19B", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] }]
def instr_84_defs : List String :=
  ["Assembly", "Chairman", "official residence", "Speaker"]
def instr_84_internalRefs : List (String × String × Nat) :=
  [("body:9", "10", 10), ("body:9", "10", 10)]
def instr_84_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_84_defRefs : List (String × String × Nat) :=
  []
def instr_84 : Instr :=
  { code := "ACT-LXXXII-1975",
    title := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_84_sections,
    defs := instr_84_defs,
    internalRefs := instr_84_internalRefs,
    externalRefs := instr_84_externalRefs,
    defRefs := instr_84_defRefs }
theorem instr_84_internal : internalFaults instr_84 = [] := by decide +kernel
theorem instr_84_omitted : omittedRefFaults instr_84 = [] := by decide +kernel
theorem instr_84_external : externalFaults statuteIndex instr_84 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_84_defrefs : defRefFaults instr_84 = [] := by decide +kernel

-- ACT-XIV-1920: Charitable and Religious Trusts Act, 1920
def instr_85_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:the Court"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_85_defs : List String :=
  ["the Court"]
def instr_85_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "5", 4), ("body:6", "5", 4)]
def instr_85_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1908", 108), ("body:5", "ACT-V-1908", 108), ("body:6", "ACT-V-1908", 108), ("body:9", "ACT-V-1908", 108), ("body:9", "ACT-XXI-1860", 819), ("body:10", "ACT-V-1908", 108), ("body:11", "ACT-V-1908", 108), ("body:11", "ACT-V-1908", 108)]
def instr_85_defRefs : List (String × String × Nat) :=
  []
def instr_85 : Instr :=
  { code := "ACT-XIV-1920",
    title := "Charitable and Religious Trusts Act, 1920",
    year := 1920,
    sections := instr_85_sections,
    defs := instr_85_defs,
    internalRefs := instr_85_internalRefs,
    externalRefs := instr_85_externalRefs,
    defRefs := instr_85_defRefs }
theorem instr_85_internal : internalFaults instr_85 = [] := by decide +kernel
theorem instr_85_omitted : omittedRefFaults instr_85 = [] := by decide +kernel
theorem instr_85_external : externalFaults statuteIndex instr_85 = [] := by decide +kernel
theorem instr_85_defrefs : defRefFaults instr_85 = [] := by decide +kernel

-- ACT-VI-1890: Charitable Endowments Act, 1890
def instr_86_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:charitable purpose"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["def:the appropriate Government"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_86_defs : List String :=
  ["charitable purpose", "the appropriate Government"]
def instr_86_internalRefs : List (String × String × Nat) :=
  [("body:8", "4", 4), ("body:8", "5", 5), ("body:13", "5", 5)]
def instr_86_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-II-1913", 566), ("body:15", "ACT-II-1913", 566), ("body:16", "Rep by the Devolution Act, 1920", 962)]
def instr_86_defRefs : List (String × String × Nat) :=
  []
def instr_86 : Instr :=
  { code := "ACT-VI-1890",
    title := "Charitable Endowments Act, 1890",
    year := 1890,
    sections := instr_86_sections,
    defs := instr_86_defs,
    internalRefs := instr_86_internalRefs,
    externalRefs := instr_86_externalRefs,
    defRefs := instr_86_defRefs }
theorem instr_86_internal : internalFaults instr_86 = [] := by decide +kernel
theorem instr_86_omitted : omittedRefFaults instr_86 = [] := by decide +kernel
theorem instr_86_external : externalFaults statuteIndex instr_86 = [("body:16", "Rep by the Devolution Act, 1920")] := by decide +kernel
theorem instr_86_defrefs : defRefFaults instr_86 = [] := by decide +kernel

-- ACT-XXXI-1953: Charitable Funds (Regulation of Collections) Act, 1953
def instr_87_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(gg)", "cl:(h)", "def:private fund", "def:charitable fund", "def:declaration", "def:Commissioner", "def:sanctioning authority", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_87_defs : List String :=
  ["private fund", "charitable fund", "declaration", "Commissioner", "sanctioning authority", "prescribed"]
def instr_87_internalRefs : List (String × String × Nat) :=
  []
def instr_87_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XXI-1860", 819), ("body:8", "ACT-VI-1890", 85)]
def instr_87_defRefs : List (String × String × Nat) :=
  []
def instr_87 : Instr :=
  { code := "ACT-XXXI-1953",
    title := "Charitable Funds (Regulation of Collections) Act, 1953",
    year := 1953,
    sections := instr_87_sections,
    defs := instr_87_defs,
    internalRefs := instr_87_internalRefs,
    externalRefs := instr_87_externalRefs,
    defRefs := instr_87_defRefs }
theorem instr_87_internal : internalFaults instr_87 = [] := by decide +kernel
theorem instr_87_omitted : omittedRefFaults instr_87 = [] := by decide +kernel
theorem instr_87_external : externalFaults statuteIndex instr_87 = [] := by decide +kernel
theorem instr_87_defrefs : defRefFaults instr_87 = [] := by decide +kernel

-- ORD-X-1961: Chartered Accountant Ordinance, 1961
def instr_88_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(gg)", "cl:(h)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "expl", "def:associate", "def:chartered accountant", "def:Council", "def:fellow", "def:Institute", "def:prescribed", "def:Register", "def:registered accountant", "def:student", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(mm)", "cl:(n)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "20B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20C", omitted := false, subs := [] },
   { ctx := "body", label := "20D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "20E", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20F", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "20G", omitted := false, subs := [] },
   { ctx := "body", label := "20H", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20I", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20J", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20K", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(kk)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/10", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "part2/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "part3", omitted := false, subs := [] },
   { ctx := "sch1", label := "part3/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "part3/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "part3/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "part4/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "part1/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "part2", omitted := false, subs := [] },
   { ctx := "sch2", label := "part2/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "part2/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "part2/3", omitted := false, subs := [] }]
def instr_88_defs : List String :=
  ["associate", "chartered accountant", "Council", "fellow", "Institute", "prescribed", "Register", "registered accountant", "student", "year"]
def instr_88_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "4", 3), ("body:10", "9", 8), ("body:11", "9", 8), ("body:11", "9", 8), ("body:19", "8", 7), ("body:20", "9", 8), ("body:20B", "20A", 20), ("body:20C", "20B", 21), ("body:20D", "20B", 21), ("body:20E", "20B", 21), ("body:20F", "20D", 23), ("body:20K", "20D", 23), ("body:20K", "20D", 23)]
def instr_88_externalRefs : List (String × String × Nat) :=
  [("body:6", "Companies Act, 1913", 962), ("body:14", "Chartered Accountants (Amendment) Ordinance, 1983", 962), ("body:20H", "ACT-V-1908", 108), ("sch1:partI/8", "Companies Act, 1913", 962)]
def instr_88_defRefs : List (String × String × Nat) :=
  []
def instr_88 : Instr :=
  { code := "ORD-X-1961",
    title := "Chartered Accountant Ordinance, 1961",
    year := 1961,
    sections := instr_88_sections,
    defs := instr_88_defs,
    internalRefs := instr_88_internalRefs,
    externalRefs := instr_88_externalRefs,
    defRefs := instr_88_defRefs }
theorem instr_88_internal : internalFaults instr_88 = [] := by decide +kernel
theorem instr_88_omitted : omittedRefFaults instr_88 = [] := by decide +kernel
theorem instr_88_external : externalFaults statuteIndex instr_88 = [("body:6", "Companies Act, 1913"), ("body:14", "Chartered Accountants (Amendment) Ordinance, 1983"), ("sch1:partI/8", "Companies Act, 1913")] := by decide +kernel
theorem instr_88_defrefs : defRefFaults instr_88 = [] := by decide +kernel

-- ACT-XLI-1973: Chemical Fertilizers (Development Surcharge) Act, 1973
def instr_89_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:company", "def:development surcharge", "def:incidental charges"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_89_defs : List String :=
  ["company", "development surcharge", "incidental charges"]
def instr_89_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:6", "3", 2)]
def instr_89_externalRefs : List (String × String × Nat) :=
  [("body:2", "Chemical Fertilizers (Development Surcharge) Ordinance, 1973", 962), ("body:4", "ACT-I-1944", 79), ("body:5", "ACT-XXIX-1977", 714)]
def instr_89_defRefs : List (String × String × Nat) :=
  []
def instr_89 : Instr :=
  { code := "ACT-XLI-1973",
    title := "Chemical Fertilizers (Development Surcharge) Act, 1973",
    year := 1973,
    sections := instr_89_sections,
    defs := instr_89_defs,
    internalRefs := instr_89_internalRefs,
    externalRefs := instr_89_externalRefs,
    defRefs := instr_89_defRefs }
theorem instr_89_internal : internalFaults instr_89 = [] := by decide +kernel
theorem instr_89_omitted : omittedRefFaults instr_89 = [] := by decide +kernel
theorem instr_89_external : externalFaults statuteIndex instr_89 = [("body:2", "Chemical Fertilizers (Development Surcharge) Ordinance, 1973")] := by decide +kernel
theorem instr_89_defrefs : defRefFaults instr_89 = [] := by decide +kernel

-- ORD-LIV-2000: Chemical Weapons Convention Implementation Ordinance, 2000.
def instr_90_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(iv)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:assistance inspection", "def:challenge inspection", "def:chemical weapons", "def:Convention", "def:National Authority", "def:permitted purposes", "def:precursor", "def:prescribed", "def:riot control agent", "def:routine inspection", "def:scheduled chemical", "def:toxic chemical", "def:Verification Annex"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
   { ctx := "sch3", label := "9", omitted := false, subs := [] },
   { ctx := "sch3", label := "10", omitted := false, subs := [] },
   { ctx := "sch3", label := "11", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/12", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/13", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/14", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/15", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch3", label := "partY/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)"] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/16", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/17", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/18", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/19", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch3", label := "partY/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)"] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/20", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/7", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "partY/e", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/8", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/e", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch3", label := "partY/9", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/10", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "partY/11", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/12", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/13", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/e", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/7", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/8", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/9", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/10", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "partY/11", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/12", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/e", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/13", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/7", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partY/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch5", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch5", label := "3", omitted := false, subs := [] },
   { ctx := "sch5", label := "4", omitted := false, subs := [] },
   { ctx := "sch5", label := "5", omitted := false, subs := [] },
   { ctx := "sch5", label := "6", omitted := false, subs := [] },
   { ctx := "sch5", label := "7", omitted := false, subs := [] },
   { ctx := "sch5", label := "8", omitted := false, subs := [] },
   { ctx := "sch5", label := "9", omitted := false, subs := [] },
   { ctx := "sch5", label := "10", omitted := false, subs := [] },
   { ctx := "sch5", label := "11", omitted := false, subs := [] },
   { ctx := "sch5", label := "12", omitted := false, subs := [] },
   { ctx := "sch5", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "sch5", label := "14", omitted := false, subs := [] },
   { ctx := "sch5", label := "15", omitted := false, subs := [] },
   { ctx := "sch5", label := "16", omitted := false, subs := [] },
   { ctx := "sch5", label := "17", omitted := false, subs := [] },
   { ctx := "sch5", label := "18", omitted := false, subs := [] },
   { ctx := "sch5", label := "19", omitted := false, subs := [] },
   { ctx := "sch5", label := "20", omitted := false, subs := [] },
   { ctx := "sch5", label := "21", omitted := false, subs := [] },
   { ctx := "sch5", label := "22", omitted := false, subs := [] },
   { ctx := "sch5", label := "23", omitted := false, subs := [] }]
def instr_90_defs : List String :=
  ["assistance inspection", "challenge inspection", "chemical weapons", "Convention", "National Authority", "permitted purposes", "precursor", "prescribed", "riot control agent", "routine inspection", "scheduled chemical", "toxic chemical", "Verification Annex"]
def instr_90_internalRefs : List (String × String × Nat) :=
  [("body:2", "9", 8), ("body:13", "12", 11), ("body:14", "12", 11), ("body:14", "12", 11), ("body:15", "12", 11), ("body:16", "12", 11), ("body:18", "12", 11), ("body:18", "14", 13), ("body:18", "16", 15), ("body:19", "12", 11)]
def instr_90_externalRefs : List (String × String × Nat) :=
  []
def instr_90_defRefs : List (String × String × Nat) :=
  []
def instr_90 : Instr :=
  { code := "ORD-LIV-2000",
    title := "Chemical Weapons Convention Implementation Ordinance, 2000.",
    year := 2000,
    sections := instr_90_sections,
    defs := instr_90_defs,
    internalRefs := instr_90_internalRefs,
    externalRefs := instr_90_externalRefs,
    defRefs := instr_90_defRefs }
theorem instr_90_internal : internalFaults instr_90 = [] := by decide +kernel
theorem instr_90_omitted : omittedRefFaults instr_90 = [] := by decide +kernel
theorem instr_90_external : externalFaults statuteIndex instr_90 = [] := by decide +kernel
theorem instr_90_defrefs : defRefFaults instr_90 = [] := by decide +kernel

-- ACT-LV-1975: Chief Election Commissioner (Salary, Allowances and Privileges) Act, 1975
def instr_91_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Commissioner", "def:Constitution"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] }]
def instr_91_defs : List String :=
  ["Commissioner", "Constitution"]
def instr_91_internalRefs : List (String × String × Nat) :=
  []
def instr_91_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_91_defRefs : List (String × String × Nat) :=
  []
def instr_91 : Instr :=
  { code := "ACT-LV-1975",
    title := "Chief Election Commissioner (Salary, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_91_sections,
    defs := instr_91_defs,
    internalRefs := instr_91_internalRefs,
    externalRefs := instr_91_externalRefs,
    defRefs := instr_91_defRefs }
theorem instr_91_internal : internalFaults instr_91 = [] := by decide +kernel
theorem instr_91_omitted : omittedRefFaults instr_91 = [] := by decide +kernel
theorem instr_91_external : externalFaults statuteIndex instr_91 = [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_91_defrefs : defRefFaults instr_91 = [] := by decide +kernel

-- ACT-XIX-1929: Child Marriage Restraint Act, 1929
def instr_92_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:child", "def:child marriage", "def:minor", "def:Union Council"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] }]
def instr_92_defs : List String :=
  ["child", "child marriage", "minor", "Union Council"]
def instr_92_internalRefs : List (String × String × Nat) :=
  [("body:7", "3", 2), ("body:12", "3", 2), ("body:12", "4", 3), ("body:12", "5", 4), ("body:12", "6", 5)]
def instr_92_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-X-1897", 287), ("body:7", "ACT-XLV-1860", 652), ("body:8", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109)]
def instr_92_defRefs : List (String × String × Nat) :=
  []
def instr_92 : Instr :=
  { code := "ACT-XIX-1929",
    title := "Child Marriage Restraint Act, 1929",
    year := 1929,
    sections := instr_92_sections,
    defs := instr_92_defs,
    internalRefs := instr_92_internalRefs,
    externalRefs := instr_92_externalRefs,
    defRefs := instr_92_defRefs }
theorem instr_92_internal : internalFaults instr_92 = [] := by decide +kernel
theorem instr_92_omitted : omittedRefFaults instr_92 = [("body:7", "3"), ("body:12", "3")] := by decide +kernel
theorem instr_92_external : externalFaults statuteIndex instr_92 = [] := by decide +kernel
theorem instr_92_defrefs : defRefFaults instr_92 = [] := by decide +kernel

-- ACT-II-1933: Children (Pledging of Labour) Act, 1933
def instr_93_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov", "def:an agreement to pledge the labour of a child", "def:child", "def:guardian"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_93_defs : List String :=
  ["an agreement to pledge the labour of a child", "child", "guardian"]
def instr_93_internalRefs : List (String × String × Nat) :=
  [("body:1", "2", 1), ("body:1", "3", 2)]
def instr_93_externalRefs : List (String × String × Nat) :=
  []
def instr_93_defRefs : List (String × String × Nat) :=
  []
def instr_93 : Instr :=
  { code := "ACT-II-1933",
    title := "Children (Pledging of Labour) Act, 1933",
    year := 1933,
    sections := instr_93_sections,
    defs := instr_93_defs,
    internalRefs := instr_93_internalRefs,
    externalRefs := instr_93_externalRefs,
    defRefs := instr_93_defRefs }
theorem instr_93_internal : internalFaults instr_93 = [] := by decide +kernel
theorem instr_93_omitted : omittedRefFaults instr_93 = [] := by decide +kernel
theorem instr_93_external : externalFaults statuteIndex instr_93 = [] := by decide +kernel
theorem instr_93_defrefs : defRefFaults instr_93 = [] := by decide +kernel

-- ACT-V-2021: China Pakistan Economic Corridor Authority Act, 2021
def instr_94_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "def:Authority", "def:Budget Committee", "def:Chairperson", "def:Executive Director Operations", "def:Executive Director Research", "def:Government", "def:Joint Cooperation Committee", "def:Joint Working Group", "def:Member", "def:misconduct", "def:Principal Accounting Officer", "def:record", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] }]
def instr_94_defs : List String :=
  ["Authority", "Budget Committee", "Chairperson", "Executive Director Operations", "Executive Director Research", "Government", "Joint Cooperation Committee", "Joint Working Group", "Member", "misconduct", "Principal Accounting Officer", "record", "regulations", "rules"]
def instr_94_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "16", 16), ("body:2", "6", 6), ("body:2", "8", 8), ("body:2", "9", 9), ("body:2", "7", 7), ("body:2", "16", 16), ("body:2", "25", 25), ("body:2", "24", 24), ("body:6", "5", 5), ("body:14", "4", 4)]
def instr_94_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 102), ("body:20", "ACT-XLV-1860", 652), ("body:21", "ACT-LXXI-1973", 102), ("body:21", "ACT-LXXI-1973", 102), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019", 962), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019", 962)]
def instr_94_defRefs : List (String × String × Nat) :=
  []
def instr_94 : Instr :=
  { code := "ACT-V-2021",
    title := "China Pakistan Economic Corridor Authority Act, 2021",
    year := 2021,
    sections := instr_94_sections,
    defs := instr_94_defs,
    internalRefs := instr_94_internalRefs,
    externalRefs := instr_94_externalRefs,
    defRefs := instr_94_defRefs }
theorem instr_94_internal : internalFaults instr_94 = [] := by decide +kernel
theorem instr_94_omitted : omittedRefFaults instr_94 = [] := by decide +kernel
theorem instr_94_external : externalFaults statuteIndex instr_94 = [("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019"), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019")] := by decide +kernel
theorem instr_94_defrefs : defRefFaults instr_94 = [] := by decide +kernel

-- ACT-XV-1872: Christian Marriage Act, 1872
def instr_95_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:Anglican", "def:Church of Scotland", "def:Roman Catholic", "def:Church", "def:minor", "def:Christians", "def:Native Christians"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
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
   { ctx := "body", label := "38", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "43", omitted := true, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := true, subs := [] },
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
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := true, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := true, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "sch1", label := "0", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIES", omitted := false, subs := [] }]
def instr_95_defs : List String :=
  ["Anglican", "Church of Scotland", "Roman Catholic", "Church", "minor", "Christians", "Native Christians"]
def instr_95_internalRefs : List (String × String × Nat) :=
  [("body:14", "12", 11), ("body:15", "13", 12), ("body:18", "17", 16), ("body:20", "19", 18), ("body:22", "19", 18), ("body:23", "17", 16), ("body:37", "5", 4), ("body:37", "5", 4), ("body:37", "28", 27), ("body:37", "36", 35), ("body:42", "41", 40), ("body:44", "19", 18), ("body:48", "44", 43), ("body:49", "44", 43), ("body:49", "45", 44), ("body:49", "46", 45), ("body:50", "41", 40), ("body:52", "40", 39), ("body:59", "37", 36), ("body:60", "9", 8), ("body:60", "19", 18), ("body:61", "60", 59), ("body:62", "9", 8), ("body:63", "62", 61), ("body:64", "62", 61), ("body:64", "63", 62), ("body:64", "37", 36), ("body:65", "62", 61), ("body:65", "63", 62), ("body:65", "64", 63), ("body:68", "5", 4), ("body:69", "10", 9), ("body:71", "40", 39), ("body:77", "4", 3), ("body:77", "5", 4), ("body:82", "63", 62), ("body:82", "79", 78), ("body:83", "82", 81)]
def instr_95_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VI-1886", 57), ("body:56", "(Revision and Declaration) Ordinance, 1981", 962), ("body:66", "ACT-XLV-1860", 652), ("body:67", "ACT-XLV-1860", 652), ("body:72", "ACT-XLV-1860", 652)]
def instr_95_defRefs : List (String × String × Nat) :=
  []
def instr_95 : Instr :=
  { code := "ACT-XV-1872",
    title := "Christian Marriage Act, 1872",
    year := 1872,
    sections := instr_95_sections,
    defs := instr_95_defs,
    internalRefs := instr_95_internalRefs,
    externalRefs := instr_95_externalRefs,
    defRefs := instr_95_defRefs }
theorem instr_95_internal : internalFaults instr_95 = [] := by decide +kernel
theorem instr_95_omitted : omittedRefFaults instr_95 = [] := by decide +kernel
theorem instr_95_external : externalFaults statuteIndex instr_95 = [("body:56", "(Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_95_defrefs : defRefFaults instr_95 = [] := by decide +kernel

-- ACT-XXIII-1899: Church of Scotland Kirk Sessions Act, 1899
def instr_96_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_96_defs : List String :=
  []
def instr_96_internalRefs : List (String × String × Nat) :=
  []
def instr_96_externalRefs : List (String × String × Nat) :=
  []
def instr_96_defRefs : List (String × String × Nat) :=
  []
def instr_96 : Instr :=
  { code := "ACT-XXIII-1899",
    title := "Church of Scotland Kirk Sessions Act, 1899",
    year := 1899,
    sections := instr_96_sections,
    defs := instr_96_defs,
    internalRefs := instr_96_internalRefs,
    externalRefs := instr_96_externalRefs,
    defRefs := instr_96_defRefs }
theorem instr_96_internal : internalFaults instr_96 = [] := by decide +kernel
theorem instr_96_omitted : omittedRefFaults instr_96 = [] := by decide +kernel
theorem instr_96_external : externalFaults statuteIndex instr_96 = [] := by decide +kernel
theorem instr_96_defrefs : defRefFaults instr_96 = [] := by decide +kernel

-- ORD-LXXIII-1979: Cigarettes (Printing of Warning) Ordinance, 1979
def instr_97_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:cigarette", "def:health warning", "def:packet"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_97_defs : List String :=
  ["cigarette", "health warning", "packet"]
def instr_97_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "3", 2), ("body:5", "4", 3), ("body:6", "4", 3)]
def instr_97_externalRefs : List (String × String × Nat) :=
  []
def instr_97_defRefs : List (String × String × Nat) :=
  []
def instr_97 : Instr :=
  { code := "ORD-LXXIII-1979",
    title := "Cigarettes (Printing of Warning) Ordinance, 1979",
    year := 1979,
    sections := instr_97_sections,
    defs := instr_97_defs,
    internalRefs := instr_97_internalRefs,
    externalRefs := instr_97_externalRefs,
    defRefs := instr_97_defRefs }
theorem instr_97_internal : internalFaults instr_97 = [] := by decide +kernel
theorem instr_97_omitted : omittedRefFaults instr_97 = [] := by decide +kernel
theorem instr_97_external : externalFaults statuteIndex instr_97 = [] := by decide +kernel
theorem instr_97_defrefs : defRefFaults instr_97 = [] := by decide +kernel

-- ACT-XI-1972: CiviI Commotion Compensation Fund (Repeal) Act, 1972
def instr_98_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := true, subs := [] }]
def instr_98_defs : List String :=
  []
def instr_98_internalRefs : List (String × String × Nat) :=
  []
def instr_98_externalRefs : List (String × String × Nat) :=
  [("body:2", "Civil Commotion Compensation Fund Ordinance, 1971", 962)]
def instr_98_defRefs : List (String × String × Nat) :=
  []
def instr_98 : Instr :=
  { code := "ACT-XI-1972",
    title := "CiviI Commotion Compensation Fund (Repeal) Act, 1972",
    year := 1972,
    sections := instr_98_sections,
    defs := instr_98_defs,
    internalRefs := instr_98_internalRefs,
    externalRefs := instr_98_externalRefs,
    defRefs := instr_98_defRefs }
theorem instr_98_internal : internalFaults instr_98 = [] := by decide +kernel
theorem instr_98_omitted : omittedRefFaults instr_98 = [] := by decide +kernel
theorem instr_98_external : externalFaults statuteIndex instr_98 = [("body:2", "Civil Commotion Compensation Fund Ordinance, 1971")] := by decide +kernel
theorem instr_98_defrefs : defRefFaults instr_98 = [] := by decide +kernel

-- ORD-XXXII-1960: Civil Aviation Ordinance, 1960
def instr_99_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:aerodrome", "def:aircraft", "def:airport", "def:air transport service", "def:commercial flying", "def:export", "def:import", "def:landing area", "def:prescribed", "def:purposes of civil aviation", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6B", omitted := false, subs := [] },
   { ctx := "body", label := "6C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6D", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15A", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_99_defs : List String :=
  ["aerodrome", "aircraft", "airport", "air transport service", "commercial flying", "export", "import", "landing area", "prescribed", "purposes of civil aviation", "rules"]
def instr_99_internalRefs : List (String × String × Nat) :=
  [("body:6B", "6A", 6), ("body:6B", "6", 5), ("body:6C", "6", 5), ("body:6D", "6A", 6), ("body:6D", "6A", 6), ("body:6D", "6A", 6), ("body:8", "5", 4), ("body:10", "9", 12), ("body:10", "15", 18), ("body:15", "10", 13), ("body:17", "5", 4)]
def instr_99_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XVII-1927", 429), ("body:6", "ACT-I-1894", 409), ("body:6C", "ACT-V-1908", 108), ("body:9", "ACT-XV-1908", 695), ("body:12", "Part VII of the Merchant Shipping Act, 1923", 962), ("body:13", "Patents and Designs Act, 1911", 962), ("body:15", "ACT-V-1898", 109), ("body:15", "ACT-V-1898", 109), ("body:20", "Repealing and Amending Ordinance, 1965", 962)]
def instr_99_defRefs : List (String × String × Nat) :=
  []
def instr_99 : Instr :=
  { code := "ORD-XXXII-1960",
    title := "Civil Aviation Ordinance, 1960",
    year := 1960,
    sections := instr_99_sections,
    defs := instr_99_defs,
    internalRefs := instr_99_internalRefs,
    externalRefs := instr_99_externalRefs,
    defRefs := instr_99_defRefs }
theorem instr_99_internal : internalFaults instr_99 = [] := by decide +kernel
theorem instr_99_omitted : omittedRefFaults instr_99 = [] := by decide +kernel
theorem instr_99_external : externalFaults statuteIndex instr_99 = [("body:12", "Part VII of the Merchant Shipping Act, 1923"), ("body:13", "Patents and Designs Act, 1911"), ("body:20", "Repealing and Amending Ordinance, 1965")] := by decide +kernel
theorem instr_99_defrefs : defRefFaults instr_99 = [] := by decide +kernel

-- ACT-XXXI-1952: Civil Defence Act, 1952
def instr_100_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "1A", omitted := false, subs := ["ss:(1)", "ss:(2)", "def:Civil Defence Services"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_100_defs : List String :=
  ["Civil Defence Services"]
def instr_100_internalRefs : List (String × String × Nat) :=
  [("body:6", "7", 7), ("body:6", "7", 7)]
def instr_100_externalRefs : List (String × String × Nat) :=
  [("body:6", "the Constitution", 962), ("body:6", "ACT-I-1894", 409), ("body:6", "Government of India Act, 1935", 962), ("body:10", "Civil Defence Ordinance, 1951", 962), ("body:10", "Civil Defence (Special Powers) Ordinance, 1951", 962), ("body:10", "Civil Defence Ordinance, 1951", 962), ("body:10", "Civil Defence Ordinance, 1951", 962)]
def instr_100_defRefs : List (String × String × Nat) :=
  []
def instr_100 : Instr :=
  { code := "ACT-XXXI-1952",
    title := "Civil Defence Act, 1952",
    year := 1952,
    sections := instr_100_sections,
    defs := instr_100_defs,
    internalRefs := instr_100_internalRefs,
    externalRefs := instr_100_externalRefs,
    defRefs := instr_100_defRefs }
theorem instr_100_internal : internalFaults instr_100 = [] := by decide +kernel
theorem instr_100_omitted : omittedRefFaults instr_100 = [] := by decide +kernel
theorem instr_100_external : externalFaults statuteIndex instr_100 = [("body:6", "the Constitution"), ("body:6", "Government of India Act, 1935"), ("body:10", "Civil Defence Ordinance, 1951"), ("body:10", "Civil Defence (Special Powers) Ordinance, 1951"), ("body:10", "Civil Defence Ordinance, 1951"), ("body:10", "Civil Defence Ordinance, 1951")] := by decide +kernel
theorem instr_100_defrefs : defRefFaults instr_100 = [] := by decide +kernel

-- ORD-XXVII-1965: Civil Pioneer Force Ordinance, 1965
def instr_101_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Chief Controller", "def:Controller", "def:Detachment", "def:enrolled person", "def:party", "def:prescribed", "def:service in a war area", "def:Superior Officer", "def:unit"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "cl:(j)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] }]
def instr_101_defs : List String :=
  ["Chief Controller", "Controller", "Detachment", "enrolled person", "party", "prescribed", "service in a war area", "Superior Officer", "unit"]
def instr_101_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "3", 2), ("body:8", "7", 6), ("body:14", "12", 11), ("body:15", "12", 11), ("body:16", "12", 11), ("body:18", "12", 11), ("body:18", "14", 13), ("body:18", "15", 14), ("body:18", "16", 15), ("body:19", "14", 13), ("body:19", "15", 14), ("body:19", "16", 15), ("body:19", "14", 13), ("body:19", "15", 14), ("body:19", "20", 19)]
def instr_101_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-LIII-1952", 608), ("body:12", "PO-4-1979", 726), ("body:18", "ACT-V-1898", 109), ("body:18", "ACT-V-1898", 109), ("body:18", "ACT-V-1898", 109)]
def instr_101_defRefs : List (String × String × Nat) :=
  []
def instr_101 : Instr :=
  { code := "ORD-XXVII-1965",
    title := "Civil Pioneer Force Ordinance, 1965",
    year := 1965,
    sections := instr_101_sections,
    defs := instr_101_defs,
    internalRefs := instr_101_internalRefs,
    externalRefs := instr_101_externalRefs,
    defRefs := instr_101_defRefs }
theorem instr_101_internal : internalFaults instr_101 = [] := by decide +kernel
theorem instr_101_omitted : omittedRefFaults instr_101 = [] := by decide +kernel
theorem instr_101_external : externalFaults statuteIndex instr_101 = [] := by decide +kernel
theorem instr_101_defrefs : defRefFaults instr_101 = [] := by decide +kernel

-- ORD-II-2001: Civil Servants (Validation of Rules) Ordinance, 2001
def instr_102_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_102_defs : List String :=
  []
def instr_102_internalRefs : List (String × String × Nat) :=
  []
def instr_102_externalRefs : List (String × String × Nat) :=
  []
def instr_102_defRefs : List (String × String × Nat) :=
  []
def instr_102 : Instr :=
  { code := "ORD-II-2001",
    title := "Civil Servants (Validation of Rules) Ordinance, 2001",
    year := 2001,
    sections := instr_102_sections,
    defs := instr_102_defs,
    internalRefs := instr_102_internalRefs,
    externalRefs := instr_102_externalRefs,
    defRefs := instr_102_defRefs }
theorem instr_102_internal : internalFaults instr_102 = [] := by decide +kernel
theorem instr_102_omitted : omittedRefFaults instr_102 = [] := by decide +kernel
theorem instr_102_external : externalFaults statuteIndex instr_102 = [] := by decide +kernel
theorem instr_102_defrefs : defRefFaults instr_102 = [] := by decide +kernel

-- ACT-LXXI-1973: Civil Servants Act, 1973
def instr_103_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "def:ad hoc appointment", "def:civil servant", "def:initial appointment", "def:pay", "def:permanent post", "def:prescribed", "def:rules", "def:selection authority", "def:temporary post"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "12A", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "15A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "23B", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_103_defs : List String :=
  ["ad hoc appointment", "civil servant", "initial appointment", "pay", "permanent post", "prescribed", "rules", "selection authority", "temporary post"]
def instr_103_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4)]
def instr_103_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240), ("body:2", "Workman's Compensation Act, 1923", 962), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:14", "ACT-XII-1966", 226), ("body:15A", "ACT-XXXIV-2017", 784), ("body:21", "ACT-II-1969", 247), ("body:23B", "ACT-LXX-1973", 805)]
def instr_103_defRefs : List (String × String × Nat) :=
  []
def instr_103 : Instr :=
  { code := "ACT-LXXI-1973",
    title := "Civil Servants Act, 1973",
    year := 1973,
    sections := instr_103_sections,
    defs := instr_103_defs,
    internalRefs := instr_103_internalRefs,
    externalRefs := instr_103_externalRefs,
    defRefs := instr_103_defRefs }
theorem instr_103_internal : internalFaults instr_103 = [] := by decide +kernel
theorem instr_103_omitted : omittedRefFaults instr_103 = [] := by decide +kernel
theorem instr_103_external : externalFaults statuteIndex instr_103 = [("body:2", "Workman's Compensation Act, 1923"), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010"), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010"), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010")] := by decide +kernel
theorem instr_103_defrefs : defRefFaults instr_103 = [] := by decide +kernel

-- ACT-XXI-1965: Civil Services (Qualification for appointment as High Court Judge) Act, 1965
def instr_104_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_104_defs : List String :=
  []
def instr_104_internalRefs : List (String × String × Nat) :=
  []
def instr_104_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_104_defRefs : List (String × String × Nat) :=
  []
def instr_104 : Instr :=
  { code := "ACT-XXI-1965",
    title := "Civil Services (Qualification for appointment as High Court Judge) Act, 1965",
    year := 1965,
    sections := instr_104_sections,
    defs := instr_104_defs,
    internalRefs := instr_104_internalRefs,
    externalRefs := instr_104_externalRefs,
    defRefs := instr_104_defRefs }
theorem instr_104_internal : internalFaults instr_104 = [] := by decide +kernel
theorem instr_104_omitted : omittedRefFaults instr_104 = [] := by decide +kernel
theorem instr_104_external : externalFaults statuteIndex instr_104 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_104_defrefs : defRefFaults instr_104 = [] := by decide +kernel

-- ORD-L-1959: Claims for Maintenance (Recovery Abroad) Ordinance, 1959
def instr_105_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Contracting Party", "def:Convention"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] }]
def instr_105_defs : List String :=
  ["Contracting Party", "Convention"]
def instr_105_internalRefs : List (String × String × Nat) :=
  []
def instr_105_externalRefs : List (String × String × Nat) :=
  []
def instr_105_defRefs : List (String × String × Nat) :=
  []
def instr_105 : Instr :=
  { code := "ORD-L-1959",
    title := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959",
    year := 1959,
    sections := instr_105_sections,
    defs := instr_105_defs,
    internalRefs := instr_105_internalRefs,
    externalRefs := instr_105_externalRefs,
    defRefs := instr_105_defRefs }
theorem instr_105_internal : internalFaults instr_105 = [] := by decide +kernel
theorem instr_105_omitted : omittedRefFaults instr_105 = [] := by decide +kernel
theorem instr_105_external : externalFaults statuteIndex instr_105 = [] := by decide +kernel
theorem instr_105_defrefs : defRefFaults instr_105 = [] := by decide +kernel

-- ACT-II-1912: Co-operative Societies Act, 1912
def instr_106_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:committee"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := true, subs := [] }]
def instr_106_defs : List String :=
  ["committee"]
def instr_106_internalRefs : List (String × String × Nat) :=
  [("body:8", "6", 5), ("body:21", "20", 19), ("body:31", "29", 28), ("body:31", "30", 29), ("body:37", "35", 34), ("body:37", "36", 35), ("body:38", "37", 36), ("body:39", "35", 34), ("body:39", "36", 35), ("body:41", "39", 38), ("body:41", "40", 39), ("body:42", "39", 38), ("body:42", "40", 39), ("body:43", "5", 4), ("body:43", "39", 38), ("body:43", "42", 41), ("body:44", "37", 36)]
def instr_106_externalRefs : List (String × String × Nat) :=
  [("body:21", "ACT-V-1920", 737), ("body:27", "ACT-XVI-1908", 770), ("body:32", "ACT-II-1882", 882), ("body:34", "ACT-VI-1890", 85), ("body:42", "ACT-V-1908", 108), ("body:48", "Indian Companies Act, 1882", 962), ("body:48", "Companies Act, 1913", 962), ("body:49", "Co-operative Credit Societies Act, 1904", 962)]
def instr_106_defRefs : List (String × String × Nat) :=
  []
def instr_106 : Instr :=
  { code := "ACT-II-1912",
    title := "Co-operative Societies Act, 1912",
    year := 1912,
    sections := instr_106_sections,
    defs := instr_106_defs,
    internalRefs := instr_106_internalRefs,
    externalRefs := instr_106_externalRefs,
    defRefs := instr_106_defRefs }
theorem instr_106_internal : internalFaults instr_106 = [] := by decide +kernel
theorem instr_106_omitted : omittedRefFaults instr_106 = [] := by decide +kernel
theorem instr_106_external : externalFaults statuteIndex instr_106 = [("body:48", "Indian Companies Act, 1882"), ("body:48", "Companies Act, 1913"), ("body:49", "Co-operative Credit Societies Act, 1904")] := by decide +kernel
theorem instr_106_defrefs : defRefFaults instr_106 = [] := by decide +kernel

-- ORD-XXXIX-1960: Coal Mines (Fixation of Rates of Wages) Ordinance, 1960
def instr_107_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "def:coal mine", "def:owner"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_107_defs : List String :=
  ["coal mine", "owner"]
def instr_107_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_107_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 678), ("body:3", "ACT-VIII-1967", 228), ("body:6", "ACT-IV-1936", 678), ("body:6", "ORD-VI-1968", 336), ("body:6", "Industrial Relations Ordinance, 1969", 962)]
def instr_107_defRefs : List (String × String × Nat) :=
  []
def instr_107 : Instr :=
  { code := "ORD-XXXIX-1960",
    title := "Coal Mines (Fixation of Rates of Wages) Ordinance, 1960",
    year := 1960,
    sections := instr_107_sections,
    defs := instr_107_defs,
    internalRefs := instr_107_internalRefs,
    externalRefs := instr_107_externalRefs,
    defRefs := instr_107_defRefs }
theorem instr_107_internal : internalFaults instr_107 = [] := by decide +kernel
theorem instr_107_omitted : omittedRefFaults instr_107 = [] := by decide +kernel
theorem instr_107_external : externalFaults statuteIndex instr_107 = [("body:6", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_107_defrefs : defRefFaults instr_107 = [] := by decide +kernel

-- ACT-X-1944: Coconut Committee Act, 1944
def instr_108_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(d)", "def:Collector", "def:mill", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov"] },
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
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "18A", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_108_defs : List String :=
  ["Collector", "mill", "prescribed"]
def instr_108_internalRefs : List (String × String × Nat) :=
  [("body:11", "10", 9), ("body:11", "3", 2), ("body:11", "10", 9), ("body:12", "11", 10), ("body:12", "11", 10), ("body:18A", "18", 17), ("body:20", "18", 17)]
def instr_108_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240)]
def instr_108_defRefs : List (String × String × Nat) :=
  []
def instr_108 : Instr :=
  { code := "ACT-X-1944",
    title := "Coconut Committee Act, 1944",
    year := 1944,
    sections := instr_108_sections,
    defs := instr_108_defs,
    internalRefs := instr_108_internalRefs,
    externalRefs := instr_108_externalRefs,
    defRefs := instr_108_defRefs }
theorem instr_108_internal : internalFaults instr_108 = [] := by decide +kernel
theorem instr_108_omitted : omittedRefFaults instr_108 = [] := by decide +kernel
theorem instr_108_external : externalFaults statuteIndex instr_108 = [] := by decide +kernel
theorem instr_108_defrefs : defRefFaults instr_108 = [] := by decide +kernel

end PkLaw.Gen
