-- shard-weight: 85400 heavy=false
-- Generated shard pk-acts-05 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XII-1925, ORD-XXXI-1977, ACT-XX-1926, ORD-LXIV-2002, ACT-III-1923, ACT-XIII-2015, ACT-VII-1870, ACT-XLVI-2021, ACT-XI-2015, ACT-XVII-1976, ACT-XIV-1908, ACT-IV-1969, ACT-X-1938, ACT-XVIII-1992, ACT-VI-2026, ACT-XXII-2026, ACT-V-1953, ACT-V-2013, ACT-XXVIII-2023, ACT-XLIII-1975, ORD-LVI-2002, ACT-XII-2013, ORD-IV-2026, ORD-XIX-1969, ACT-XLVII-2026, ACT-XXIII-2010, ACT-XVII-1879, ACT-XXXIV-1974, ACT-XXXVII-2016, ACT-LXXXIII-1975, ACT-V-1917, ORD-XXVI-1979, ACT-XIII-1949, ACT-I-2025, ACT-XIX-2025, ACT-XXI-1948, ACT-IX-1972, ACT-XXIX-1957, ACT-II-1963, ORD-XL-1981, ACT-XXV-1972, ACT-VIII-1939, ORD-LIV-1962, ACT-IV-1869, ACT-XIX-1934, ACT-IX-1974, ACT-X-2026, ACT-XX-1966, ACT-V-1910, ACT-XLIII-1976, ACT-XIX-1876, ACT-XXI-2012, ACT-XXXI-1976, ACT-XVII-1957, ACT-XXIV-2022, ACT-V-2011, ACT-V-1882, ORD-XXIII-1981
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

-- ACT-XII-1925: Cotton Ginning and Pressing Factories Act, 1925
def instr_140_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:bale", "def:cotton", "def:cotton ginning factory", "def:cotton pressing factory", "def:cotton waste", "def:occupier", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_140_defs : List String :=
  ["bale", "cotton", "cotton ginning factory", "cotton pressing factory", "cotton waste", "occupier", "prescribed"]
def instr_140_internalRefs : List (String × String × Nat) :=
  [("body:5A", "5", 4), ("body:5A", "5", 4), ("body:5A", "5", 4), ("body:7", "3", 2), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "3", 2), ("body:7", "3", 2), ("body:8", "3", 2), ("body:8", "3", 2), ("body:13", "5", 4), ("body:13", "5A", 5), ("body:13", "7", 7), ("body:13", "8", 8), ("body:13", "9", 9), ("body:13", "9", 9), ("body:14", "4", 3), ("body:14", "4", 3)]
def instr_140_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Factories Act, 1911", 962), ("body:2", "Cotton Cess (Amendment) Act, 1948", 962), ("body:14", "Evidence Act, 1872", 962)]
def instr_140_defRefs : List (String × String × Nat) :=
  []
def instr_140 : Instr :=
  { code := "ACT-XII-1925",
    title := "Cotton Ginning and Pressing Factories Act, 1925",
    year := 1925,
    sections := instr_140_sections,
    defs := instr_140_defs,
    internalRefs := instr_140_internalRefs,
    externalRefs := instr_140_externalRefs,
    defRefs := instr_140_defRefs }
theorem instr_140_internal : internalFaults instr_140 = [] := by decide +kernel
theorem instr_140_omitted : omittedRefFaults instr_140 = [] := by decide +kernel
theorem instr_140_external : externalFaults statuteIndex instr_140 = [("body:2", "Indian Factories Act, 1911"), ("body:2", "Cotton Cess (Amendment) Act, 1948"), ("body:14", "Evidence Act, 1872")] := by decide +kernel
theorem instr_140_defrefs : defRefFaults instr_140 = [] := by decide +kernel

-- ORD-XXXI-1977: Cotton Ginning Control and Development (Repeal) Ordinance, 1977
def instr_141_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "cl:(b)", "cl:(c)", "def:Present Value", "def:repealed Act"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_141_defs : List String :=
  ["Present Value", "repealed Act"]
def instr_141_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "7", 6), ("body:8", "3", 2), ("body:11", "5", 4)]
def instr_141_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cotton Ginning Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 431), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:14", "Cotton Ginning Control and Development Act, 1976", 962)]
def instr_141_defRefs : List (String × String × Nat) :=
  []
def instr_141 : Instr :=
  { code := "ORD-XXXI-1977",
    title := "Cotton Ginning Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_141_sections,
    defs := instr_141_defs,
    internalRefs := instr_141_internalRefs,
    externalRefs := instr_141_externalRefs,
    defRefs := instr_141_defRefs }
theorem instr_141_internal : internalFaults instr_141 = [] := by decide +kernel
theorem instr_141_omitted : omittedRefFaults instr_141 = [] := by decide +kernel
theorem instr_141_external : externalFaults statuteIndex instr_141 = [("body:2", "Cotton Ginning Control and Development Act, 1976"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:14", "Cotton Ginning Control and Development Act, 1976")] := by decide +kernel
theorem instr_141_defrefs : defRefFaults instr_141 = [] := by decide +kernel

-- ACT-XX-1926: Cotton Industry (Statistics) Act, 1926
def instr_142_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:goods", "def:yarn", "def:mill", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_142_defs : List String :=
  ["goods", "yarn", "mill", "prescribed"]
def instr_142_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:7", "3", 2), ("body:7", "3", 2)]
def instr_142_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XLV-1860", 652)]
def instr_142_defRefs : List (String × String × Nat) :=
  []
def instr_142 : Instr :=
  { code := "ACT-XX-1926",
    title := "Cotton Industry (Statistics) Act, 1926",
    year := 1926,
    sections := instr_142_sections,
    defs := instr_142_defs,
    internalRefs := instr_142_internalRefs,
    externalRefs := instr_142_externalRefs,
    defRefs := instr_142_defRefs }
theorem instr_142_internal : internalFaults instr_142 = [] := by decide +kernel
theorem instr_142_omitted : omittedRefFaults instr_142 = [] := by decide +kernel
theorem instr_142_external : externalFaults statuteIndex instr_142 = [] := by decide +kernel
theorem instr_142_defrefs : defRefFaults instr_142 = [] := by decide +kernel

-- ORD-LXIV-2002: Cotton Standardization Ordinance, 2002
def instr_143_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:arbitration", "def:bale", "def:Board", "def:Chairman", "def:Classer", "def:cotton", "def:contamination", "def:cotton standards", "def:Fund", "def:ginner", "def:grade", "def:Inspector", "def:Institute", "def:member", "def:prescribed", "def:private inspection company"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_143_defs : List String :=
  ["arbitration", "bale", "Board", "Chairman", "Classer", "cotton", "contamination", "cotton standards", "Fund", "ginner", "grade", "Inspector", "Institute", "member", "prescribed", "private inspection company"]
def instr_143_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "16", 15), ("body:2", "3", 2), ("body:14", "13", 12), ("body:16", "15", 14)]
def instr_143_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provincial Cotton Control Ordinance, 1966", 962), ("body:10", "ACT-XLV-1860", 652), ("body:17", "ACT-IX-1914", 436)]
def instr_143_defRefs : List (String × String × Nat) :=
  []
def instr_143 : Instr :=
  { code := "ORD-LXIV-2002",
    title := "Cotton Standardization Ordinance, 2002",
    year := 2002,
    sections := instr_143_sections,
    defs := instr_143_defs,
    internalRefs := instr_143_internalRefs,
    externalRefs := instr_143_externalRefs,
    defRefs := instr_143_defRefs }
theorem instr_143_internal : internalFaults instr_143 = [] := by decide +kernel
theorem instr_143_omitted : omittedRefFaults instr_143 = [] := by decide +kernel
theorem instr_143_external : externalFaults statuteIndex instr_143 = [("body:2", "Provincial Cotton Control Ordinance, 1966")] := by decide +kernel
theorem instr_143_defrefs : defRefFaults instr_143 = [] := by decide +kernel

-- ACT-III-1923: Cotton Transport Act, 1923
def instr_144_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:cotton", "def:cotton waste", "def:licence", "def:notified station", "def:prescribed", "def:protected area", "def:appropriate Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_144_defs : List String :=
  ["cotton", "cotton waste", "licence", "notified station", "prescribed", "protected area", "appropriate Government"]
def instr_144_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "3", 2), ("body:5", "4", 3), ("body:6", "5", 4), ("body:7", "3", 2), ("body:8", "3", 2), ("body:8", "7", 6)]
def instr_144_externalRefs : List (String × String × Nat) :=
  [("body:2", "Evidence Act, 1872", 962), ("body:4", "ACT-IX-1890", 762), ("body:5", "ACT-IX-1890", 762)]
def instr_144_defRefs : List (String × String × Nat) :=
  []
def instr_144 : Instr :=
  { code := "ACT-III-1923",
    title := "Cotton Transport Act, 1923",
    year := 1923,
    sections := instr_144_sections,
    defs := instr_144_defs,
    internalRefs := instr_144_internalRefs,
    externalRefs := instr_144_externalRefs,
    defRefs := instr_144_defRefs }
theorem instr_144_internal : internalFaults instr_144 = [] := by decide +kernel
theorem instr_144_omitted : omittedRefFaults instr_144 = [] := by decide +kernel
theorem instr_144_external : externalFaults statuteIndex instr_144 = [("body:2", "Evidence Act, 1872")] := by decide +kernel
theorem instr_144_defrefs : defRefFaults instr_144 = [] := by decide +kernel

-- ACT-XIII-2015: Countervailing Duties Act, 2015
def instr_145_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:Agreement on Subsidies", "def:Appellate Tribunal", "def:Application", "def:Commission", "def:country", "def:countervailing measures", "def:definitive countervailing duty", "def:domestic industry", "def:Exporting country", "def:government", "def:injury", "def:interested party", "def:investigated product", "def:investigation", "def:like product", "def:prescribed", "def:provisional countervailing duty", "def:public notice", "def:Schedule", "def:subsidy", "def:WTO"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "expl", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "expl", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(4)", "ss:(3)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] }]
def instr_145_defs : List String :=
  ["Agreement on Subsidies", "Appellate Tribunal", "Application", "Commission", "country", "countervailing measures", "definitive countervailing duty", "domestic industry", "Exporting country", "government", "injury", "interested party", "investigated product", "investigation", "like product", "prescribed", "provisional countervailing duty", "public notice", "Schedule", "subsidy", "WTO"]
def instr_145_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "16", 15), ("body:2", "14", 13), ("body:2", "17", 16), ("body:2", "13", 12), ("body:2", "4", 3), ("body:3", "4", 3), ("body:3", "5", 4), ("body:6", "5", 4), ("body:8", "7", 6), ("body:9", "15", 14), ("body:10", "2", 1), ("body:10", "14", 13), ("body:10", "14", 13), ("body:10", "9", 8), ("body:11", "9", 8), ("body:11", "9", 8), ("body:11", "5", 4), ("body:11", "6", 5), ("body:11", "4", 3), ("body:11", "11", 10), ("body:11", "15", 14), ("body:11", "12", 11), ("body:11", "29", 28), ("body:12", "7", 6), ("body:12", "11", 10), ("body:12", "11", 10), ("body:12", "42", 50), ("body:12", "11", 10), ("body:12", "29", 28), ("body:12", "28", 27), ("body:12", "14", 13), ("body:12", "16", 15), ("body:13", "11", 10), ("body:13", "11", 10), ("body:14", "30", 29), ("body:14", "19", 18), ("body:14", "20", 19), ("body:14", "21", 20), ("body:14", "23", 22), ("body:15", "11", 10), ("body:15", "11", 10), ("body:16", "14", 13), ("body:16", "27", 26), ("body:16", "27", 26), ("body:16", "28", 27), ("body:16", "27", 26), ("body:17", "13", 12), ("body:17", "16", 15), ("body:20", "9", 8), ("body:22", "19", 18), ("body:23", "11", 10), ("body:23", "12", 11), ("body:23", "19", 18), ("body:23", "20", 19), ("body:23", "21", 20), ("body:23", "19", 18), ("body:23", "20", 19), ("body:23", "21", 20), ("body:23", "20", 19), ("body:23", "19", 18), ("body:23", "19", 18), ("body:23", "19", 18), ("body:23", "22", 21), ("body:23", "7", 6), ("body:23", "8", 7), ("body:23", "27", 26), ("body:24", "16", 15), ("body:25", "29", 28), ("body:27", "28", 27), ("body:29", "33", 33), ("body:30", "29", 28), ("body:32", "11", 10), ("body:32", "13", 12), ("body:32", "15", 14), ("body:32", "22", 21), ("body:36", "29", 28), ("body:36", "32", 31), ("body:37", "32", 31), ("sch2:4", "26", 25), ("sch3:2", "26", 25)]
def instr_145_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-IV-1969", 150), ("body:25", "ACT-IV-1969", 150), ("body:25", "ACT-IV-1969", 150)]
def instr_145_defRefs : List (String × String × Nat) :=
  []
def instr_145 : Instr :=
  { code := "ACT-XIII-2015",
    title := "Countervailing Duties Act, 2015",
    year := 2015,
    sections := instr_145_sections,
    defs := instr_145_defs,
    internalRefs := instr_145_internalRefs,
    externalRefs := instr_145_externalRefs,
    defRefs := instr_145_defRefs }
theorem instr_145_internal : internalFaults instr_145 = [("body:12", "42")] := by decide +kernel
theorem instr_145_omitted : omittedRefFaults instr_145 = [] := by decide +kernel
theorem instr_145_external : externalFaults statuteIndex instr_145 = [] := by decide +kernel
theorem instr_145_defrefs : defRefFaults instr_145 = [] := by decide +kernel

-- ACT-VII-1870: Court-Fees Act, 1870
def instr_146_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "1A", omitted := false, subs := ["def:the Appropriate Government"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl", "prov", "cl:(cc)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "19B", omitted := false, subs := [] },
   { ctx := "body", label := "19C", omitted := false, subs := [] },
   { ctx := "body", label := "19D", omitted := false, subs := [] },
   { ctx := "body", label := "19E", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19F", omitted := false, subs := [] },
   { ctx := "body", label := "19G", omitted := false, subs := [] },
   { ctx := "body", label := "19H", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "19I", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19J", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19K", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "35A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := true, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "12A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "13A", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := true, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch2", label := "1A", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := true, subs := [] },
   { ctx := "sch2", label := "9", omitted := true, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(c)", "cl:(a)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["cl:(aa)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch2", label := "15", omitted := true, subs := [] },
   { ctx := "sch2", label := "16", omitted := true, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] }]
def instr_146_defs : List String :=
  ["the Appropriate Government"]
def instr_146_internalRefs : List (String × String × Nat) :=
  [("body:9", "7", 7), ("body:12", "10", 10), ("body:19F", "19E", 24), ("body:19H", "19E", 24), ("body:19I", "19H", 27), ("body:19J", "19H", 27), ("body:19J", "19G", 26), ("body:19J", "19E", 24), ("body:19J", "19E", 24), ("body:19K", "6", 6), ("body:19K", "28", 39), ("body:19K", "6", 6), ("body:19K", "28", 39), ("body:25", "3", 3), ("body:27", "3", 3), ("body:33", "4", 4), ("body:33", "6", 6)]
def instr_146_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-V-1908", 108), ("body:17", "ACT-V-1908", 108), ("body:18", "ACT-V-1898", 109), ("body:19", "ACT-XLV-1860", 652), ("body:19", "ACT-XV-1872", 94), ("body:19H", "ACT-XXXIX-1925", 838), ("body:35A", "Court-fees (Amendment) Ordinance, 1962", 962), ("sch1:2", "Relief Act, 1877", 962), ("sch1:8", "ACT-II-1899", 829), ("sch1:11", "ACT-XXXIX-1925", 838), ("sch1:12", "ACT-XXXIX-1925", 838), ("sch1:12A", "ACT-XXXIX-1925", 838), ("sch1:13", "Punjab Tenancy Act, 1887", 962), ("sch2:1", "ACT-V-1898", 109), ("sch2:4", "Mukhtiarkars Courts Act, 1906", 962), ("sch2:6", "ACT-V-1898", 109), ("sch2:6", "ACT-V-1908", 108), ("sch2:11", "ACT-IV-1969", 150), ("sch2:11", "ACT-I-1944", 79), ("sch2:18", "ACT-V-1908", 108), ("sch2:19", "ACT-V-1908", 108), ("sch2:20", "ACT-IV-1869", 182), ("sch2:21", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_146_defRefs : List (String × String × Nat) :=
  []
def instr_146 : Instr :=
  { code := "ACT-VII-1870",
    title := "Court-Fees Act, 1870",
    year := 1870,
    sections := instr_146_sections,
    defs := instr_146_defs,
    internalRefs := instr_146_internalRefs,
    externalRefs := instr_146_externalRefs,
    defRefs := instr_146_defRefs }
theorem instr_146_internal : internalFaults instr_146 = [] := by decide +kernel
theorem instr_146_omitted : omittedRefFaults instr_146 = [] := by decide +kernel
theorem instr_146_external : externalFaults statuteIndex instr_146 = [("body:35A", "Court-fees (Amendment) Ordinance, 1962"), ("sch1:2", "Relief Act, 1877"), ("sch1:13", "Punjab Tenancy Act, 1887"), ("sch2:4", "Mukhtiarkars Courts Act, 1906"), ("sch2:21", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_146_defrefs : defRefFaults instr_146 = [] := by decide +kernel

-- ACT-XLVI-2021: COVID-19 (Prevention of Hoarding), 2021
def instr_147_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:dealer", "def:Government", "def:hoarding", "def:maximum quantity", "def:officer", "def:prescribed", "def:scheduled article"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_147_defs : List String :=
  ["dealer", "Government", "hoarding", "maximum quantity", "officer", "prescribed", "scheduled article"]
def instr_147_internalRefs : List (String × String × Nat) :=
  [("body:7", "4", 3), ("body:7", "3", 2), ("body:7", "3", 2), ("body:14", "11", 10)]
def instr_147_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:8", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109)]
def instr_147_defRefs : List (String × String × Nat) :=
  []
def instr_147 : Instr :=
  { code := "ACT-XLVI-2021",
    title := "COVID-19 (Prevention of Hoarding), 2021",
    year := 2021,
    sections := instr_147_sections,
    defs := instr_147_defs,
    internalRefs := instr_147_internalRefs,
    externalRefs := instr_147_externalRefs,
    defRefs := instr_147_defRefs }
theorem instr_147_internal : internalFaults instr_147 = [] := by decide +kernel
theorem instr_147_omitted : omittedRefFaults instr_147 = [] := by decide +kernel
theorem instr_147_external : externalFaults statuteIndex instr_147 = [] := by decide +kernel
theorem instr_147_defrefs : defRefFaults instr_147 = [] := by decide +kernel

-- ACT-XI-2015: Credit Bureaus Act, 2015
def instr_148_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(2)", "def:adverse action", "def:banking", "def:banking company", "def:banking policy", "def:companies Ordinance", "def:company", "def:court", "def:credit bureau", "def:credit information", "def:credit information furnisher", "def:credit information report", "def:credit institution", "def:credit scoring", "def:debtor", "def:default", "def:licence", "def:person", "def:prescribed", "def:regulations", "def:rules", "def:Schedule", "def:user"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)", "cl:(d)", "expl", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] }]
def instr_148_defs : List String :=
  ["adverse action", "banking", "banking company", "banking policy", "companies Ordinance", "company", "court", "credit bureau", "credit information", "credit information furnisher", "credit information report", "credit institution", "credit scoring", "debtor", "default", "licence", "person", "prescribed", "regulations", "rules", "Schedule", "user"]
def instr_148_internalRefs : List (String × String × Nat) :=
  [("body:17", "24", 23)]
def instr_148_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:2", "ORD-LVII-1962", 49), ("body:3", "Companies Ordinance, 1984", 962), ("body:3", "ORD-LVII-1962", 49), ("body:13", "ORD-X-1961", 87)]
def instr_148_defRefs : List (String × String × Nat) :=
  []
def instr_148 : Instr :=
  { code := "ACT-XI-2015",
    title := "Credit Bureaus Act, 2015",
    year := 2015,
    sections := instr_148_sections,
    defs := instr_148_defs,
    internalRefs := instr_148_internalRefs,
    externalRefs := instr_148_externalRefs,
    defRefs := instr_148_defRefs }
theorem instr_148_internal : internalFaults instr_148 = [] := by decide +kernel
theorem instr_148_omitted : omittedRefFaults instr_148 = [] := by decide +kernel
theorem instr_148_external : externalFaults statuteIndex instr_148 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_148_defrefs : defRefFaults instr_148 = [] := by decide +kernel

-- ACT-XVII-1976: Criminal Law Amendment (Special Court) Act, 1976
def instr_149_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Code", "def:Special Court"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "cl:(cc)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := true, subs := [] }]
def instr_149_defs : List String :=
  ["Code", "Special Court"]
def instr_149_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:4", "3", 2), ("body:6", "5", 4), ("body:6", "5", 4)]
def instr_149_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-LXVIII-1973", 310), ("body:10", "Suppression of Terrorist Activities (Special Court) Ordinance, 1974", 962), ("body:10", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:10", "Political Parties Act, 1962", 962), ("body:10", "Evidence Act, 1872", 962), ("body:13", "Evidence Act, 1872", 962)]
def instr_149_defRefs : List (String × String × Nat) :=
  []
def instr_149 : Instr :=
  { code := "ACT-XVII-1976",
    title := "Criminal Law Amendment (Special Court) Act, 1976",
    year := 1976,
    sections := instr_149_sections,
    defs := instr_149_defs,
    internalRefs := instr_149_internalRefs,
    externalRefs := instr_149_externalRefs,
    defRefs := instr_149_defRefs }
theorem instr_149_internal : internalFaults instr_149 = [] := by decide +kernel
theorem instr_149_omitted : omittedRefFaults instr_149 = [] := by decide +kernel
theorem instr_149_external : externalFaults statuteIndex instr_149 = [("body:10", "Suppression of Terrorist Activities (Special Court) Ordinance, 1974"), ("body:10", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:10", "Political Parties Act, 1962"), ("body:10", "Evidence Act, 1872"), ("body:13", "Evidence Act, 1872")] := by decide +kernel
theorem instr_149_defrefs : defRefFaults instr_149 = [] := by decide +kernel

-- ACT-XIV-1908: Criminal Law Amendment Act, 1908
def instr_150_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "def:association", "def:unlawful association"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17A", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "17B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "17C", omitted := false, subs := [] },
   { ctx := "body", label := "17D", omitted := false, subs := [] },
   { ctx := "body", label := "17E", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "17F", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_150_defs : List String :=
  ["association", "unlawful association"]
def instr_150_internalRefs : List (String × String × Nat) :=
  [("body:17D", "17A", 4), ("body:17F", "17B", 5), ("body:17F", "17E", 8)]
def instr_150_externalRefs : List (String × String × Nat) :=
  [("body:1", "Repealing Act, 1922", 962), ("body:17", "ACT-V-1898", 109), ("body:17B", "ACT-V-1898", 109), ("body:17B", "ACT-V-1908", 108), ("body:17E", "ACT-V-1908", 108), ("body:17E", "ACT-V-1898", 109)]
def instr_150_defRefs : List (String × String × Nat) :=
  []
def instr_150 : Instr :=
  { code := "ACT-XIV-1908",
    title := "Criminal Law Amendment Act, 1908",
    year := 1908,
    sections := instr_150_sections,
    defs := instr_150_defs,
    internalRefs := instr_150_internalRefs,
    externalRefs := instr_150_externalRefs,
    defRefs := instr_150_defRefs }
theorem instr_150_internal : internalFaults instr_150 = [] := by decide +kernel
theorem instr_150_omitted : omittedRefFaults instr_150 = [] := by decide +kernel
theorem instr_150_external : externalFaults statuteIndex instr_150 = [("body:1", "Repealing Act, 1922")] := by decide +kernel
theorem instr_150_defrefs : defRefFaults instr_150 = [] := by decide +kernel

-- ACT-IV-1969: Customs Act, 1969 (Same as on the official website of FBR dated 30-06-2025)
def instr_151_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(ai)", "cl:(aa)", "cl:(aaa)", "cl:(b)", "cl:(bb)", "cl:(bba)", "cl:(bbb)", "cl:(bbc)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(eb)", "cl:(f)", "cl:(fa)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(ib)", "cl:(ic)", "cl:(j)", "cl:(jj)", "cl:(k)", "cl:(kk)", "cl:(kka)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(kkb)", "cl:(kkd)", "cl:(kkk)", "cl:(l)", "cl:(la)", "cl:(lb)", "cl:(m)", "cl:(n)", "cl:(na)", "cl:(o)", "cl:(oa)", "cl:(p)", "cl:(pa)", "cl:(pb)", "cl:(q)", "cl:(qa)", "cl:(qaa)", "cl:(qc)", "cl:(r)", "cl:(rr)", "cl:(rrr)", "cl:(s)", "cl:(ss)", "cl:(sss)", "cl:(ssss)", "cl:(sa)", "cl:(sb)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:adjudicating authority", "def:advance ruling", "def:agent", "def:appellate tribunal", "def:appropriate officer", "def:assessment", "def:audit", "def:baggage", "def:bordering and coastal areas", "def:Board", "def:carrier", "def:Cargo Tracking System", "def:coastal goods", "def:Collector", "def:controlled delivery", "def:conveyance", "def:customs-airport", "def:customs-area", "def:Customs Computerized System", "def:Customs controls", "def:customs-port", "def:customs-station", "def:documents", "def:e-bilty", "def:electronic duty drawback filing and payment system", "def:electronic assessment", "def:essential commodities", "def:export manifest", "def:goods", "def:goods declaration", "def:import manifest", "def:KIBOR", "def:nuclear material", "def:officer of customs", "def:other government agencies", "def:Pakistan customs-waters", "def:person", "def:Pakistan Single Window", "def:person-in-charge", "def:principal", "def:radioactive material", "def:Risk Management System", "def:Risk Management Committee", "def:rules", "def:seize", "def:Selectivity Criteria", "def:smuggle", "def:Special Judge", "def:Special Appellate Court", "def:surcharge", "def:trade controls", "def:un-authorized access", "def:warehouse", "def:warehousing station", "def:wharf", "def:default", "def:defaulter"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "3AA", omitted := false, subs := [] },
   { ctx := "body", label := "3AAA", omitted := false, subs := [] },
   { ctx := "body", label := "3B", omitted := false, subs := [] },
   { ctx := "body", label := "3BB", omitted := false, subs := [] },
   { ctx := "body", label := "3BBB", omitted := false, subs := [] },
   { ctx := "body", label := "3C", omitted := false, subs := [] },
   { ctx := "body", label := "3CC", omitted := false, subs := [] },
   { ctx := "body", label := "3CCA", omitted := false, subs := [] },
   { ctx := "body", label := "3CCB", omitted := false, subs := [] },
   { ctx := "body", label := "3CCC", omitted := false, subs := [] },
   { ctx := "body", label := "3CCD", omitted := false, subs := [] },
   { ctx := "body", label := "3CCE", omitted := false, subs := [] },
   { ctx := "body", label := "3D", omitted := false, subs := [] },
   { ctx := "body", label := "3DDD", omitted := false, subs := [] },
   { ctx := "body", label := "3E", omitted := false, subs := [] },
   { ctx := "body", label := "3F", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8A", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "18A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18C", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18D", omitted := false, subs := [] },
   { ctx := "body", label := "18E", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "19B", omitted := false, subs := [] },
   { ctx := "body", label := "19C", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(ab)", "cl:(b)", "cl:(c)", "prov", "cl:(d)"] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)"] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "scl:(iv)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(1)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "cl:(g)", "ss:(14)", "ss:(15)", "expl"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["prov", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25AA", omitted := false, subs := [] },
   { ctx := "body", label := "25B", omitted := true, subs := [] },
   { ctx := "body", label := "25C", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25D", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "26B", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "27A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "30A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "31A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "ss:(3A)", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "32A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "32B", omitted := false, subs := [] },
   { ctx := "body", label := "32C", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(3A)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "72A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(1)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "prov", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "79A", omitted := true, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "80A", omitted := true, subs := [] },
   { ctx := "body", label := "80B", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl"] },
   { ctx := "body", label := "81A", omitted := true, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "82A", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "83A", omitted := true, subs := [] },
   { ctx := "body", label := "83B", omitted := false, subs := [] },
   { ctx := "body", label := "83C", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(2)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["prov", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "105", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "116", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(2)", "expl"] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "129A", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov"] },
   { ctx := "body", label := "131A", omitted := true, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(2)", "ss:(4)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "141", omitted := false, subs := [] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "148", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "155A", omitted := false, subs := [] },
   { ctx := "body", label := "155B", omitted := false, subs := [] },
   { ctx := "body", label := "155C", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "155D", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "155E", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "155F", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "155G", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "155H", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "155I", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "155J", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "155K", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "155L", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "155M", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "155N", omitted := false, subs := [] },
   { ctx := "body", label := "155O", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "155P", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "155Q", omitted := false, subs := [] },
   { ctx := "body", label := "155R", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "156", omitted := false, subs := ["ss:(1)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "cl:(f)", "cl:(g)", "expl", "ss:(2)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "156A", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "157", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "160", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "163", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "164", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "165", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "170A", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "expl"] },
   { ctx := "body", label := "173", omitted := false, subs := ["ss:(3)"] },
   { ctx := "body", label := "174", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "178", omitted := false, subs := [] },
   { ctx := "body", label := "179", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "179A", omitted := true, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "181", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "182", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "183", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "184", omitted := false, subs := ["ss:(2)", "ss:(3)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "185A", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "185B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)"] },
   { ctx := "body", label := "185C", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "185E", omitted := false, subs := [] },
   { ctx := "body", label := "185F", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "185G", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "186", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "187", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "187A", omitted := false, subs := [] },
   { ctx := "body", label := "188", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "prov"] },
   { ctx := "body", label := "189", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "190", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := [] },
   { ctx := "body", label := "192", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "193", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "193A", omitted := false, subs := ["ss:(2)", "ss:(2A)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "194", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "194A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "194B", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "194C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(c)", "cl:(d)", "ss:(7)"] },
   { ctx := "body", label := "195", omitted := false, subs := ["ss:(1A)", "prov", "ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "body", label := "195A", omitted := true, subs := [] },
   { ctx := "body", label := "195B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "195C", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "196", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "196H", omitted := false, subs := [] },
   { ctx := "body", label := "196I", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "196J", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)", "def:Appointed day", "def:High Court", "def:Chairman"] },
   { ctx := "body", label := "197", omitted := false, subs := [] },
   { ctx := "body", label := "198", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "199", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "200", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "201", omitted := false, subs := ["ss:(1A)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "202", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "cl:(d)", "ss:(3A)", "ss:(3B)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "202A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "202B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "203", omitted := false, subs := [] },
   { ctx := "body", label := "203A", omitted := false, subs := [] },
   { ctx := "body", label := "204", omitted := false, subs := [] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := [] },
   { ctx := "body", label := "207", omitted := false, subs := [] },
   { ctx := "body", label := "208", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "209", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "210", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "211", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "211A", omitted := false, subs := [] },
   { ctx := "body", label := "212", omitted := false, subs := [] },
   { ctx := "body", label := "212A", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "212B", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "213", omitted := false, subs := [] },
   { ctx := "body", label := "214", omitted := false, subs := [] },
   { ctx := "body", label := "215", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "217", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "218", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "219", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "219A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "220", omitted := true, subs := [] },
   { ctx := "body", label := "221", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "221A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "222", omitted := false, subs := [] },
   { ctx := "body", label := "223", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "224", omitted := false, subs := [] },
   { ctx := "body", label := "225", omitted := false, subs := ["ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "226", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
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
   { ctx := "sch3", label := "14", omitted := false, subs := [] },
   { ctx := "sch3", label := "15", omitted := false, subs := [] },
   { ctx := "sch3", label := "16", omitted := false, subs := [] },
   { ctx := "sch3", label := "17", omitted := false, subs := [] },
   { ctx := "sch3", label := "18", omitted := false, subs := [] },
   { ctx := "sch3", label := "19", omitted := false, subs := [] },
   { ctx := "sch3", label := "20", omitted := false, subs := [] },
   { ctx := "sch3", label := "21", omitted := false, subs := [] },
   { ctx := "sch3", label := "22", omitted := false, subs := [] },
   { ctx := "sch3", label := "22A", omitted := false, subs := [] },
   { ctx := "sch3", label := "22B", omitted := false, subs := [] },
   { ctx := "sch3", label := "22C", omitted := false, subs := [] },
   { ctx := "sch3", label := "23", omitted := false, subs := [] },
   { ctx := "sch5", label := "1", omitted := false, subs := [] }]
def instr_151_defs : List String :=
  ["adjudicating authority", "advance ruling", "agent", "appellate tribunal", "appropriate officer", "assessment", "audit", "baggage", "bordering and coastal areas", "Board", "carrier", "Cargo Tracking System", "coastal goods", "Collector", "controlled delivery", "conveyance", "customs-airport", "customs-area", "Customs Computerized System", "Customs controls", "customs-port", "customs-station", "documents", "e-bilty", "electronic duty drawback filing and payment system", "electronic assessment", "essential commodities", "export manifest", "goods", "goods declaration", "import manifest", "KIBOR", "nuclear material", "officer of customs", "other government agencies", "Pakistan customs-waters", "person", "Pakistan Single Window", "person-in-charge", "principal", "radioactive material", "Risk Management System", "Risk Management Committee", "rules", "seize", "Selectivity Criteria", "smuggle", "Special Judge", "Special Appellate Court", "surcharge", "trade controls", "un-authorized access", "warehouse", "warehousing station", "wharf", "default", "defaulter", "Appointed day", "High Court", "Chairman"]
def instr_151_internalRefs_0 : List (String × String × Nat) :=
  [("body:2", "207", 299), ("body:2", "208", 300), ("body:2", "194", 274), ("body:2", "211", 303), ("body:2", "3", 2), ("body:2", "3", 2), ("body:2", "2", 1), ("body:2", "9", 25), ("body:2", "10", 26), ("body:2", "9", 25), ("body:2", "9", 25), ("body:2", "53", 93), ("body:2", "79", 120), ("body:2", "104", 153), ("body:2", "43", 83), ("body:2", "44", 84), ("body:2", "3", 2), ("body:2", "9", 25), ("body:2", "10", 26), ("body:2", "185", 257), ("body:2", "21A", 47), ("body:2", "83", 129), ("body:2", "86", 135), ("body:2", "98", 147), ("body:2", "202A", 292), ("body:2", "12", 28), ("body:2", "13", 30), ("body:2", "11", 27), ("body:2", "10", 26), ("body:2", "202", 291), ("body:4", "3", 2), ("body:6", "156", 225), ("body:6", "9", 25), ("body:15", "179", 250), ("body:17", "15", 33), ("body:17", "16", 34), ("body:17", "15", 33), ("body:17", "16", 34), ("body:18", "25", 52), ("body:18", "25A", 53), ("body:18", "25", 52), ("body:18", "25A", 53), ("body:21", "18", 36), ("body:21", "18A", 37), ("body:25", "18", 36), ("body:25", "131", 181), ("body:25A", "25", 52), ("body:25A", "25", 52), ("body:25A", "79", 120), ("body:25A", "131", 181), ("body:25AA", "219A", 315), ("body:25C", "25", 52), ("body:25C", "25A", 53), ("body:25D", "25A", 53), ("body:29", "88", 137), ("body:30", "79", 120), ("body:30", "104", 153), ("body:30", "104", 153), ("body:30", "104", 153), ("body:30A", "155A", 207), ("body:31", "131", 181), ("body:31A", "30", 65), ("body:31A", "18", 36), ("body:31A", "30", 65), ("body:31A", "30A", 66), ("body:31A", "31", 67), ("body:32", "81", 125), ("body:32B", "32", 69), ("body:32B", "32A", 70), ("body:33", "81", 125), ("body:35", "131", 181), ("body:36", "35", 75), ("body:45", "43", 83), ("body:45", "44", 84), ("body:46", "43", 83), ("body:46", "44", 84), ("body:49", "47", 87), ("body:53", "45", 85), ("body:53", "54", 94), ("body:55", "53", 93), ("body:55", "54", 94), ("body:55", "156", 225), ("body:55", "156", 225), ("body:57", "55", 95), ("body:57", "56", 96), ("body:57", "53", 93), ("body:57", "54", 94), ("body:59", "44", 84), ("body:59", "52", 92), ("body:59", "54", 94), ("body:64", "67", 107), ("body:66", "67", 107), ("body:66", "10", 26), ("body:67", "64", 104), ("body:67", "66", 106), ("body:67", "64", 104), ("body:67", "66", 106), ("body:74", "44", 84), ("body:74", "48", 88), ("body:77", "76", 117), ("body:78", "74", 115), ("body:78", "76", 117), ("body:78", "77", 118), ("body:78", "47", 87), ("body:78", "49", 89), ("body:78", "76", 117), ("body:78", "82", 127), ("body:80", "79", 120), ("body:81", "79", 120), ("body:81", "25A", 53), ("body:81", "25D", 57), ("body:82", "179", 250), ("body:82", "193", 272), ("body:82", "194", 274), ("body:82", "196", 282), ("body:82", "201", 290), ("body:82", "201", 290), ("body:83", "80", 122), ("body:86", "80", 122), ("body:86", "81", 125), ("body:86", "109", 158), ("body:87", "85", 134), ("body:87", "86", 135), ("body:89", "94", 143), ("body:96", "201", 290), ("body:99", "98", 147), ("body:100", "98", 147), ("body:101", "100", 149), ("body:104", "98", 147), ("body:105", "98", 147), ("body:106", "98", 147), ("body:108", "80", 122), ("body:108", "27", 61), ("body:109", "86", 135), ("body:111", "97", 146), ("body:111", "98", 147), ("body:111", "86", 135), ("body:111", "94", 143), ("body:111", "95", 144), ("body:111", "115", 164), ("body:111", "94", 143), ("body:112", "86", 135), ("body:112", "201", 290), ("body:114", "113", 162), ("body:115", "86", 135), ("body:116", "110", 159), ("body:119", "112", 161), ("body:121", "15", 33), ("body:123", "121", 170), ("body:123", "121", 170), ("body:127", "15", 33), ("body:130", "10", 26), ("body:130", "50", 90), ("body:133", "25", 52), ("body:136", "135", 186), ("body:138", "79", 120), ("body:139", "2", 1), ("body:140", "139", 190), ("body:142", "139", 190), ("body:143", "139", 190), ("body:145", "144", 195), ("body:149", "148", 199), ("body:150", "149", 200), ("body:152", "9", 25), ("body:154", "64", 104), ("body:154", "65", 105), ("body:154", "66", 106), ("body:154", "48", 88), ("body:154", "60", 100), ("body:154", "78", 119), ("body:155F", "155C", 209), ("body:155F", "155D", 210), ("body:155R", "29", 64), ("body:156", "9", 25), ("body:156", "9", 25), ("body:156", "9", 25), ("body:156", "10", 26), ("body:156", "9", 25), ("body:156", "9", 25), ("body:156", "14", 31), ("body:156", "28", 63), ("body:156", "32", 69), ("body:156", "32A", 70), ("body:156", "39", 79), ("body:156", "43", 83), ("body:156", "43", 83), ("body:156", "46", 86), ("body:156", "23", 50), ("body:156", "47", 87), ("body:156", "49", 89), ("body:156", "26", 58), ("body:156", "48", 88), ("body:156", "51", 91), ("body:156", "52", 92), ("body:156", "60", 100), ("body:156", "64", 104), ("body:156", "65", 105), ("body:156", "68", 108), ("body:156", "68", 108), ("body:156", "70", 110)]
def instr_151_internalRefs_1 : List (String × String × Nat) :=
  [("body:156", "38", 78), ("body:156", "72", 112), ("body:156", "92", 141), ("body:156", "94", 143), ("body:156", "56", 96), ("body:156", "127", 176), ("body:156", "129", 178), ("body:156", "129A", 179), ("body:156", "131", 181), ("body:156", "134", 185), ("body:156", "68", 108), ("body:156", "135", 186), ("body:156", "136", 187), ("body:156", "137", 188), ("body:156", "136", 187), ("body:156", "147", 198), ("body:156", "148", 199), ("body:156", "170", 240), ("body:156", "83", 129), ("body:156", "131", 181), ("body:156", "207", 299), ("body:156", "211", 303), ("body:156", "189", 268), ("body:156", "2", 1), ("body:156A", "217", 312), ("body:156A", "3", 2), ("body:156A", "3DDD", 17), ("body:159", "158", 228), ("body:159", "158", 228), ("body:160", "158", 228), ("body:163", "162", 232), ("body:167", "161", 231), ("body:168", "180", 252), ("body:168", "181", 253), ("body:169", "168", 238), ("body:169", "179", 250), ("body:169", "193", 272), ("body:169", "194A", 275), ("body:169", "201", 290), ("body:169", "201", 290), ("body:173", "172", 243), ("body:174", "83", 129), ("body:174", "131", 181), ("body:174", "9", 25), ("body:179", "2", 1), ("body:181", "15", 33), ("body:181", "16", 34), ("body:183", "14", 31), ("body:187A", "182", 254), ("body:193", "33", 73), ("body:193", "79", 120), ("body:193", "80", 122), ("body:193A", "32", 69), ("body:194", "219", 314), ("body:194A", "179", 250), ("body:194A", "193", 272), ("body:194A", "195", 278), ("body:194A", "25D", 57), ("body:194A", "181", 253), ("body:194B", "196", 282), ("body:194C", "181", 253), ("body:196I", "193", 272), ("body:196I", "195", 278), ("body:196I", "196", 282), ("body:196I", "181", 253), ("body:203A", "18D", 39), ("body:208", "207", 299), ("body:208", "207", 299), ("body:208", "155C", 209), ("body:209", "207", 299), ("body:209", "208", 300), ("body:209", "208", 300), ("body:209", "208", 300), ("sch3:9", "212", 305), ("sch3:10", "93", 142), ("sch3:10", "94", 143), ("sch3:13", "138", 189), ("sch3:20", "176", 247), ("sch3:22", "212", 305)]
def instr_151_internalRefs : List (String × String × Nat) :=
  instr_151_internalRefs_0 ++ (instr_151_internalRefs_1)
def instr_151_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 243), ("body:2", "ORD-III-2001", 647), ("body:2", "ACT-III-2021", 660), ("body:2", "ACT-III-2021", 660), ("body:2", "ORD-III-2001", 647), ("body:2", "ACT-III-2021", 660), ("body:2", "ACT-III-2021", 660), ("body:3A", "ACT-VII-2010", 27), ("body:15", "ACT-XLV-1860", 652), ("body:15", "ORD-XXXIV-1962", 128), ("body:15", "ORD-XLIX-2000", 769), ("body:15", "ORD-XLV-2000", 768), ("body:15", "ORD-LXI-2000", 676), ("body:15", "ORD-XIX-2001", 866), ("body:15", "ORD-XXXIV-1962", 128), ("body:15", "ORD-XLV-2000", 768), ("body:15", "ORD-LXI-2000", 676), ("body:15", "ORD-XXXIV-1962", 128), ("body:15", "Designs of Integrated Circuits Ordinance, 2000", 962), ("body:15", "ORD-LXI-2000", 676), ("body:15", "ORD-XIX-2001", 866), ("body:18A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:19", "Finance Act, 2015", 962), ("body:25", "ACT-V-1898", 109), ("body:156", "ACT-V-2010", 495), ("body:156", "ACT-V-2010", 495), ("body:156", "Window Act, 2021", 962), ("body:161", "ACT-V-1898", 109), ("body:161", "ACT-V-1898", 109), ("body:162", "ACT-V-1898", 109), ("body:163", "ACT-V-1898", 109), ("body:165", "ACT-V-1898", 109), ("body:166", "ACT-V-1908", 108), ("body:166", "ACT-XLV-1860", 652), ("body:172", "West Pakistan Press and Publication Ordinance, 1963", 962), ("body:172", "ACT-XLV-1860", 652), ("body:173", "ACT-V-1898", 109), ("body:179", "Finance Act, 2006", 962), ("body:184", "ACT-V-1898", 109), ("body:185A", "ACT-V-1898", 109), ("body:185B", "ACT-XXV-1997", 124), ("body:185B", "ACT-V-1898", 109), ("body:185C", "ACT-V-1898", 109), ("body:185C", "ACT-V-1898", 109), ("body:185C", "ACT-V-1898", 109), ("body:185F", "ACT-V-1898", 109), ("body:185G", "ACT-V-1898", 109), ("body:194", "Act or the Federal Public Service Commission Ordinance, 1977", 962), ("body:194", "Finance Act, 2024", 962), ("body:194C", "ACT-V-1908", 108), ("body:194C", "ACT-XLV-1860", 652), ("body:194C", "ACT-V-1898", 109), ("body:196", "ACT-V-1908", 108), ("body:196", "ACT-IX-1908", 431), ("body:202", "ACT-V-1908", 108), ("body:221", "ACT-X-1897", 287), ("body:221", "ACT-X-1897", 287), ("body:221A", "Finance Act, 2017", 962), ("body:221A", "Finance Act, 2018", 962), ("body:221A", "Finance Act, 2017", 962), ("body:221A", "Finance Act, 2018", 962)]
def instr_151_defRefs : List (String × String × Nat) :=
  []
def instr_151 : Instr :=
  { code := "ACT-IV-1969",
    title := "Customs Act, 1969 (Same as on the official website of FBR dated 30-06-2025)",
    year := 1969,
    sections := instr_151_sections,
    defs := instr_151_defs,
    internalRefs := instr_151_internalRefs,
    externalRefs := instr_151_externalRefs,
    defRefs := instr_151_defRefs }
def instr_151_internal_expected_0 : List (String × String) :=
  []
theorem instr_151_internal_0 : internalFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_internal_expected_0 := by decide +kernel
def instr_151_internal_expected_1 : List (String × String) :=
  []
theorem instr_151_internal_1 : internalFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_internal_expected_1 := by decide +kernel
theorem instr_151_internal : internalFaults instr_151 = instr_151_internal_expected_0 ++ (instr_151_internal_expected_1) :=
  ((splitInternal instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1) rfl rfl).trans
    (appEq instr_151_internal_0 instr_151_internal_1))
def instr_151_omitted_expected_0 : List (String × String) :=
  []
theorem instr_151_omitted_0 : omittedRefFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_0, [], []⟩ = instr_151_omitted_expected_0 := by decide +kernel
def instr_151_omitted_expected_1 : List (String × String) :=
  []
theorem instr_151_omitted_1 : omittedRefFaults ⟨"", "", 0, instr_151_sections, [], instr_151_internalRefs_1, [], []⟩ = instr_151_omitted_expected_1 := by decide +kernel
theorem instr_151_omitted : omittedRefFaults instr_151 = instr_151_omitted_expected_0 ++ (instr_151_omitted_expected_1) :=
  ((splitOmitted instr_151 instr_151_sections instr_151_internalRefs_0 (instr_151_internalRefs_1) rfl rfl).trans
    (appEq instr_151_omitted_0 instr_151_omitted_1))
theorem instr_151_external : externalFaults statuteIndex instr_151 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:15", "Designs of Integrated Circuits Ordinance, 2000"), ("body:19", "Finance Act, 2015"), ("body:156", "Window Act, 2021"), ("body:172", "West Pakistan Press and Publication Ordinance, 1963"), ("body:179", "Finance Act, 2006"), ("body:194", "Act or the Federal Public Service Commission Ordinance, 1977"), ("body:194", "Finance Act, 2024"), ("body:221A", "Finance Act, 2017"), ("body:221A", "Finance Act, 2018"), ("body:221A", "Finance Act, 2017"), ("body:221A", "Finance Act, 2018")] := by decide +kernel
theorem instr_151_defrefs : defRefFaults instr_151 = [] := by decide +kernel

-- ACT-X-1938: Cutchi Memons Act, 1938
def instr_152_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_152_defs : List String :=
  []
def instr_152_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_152_externalRefs : List (String × String × Nat) :=
  []
def instr_152_defRefs : List (String × String × Nat) :=
  []
def instr_152 : Instr :=
  { code := "ACT-X-1938",
    title := "Cutchi Memons Act, 1938",
    year := 1938,
    sections := instr_152_sections,
    defs := instr_152_defs,
    internalRefs := instr_152_internalRefs,
    externalRefs := instr_152_externalRefs,
    defRefs := instr_152_defRefs }
theorem instr_152_internal : internalFaults instr_152 = [] := by decide +kernel
theorem instr_152_omitted : omittedRefFaults instr_152 = [] := by decide +kernel
theorem instr_152_external : externalFaults statuteIndex instr_152 = [] := by decide +kernel
theorem instr_152_defrefs : defRefFaults instr_152 = [] := by decide +kernel

-- ACT-XVIII-1992: Cutting of Trees (Prohibition) Act, 1992
def instr_153_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:authorised officer", "def:field", "def:first zone", "def:second zone", "def:tree"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_153_defs : List String :=
  ["authorised officer", "field", "first zone", "second zone", "tree"]
def instr_153_internalRefs : List (String × String × Nat) :=
  [("body:8", "2", 1)]
def instr_153_externalRefs : List (String × String × Nat) :=
  [("body:11", "Cutting of Trees (Prohibition) Act, 1975", 962)]
def instr_153_defRefs : List (String × String × Nat) :=
  []
def instr_153 : Instr :=
  { code := "ACT-XVIII-1992",
    title := "Cutting of Trees (Prohibition) Act, 1992",
    year := 1992,
    sections := instr_153_sections,
    defs := instr_153_defs,
    internalRefs := instr_153_internalRefs,
    externalRefs := instr_153_externalRefs,
    defRefs := instr_153_defRefs }
theorem instr_153_internal : internalFaults instr_153 = [] := by decide +kernel
theorem instr_153_omitted : omittedRefFaults instr_153 = [] := by decide +kernel
theorem instr_153_external : externalFaults statuteIndex instr_153 = [("body:11", "Cutting of Trees (Prohibition) Act, 1975")] := by decide +kernel
theorem instr_153_defrefs : defRefFaults instr_153 = [] := by decide +kernel

-- ACT-VI-2026: Daanish Schools Authority Act, 2026
def instr_154_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:Administration", "def:Authority", "def:Chairperson", "def:destitute child", "def:Vice-Chairperson", "def:Daanish School", "def:Executive Committee", "def:Fund", "def:governing body", "def:Government", "def:member", "def:Managing Director", "def:prescribed", "def:rules", "def:regulations", "def:student", "def:teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_154_defs : List String :=
  ["Administration", "Authority", "Chairperson", "destitute child", "Vice-Chairperson", "Daanish School", "Executive Committee", "Fund", "governing body", "Government", "member", "Managing Director", "prescribed", "rules", "regulations", "student", "teacher"]
def instr_154_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "7", 6), ("body:2", "13", 12), ("body:2", "9", 8), ("body:2", "6", 5), ("body:20", "19", 18)]
def instr_154_externalRefs : List (String × String × Nat) :=
  [("body:14", "the Constitution", 962), ("body:14", "ORD-X-1961", 87), ("body:14", "ACT-V-2019-2", 743), ("body:16", "ACT-XLV-1860", 652)]
def instr_154_defRefs : List (String × String × Nat) :=
  []
def instr_154 : Instr :=
  { code := "ACT-VI-2026",
    title := "Daanish Schools Authority Act, 2026",
    year := 2026,
    sections := instr_154_sections,
    defs := instr_154_defs,
    internalRefs := instr_154_internalRefs,
    externalRefs := instr_154_externalRefs,
    defRefs := instr_154_defRefs }
theorem instr_154_internal : internalFaults instr_154 = [] := by decide +kernel
theorem instr_154_omitted : omittedRefFaults instr_154 = [] := by decide +kernel
theorem instr_154_external : externalFaults statuteIndex instr_154 = [("body:14", "the Constitution")] := by decide +kernel
theorem instr_154_defrefs : defRefFaults instr_154 = [] := by decide +kernel

-- ACT-XXII-2026: Daanish University Islamabad Act, 2026
def instr_155_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:Commission", "def:Constituent College", "def:Dean", "def:Department", "def:Director", "def:Emergency Committee", "def:Faculty", "def:Fund", "def:Government", "def:prescribed", "def:Pro-Rector", "def:Registrar", "def:Regulations", "def:Rector", "def:Review Panel", "def:Rules", "def:Search Committee", "def:Senate", "def:Schedule", "def:Statutes", "def:Teacher", "def:University"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "prov", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_155_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Commission", "Constituent College", "Dean", "Department", "Director", "Emergency Committee", "Faculty", "Fund", "Government", "prescribed", "Pro-Rector", "Registrar", "Regulations", "Rector", "Review Panel", "Rules", "Search Committee", "Senate", "Schedule", "Statutes", "Teacher", "University"]
def instr_155_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 23), ("body:2", "19", 18), ("body:2", "12", 11), ("body:2", "31", 30), ("body:2", "24", 23), ("body:28", "6", 5), ("body:44", "27", 26)]
def instr_155_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:20", "Punjab Trust Act, 2020", 962), ("body:33", "ORD-XXII-2002", 751), ("body:33", "Procurement Regulatory Authority Ordinance 2002", 962)]
def instr_155_defRefs : List (String × String × Nat) :=
  []
def instr_155 : Instr :=
  { code := "ACT-XXII-2026",
    title := "Daanish University Islamabad Act, 2026",
    year := 2026,
    sections := instr_155_sections,
    defs := instr_155_defs,
    internalRefs := instr_155_internalRefs,
    externalRefs := instr_155_externalRefs,
    defRefs := instr_155_defRefs }
theorem instr_155_internal : internalFaults instr_155 = [] := by decide +kernel
theorem instr_155_omitted : omittedRefFaults instr_155 = [] := by decide +kernel
theorem instr_155_external : externalFaults statuteIndex instr_155 = [("body:20", "Punjab Trust Act, 2020"), ("body:33", "Procurement Regulatory Authority Ordinance 2002")] := by decide +kernel
theorem instr_155_defrefs : defRefFaults instr_155 = [] := by decide +kernel

-- ACT-V-1953: Dangerous Cargoes Act, 1953
def instr_156_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "def:dangerous cargoes", "def:Fortress Commander"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_156_defs : List String :=
  ["dangerous cargoes", "Fortress Commander"]
def instr_156_internalRefs : List (String × String × Nat) :=
  []
def instr_156_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-1934", 682), ("body:11", "Evidence Act, 1872", 962)]
def instr_156_defRefs : List (String × String × Nat) :=
  []
def instr_156 : Instr :=
  { code := "ACT-V-1953",
    title := "Dangerous Cargoes Act, 1953",
    year := 1953,
    sections := instr_156_sections,
    defs := instr_156_defs,
    internalRefs := instr_156_internalRefs,
    externalRefs := instr_156_externalRefs,
    defRefs := instr_156_defRefs }
theorem instr_156_internal : internalFaults instr_156 = [] := by decide +kernel
theorem instr_156_omitted : omittedRefFaults instr_156 = [] := by decide +kernel
theorem instr_156_external : externalFaults statuteIndex instr_156 = [("body:11", "Evidence Act, 1872")] := by decide +kernel
theorem instr_156_defrefs : defRefFaults instr_156 = [] := by decide +kernel

-- ACT-V-2013: Dar-ul-Madina International University Islamabad Act, 2013
def instr_157_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Academic Council", "def:Affiliated institution", "def:Authority", "def:Board", "def:Board of trustees", "def:Chancellor", "def:College", "def:Commission", "def:Constituent college", "def:Controller", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:prescribed", "def:Professor emeritus", "def:Principal", "def:Registrar", "def:Selection committee", "def:Shariah Advisory Committee", "def:rules", "def:Trust", "def:teacher", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] }]
def instr_157_defs : List String :=
  ["Academic Council", "Affiliated institution", "Authority", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor emeritus", "Principal", "Registrar", "Selection committee", "Shariah Advisory Committee", "rules", "Trust", "teacher", "University", "University Teacher", "Vice-Chancellor"]
def instr_157_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 18), ("body:10", "19", 19), ("body:20", "25", 25), ("body:21", "27", 27), ("body:21", "28", 28), ("body:22", "25", 25), ("body:24", "25", 25), ("body:26", "19", 19), ("body:26", "22", 22), ("body:26", "24", 24), ("body:30", "6", 5)]
def instr_157_externalRefs : List (String × String × Nat) :=
  [("body:23", "ACT-II-1882", 882)]
def instr_157_defRefs : List (String × String × Nat) :=
  []
def instr_157 : Instr :=
  { code := "ACT-V-2013",
    title := "Dar-ul-Madina International University Islamabad Act, 2013",
    year := 2013,
    sections := instr_157_sections,
    defs := instr_157_defs,
    internalRefs := instr_157_internalRefs,
    externalRefs := instr_157_externalRefs,
    defRefs := instr_157_defRefs }
theorem instr_157_internal : internalFaults instr_157 = [] := by decide +kernel
theorem instr_157_omitted : omittedRefFaults instr_157 = [] := by decide +kernel
theorem instr_157_external : externalFaults statuteIndex instr_157 = [] := by decide +kernel
theorem instr_157_defrefs : defRefFaults instr_157 = [] := by decide +kernel

-- ACT-XXVIII-2023: Day Care Centres Act, 2023
def instr_158_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Code", "def:day care"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_158_defs : List String :=
  ["Code", "day care"]
def instr_158_internalRefs : List (String × String × Nat) :=
  []
def instr_158_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XXI-1860", 819)]
def instr_158_defRefs : List (String × String × Nat) :=
  []
def instr_158 : Instr :=
  { code := "ACT-XXVIII-2023",
    title := "Day Care Centres Act, 2023",
    year := 2023,
    sections := instr_158_sections,
    defs := instr_158_defs,
    internalRefs := instr_158_internalRefs,
    externalRefs := instr_158_externalRefs,
    defRefs := instr_158_defRefs }
theorem instr_158_internal : internalFaults instr_158 = [] := by decide +kernel
theorem instr_158_omitted : omittedRefFaults instr_158 = [] := by decide +kernel
theorem instr_158_external : externalFaults statuteIndex instr_158 = [] := by decide +kernel
theorem instr_158_defrefs : defRefFaults instr_158 = [] := by decide +kernel

-- ACT-XLIII-1975: Decorations Act, 1975
def instr_159_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "def:academic distinction", "def:decorations", "def:gallantry", "def:meritorious service in the Armed Forces"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(5A)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(7)"] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] },
   { ctx := "sch1", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] }]
def instr_159_defs : List String :=
  ["academic distinction", "decorations", "gallantry", "meritorious service in the Armed Forces"]
def instr_159_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:6", "5", 4)]
def instr_159_externalRefs : List (String × String × Nat) :=
  []
def instr_159_defRefs : List (String × String × Nat) :=
  []
def instr_159 : Instr :=
  { code := "ACT-XLIII-1975",
    title := "Decorations Act, 1975",
    year := 1975,
    sections := instr_159_sections,
    defs := instr_159_defs,
    internalRefs := instr_159_internalRefs,
    externalRefs := instr_159_externalRefs,
    defRefs := instr_159_defRefs }
theorem instr_159_internal : internalFaults instr_159 = [] := by decide +kernel
theorem instr_159_omitted : omittedRefFaults instr_159 = [] := by decide +kernel
theorem instr_159_external : externalFaults statuteIndex instr_159 = [] := by decide +kernel
theorem instr_159_defrefs : defRefFaults instr_159 = [] := by decide +kernel

-- ORD-LVI-2002: Defamation Ordinance, 2002
def instr_160_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)", "scl:(i)", "scl:(ii)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "def:broadcasting", "def:Court", "def:editor", "def:newspaper", "def:originator", "def:publication", "def:publisher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_160_defs : List String :=
  ["broadcasting", "Court", "editor", "newspaper", "originator", "publication", "publisher"]
def instr_160_internalRefs : List (String × String × Nat) :=
  []
def instr_160_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-V-1908", 108), ("body:10", "PO-X-1984", 755), ("body:10", "ACT-V-1908", 108), ("body:10", "PO-X-1984", 755)]
def instr_160_defRefs : List (String × String × Nat) :=
  []
def instr_160 : Instr :=
  { code := "ORD-LVI-2002",
    title := "Defamation Ordinance, 2002",
    year := 2002,
    sections := instr_160_sections,
    defs := instr_160_defs,
    internalRefs := instr_160_internalRefs,
    externalRefs := instr_160_externalRefs,
    defRefs := instr_160_defRefs }
theorem instr_160_internal : internalFaults instr_160 = [] := by decide +kernel
theorem instr_160_omitted : omittedRefFaults instr_160 = [] := by decide +kernel
theorem instr_160_external : externalFaults statuteIndex instr_160 = [] := by decide +kernel
theorem instr_160_defrefs : defRefFaults instr_160 = [] := by decide +kernel

-- ACT-XII-2013: Defence Housing Authority Islamabad Act, 2013
def instr_161_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Administrator", "def:Authority", "def:Chairman", "def:Executive Board", "def:Governing Body", "def:Government", "def:member", "def:prescribed", "def:President", "def:project", "def:scheme", "def:Secretary", "def:specified area", "def:welfare and rehabilitation activities"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(ja)", "cl:(k)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_161_defs : List String :=
  ["Administrator", "Authority", "Chairman", "Executive Board", "Governing Body", "Government", "member", "prescribed", "President", "project", "scheme", "Secretary", "specified area", "welfare and rehabilitation activities"]
def instr_161_internalRefs : List (String × String × Nat) :=
  [("body:2", "8", 7), ("body:2", "3", 2), ("body:2", "4", 3), ("body:23", "17", 16), ("body:23", "18", 17), ("body:23", "19", 18), ("body:23", "22", 21)]
def instr_161_externalRefs : List (String × String × Nat) :=
  [("body:22", "Defence Housing Authority Islamabad Ordinance, 2010", 962)]
def instr_161_defRefs : List (String × String × Nat) :=
  []
def instr_161 : Instr :=
  { code := "ACT-XII-2013",
    title := "Defence Housing Authority Islamabad Act, 2013",
    year := 2013,
    sections := instr_161_sections,
    defs := instr_161_defs,
    internalRefs := instr_161_internalRefs,
    externalRefs := instr_161_externalRefs,
    defRefs := instr_161_defRefs }
theorem instr_161_internal : internalFaults instr_161 = [] := by decide +kernel
theorem instr_161_omitted : omittedRefFaults instr_161 = [] := by decide +kernel
theorem instr_161_external : externalFaults statuteIndex instr_161 = [("body:22", "Defence Housing Authority Islamabad Ordinance, 2010")] := by decide +kernel
theorem instr_161_defrefs : defRefFaults instr_161 = [] := by decide +kernel

-- ORD-IV-2026: Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026
def instr_162_sections : List Section :=
  []
def instr_162_defs : List String :=
  []
def instr_162_internalRefs : List (String × String × Nat) :=
  []
def instr_162_externalRefs : List (String × String × Nat) :=
  []
def instr_162_defRefs : List (String × String × Nat) :=
  []
def instr_162 : Instr :=
  { code := "ORD-IV-2026",
    title := "Defence Industrial Production and Regulatory Authority of Pakistan Ordinance, 2026",
    year := 2026,
    sections := instr_162_sections,
    defs := instr_162_defs,
    internalRefs := instr_162_internalRefs,
    externalRefs := instr_162_externalRefs,
    defRefs := instr_162_defRefs }
theorem instr_162_internal : internalFaults instr_162 = [] := by decide +kernel
theorem instr_162_omitted : omittedRefFaults instr_162 = [] := by decide +kernel
theorem instr_162_external : externalFaults statuteIndex instr_162 = [] := by decide +kernel
theorem instr_162_defrefs : defRefFaults instr_162 = [] := by decide +kernel

-- ORD-XIX-1969: Defence Services (Inquiry) (Special Provisions) Ordinance, 1969
def instr_163_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:board of inquiry", "def:unit"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_163_defs : List String :=
  ["board of inquiry", "unit"]
def instr_163_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_163_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "ORD-XXXV-1961", 646), ("body:2", "ORD-XXXV-1961", 646)]
def instr_163_defRefs : List (String × String × Nat) :=
  []
def instr_163 : Instr :=
  { code := "ORD-XIX-1969",
    title := "Defence Services (Inquiry) (Special Provisions) Ordinance, 1969",
    year := 1969,
    sections := instr_163_sections,
    defs := instr_163_defs,
    internalRefs := instr_163_internalRefs,
    externalRefs := instr_163_externalRefs,
    defRefs := instr_163_defRefs }
theorem instr_163_internal : internalFaults instr_163 = [] := by decide +kernel
theorem instr_163_omitted : omittedRefFaults instr_163 = [] := by decide +kernel
theorem instr_163_external : externalFaults statuteIndex instr_163 = [] := by decide +kernel
theorem instr_163_defrefs : defRefFaults instr_163 = [] := by decide +kernel

-- ACT-XLVII-2026: Defense Forces of Pakistan Act, 2026
def instr_164_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_164_defs : List String :=
  []
def instr_164_internalRefs : List (String × String × Nat) :=
  []
def instr_164_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "Pakistan Navy Ordinance, 1967", 962), ("body:2", "ACT-II-1924", 65), ("body:4", "the Constitution", 962)]
def instr_164_defRefs : List (String × String × Nat) :=
  []
def instr_164 : Instr :=
  { code := "ACT-XLVII-2026",
    title := "Defense Forces of Pakistan Act, 2026",
    year := 2026,
    sections := instr_164_sections,
    defs := instr_164_defs,
    internalRefs := instr_164_internalRefs,
    externalRefs := instr_164_externalRefs,
    defRefs := instr_164_defRefs }
theorem instr_164_internal : internalFaults instr_164 = [] := by decide +kernel
theorem instr_164_omitted : omittedRefFaults instr_164 = [] := by decide +kernel
theorem instr_164_external : externalFaults statuteIndex instr_164 = [("body:2", "Pakistan Navy Ordinance, 1967"), ("body:4", "the Constitution")] := by decide +kernel
theorem instr_164_defrefs : defRefFaults instr_164 = [] := by decide +kernel

-- ACT-XXIII-2010: Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010
def instr_165_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Academic Council", "def:Authority", "def:Campus", "def:Chancellor", "def:College", "def:teacher", "def:Commission", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:prescribed", "def:Principal", "def:Pro-Chancellor", "def:Representation Committee", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_165_defs : List String :=
  ["Academic Council", "Authority", "Campus", "Chancellor", "College", "teacher", "Commission", "Dean", "Department", "Director", "Faculty", "Government", "prescribed", "Principal", "Pro-Chancellor", "Representation Committee", "Search Committee", "Senate", "rules", "Syndicate"]
def instr_165_internalRefs : List (String × String × Nat) :=
  [("body:2", "22", 21), ("body:2", "17", 16), ("body:2", "24", 23), ("body:2", "13", 12), ("body:3", "17", 16), ("body:8", "19", 18), ("body:18", "24", 23), ("body:19", "26", 25), ("body:19", "27", 26), ("body:22", "24", 23), ("body:24", "18", 17), ("body:24", "20", 19), ("body:24", "22", 21), ("body:27", "6", 5), ("body:40", "26", 25), ("body:40", "27", 26)]
def instr_165_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:21", "Trusts Act, 1882", 962), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 734)]
def instr_165_defRefs : List (String × String × Nat) :=
  []
def instr_165 : Instr :=
  { code := "ACT-XXIII-2010",
    title := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010",
    year := 2010,
    sections := instr_165_sections,
    defs := instr_165_defs,
    internalRefs := instr_165_internalRefs,
    externalRefs := instr_165_externalRefs,
    defRefs := instr_165_defRefs }
theorem instr_165_internal : internalFaults instr_165 = [] := by decide +kernel
theorem instr_165_omitted : omittedRefFaults instr_165 = [] := by decide +kernel
theorem instr_165_external : externalFaults statuteIndex instr_165 = [("body:21", "Trusts Act, 1882"), ("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_165_defrefs : defRefFaults instr_165 = [] := by decide +kernel

-- ACT-XVII-1879: Dekkhan Agriculturists Relief Act, 1879
def instr_166_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "2A", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)", "ss:(2)", "ss:(3)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "10A", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(z)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "15A", omitted := false, subs := [] },
   { ctx := "body", label := "15AA", omitted := false, subs := [] },
   { ctx := "body", label := "15B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15C", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "15D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "22A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["scl:(x)", "prov"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "48A", omitted := true, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "63A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "71A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "73", omitted := true, subs := [] },
   { ctx := "body", label := "73A", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "74A", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] }]
def instr_166_defs : List String :=
  []
def instr_166_internalRefs : List (String × String × Nat) :=
  [("body:1", "11", 12), ("body:1", "56", 65), ("body:1", "60", 69), ("body:1", "62", 71), ("body:2", "69", 79), ("body:4", "3", 3), ("body:5", "28", 36), ("body:11", "3", 3), ("body:12", "3", 3), ("body:12", "3", 3), ("body:13", "12", 13), ("body:13A", "13", 14), ("body:15A", "3", 3), ("body:15B", "3", 3), ("body:15C", "3", 3), ("body:15D", "15B", 20), ("body:17", "16", 23), ("body:17", "16", 23), ("body:18", "16", 23), ("body:18", "16", 23), ("body:20", "19", 26), ("body:22", "29", 37), ("body:22", "31", 39), ("body:26", "25", 33), ("body:28", "12", 13), ("body:28", "12", 13), ("body:28", "15", 17), ("body:31", "29", 37), ("body:31", "30", 38), ("body:31", "29", 37), ("body:31", "30", 38), ("body:35", "3", 3), ("body:44", "46", 54), ("body:47", "46", 54), ("body:48", "39", 47), ("body:48", "46", 54), ("body:51", "44", 52), ("body:52", "51", 60), ("body:53", "52", 61), ("body:54", "52", 61), ("body:57", "56", 65), ("body:63A", "57", 66), ("body:63A", "59", 68), ("body:64", "58", 67), ("body:66", "64", 74), ("body:66", "65", 75), ("body:67", "64", 74), ("body:67", "66", 76), ("body:67", "64", 74), ("body:67", "65", 75), ("body:67", "66", 76), ("body:71A", "13", 14), ("body:72", "3", 3), ("body:73A", "22", 29), ("body:73A", "29", 37), ("body:74A", "2", 1), ("body:74A", "21", 28)]
def instr_166_externalRefs : List (String × String × Nat) :=
  [("body:10A", "Evidence Act, 1872", 962), ("body:10A", "ACT-XVI-1908", 770), ("body:11", "ACT-V-1908", 108), ("body:22A", "ACT-V-1908", 108), ("body:22A", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:30", "ACT-V-1908", 108), ("body:33", "ACT-V-1908", 108), ("body:36", "ACT-V-1908", 108), ("body:40", "ACT-XLV-1860", 652), ("body:54", "ACT-V-1908", 108), ("body:56", "Registration Act, 1877", 962), ("body:60", "Indian Registration Act, 1877", 962), ("body:60", "Registration Act, 1877", 962), ("body:63A", "Registration Act, 1877", 962), ("body:63A", "Registration Act, 1877", 962), ("body:71", "ACT-V-1908", 108), ("body:72", "Indian Limitation Act, 1877", 962), ("body:74", "ACT-V-1908", 108), ("body:74", "ACT-V-1908", 108), ("body:74A", "Co-operative Credit Societies Act, 1904", 962)]
def instr_166_defRefs : List (String × String × Nat) :=
  []
def instr_166 : Instr :=
  { code := "ACT-XVII-1879",
    title := "Dekkhan Agriculturists Relief Act, 1879",
    year := 1879,
    sections := instr_166_sections,
    defs := instr_166_defs,
    internalRefs := instr_166_internalRefs,
    externalRefs := instr_166_externalRefs,
    defRefs := instr_166_defRefs }
theorem instr_166_internal : internalFaults instr_166 = [] := by decide +kernel
theorem instr_166_omitted : omittedRefFaults instr_166 = [("body:20", "19")] := by decide +kernel
theorem instr_166_external : externalFaults statuteIndex instr_166 = [("body:10A", "Evidence Act, 1872"), ("body:56", "Registration Act, 1877"), ("body:60", "Indian Registration Act, 1877"), ("body:60", "Registration Act, 1877"), ("body:63A", "Registration Act, 1877"), ("body:63A", "Registration Act, 1877"), ("body:72", "Indian Limitation Act, 1877"), ("body:74A", "Co-operative Credit Societies Act, 1904")] := by decide +kernel
theorem instr_166_defrefs : defRefFaults instr_166 = [] := by decide +kernel

-- ACT-XXXIV-1974: Delimitation of Constituencies Act, 1974
def instr_167_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(ba)", "cl:(bb)", "cl:(bc)", "cl:(c)", "cl:(d)", "def:Article", "def:Commission", "def:local government", "def:local government law", "def:council", "def:population"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "10B", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_167_defs : List String :=
  ["Article", "Commission", "local government", "local government law", "council", "population"]
def instr_167_internalRefs : List (String × String × Nat) :=
  [("body:8", "7", 7), ("body:8", "7", 7)]
def instr_167_externalRefs : List (String × String × Nat) :=
  [("body:2", "the constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:7", "the Constitution", 962)]
def instr_167_defRefs : List (String × String × Nat) :=
  []
def instr_167 : Instr :=
  { code := "ACT-XXXIV-1974",
    title := "Delimitation of Constituencies Act, 1974",
    year := 1974,
    sections := instr_167_sections,
    defs := instr_167_defs,
    internalRefs := instr_167_internalRefs,
    externalRefs := instr_167_externalRefs,
    defRefs := instr_167_defRefs }
theorem instr_167_internal : internalFaults instr_167 = [] := by decide +kernel
theorem instr_167_omitted : omittedRefFaults instr_167 = [] := by decide +kernel
theorem instr_167_external : externalFaults statuteIndex instr_167 = [("body:2", "the constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:3", "the Constitution"), ("body:7", "the Constitution")] := by decide +kernel
theorem instr_167_defrefs : defRefFaults instr_167 = [] := by decide +kernel

-- ACT-XXXVII-2016: Deposit Protection Corporation Act, 2016
def instr_168_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(la)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Board", "def:bridge institution", "def:Chairman", "def:Director", "def:eligible depositors", "def:Corporation", "def:failed institution", "def:Governor", "def:Managing Director", "def:member institution", "def:prescribed", "def:protected deposit", "def:regulations", "def:rules", "def:seal", "def:State Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(1A)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(d)", "cl:(e)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "22B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "22C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "cl:(e)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25A", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := [] }]
def instr_168_defs : List String :=
  ["Board", "bridge institution", "Chairman", "Director", "eligible depositors", "Corporation", "failed institution", "Governor", "Managing Director", "member institution", "prescribed", "protected deposit", "regulations", "rules", "seal", "State Bank"]
def instr_168_internalRefs : List (String × String × Nat) :=
  [("body:2", "8", 8), ("body:2", "3", 2), ("body:2", "21", 21), ("body:2", "12", 12), ("body:2", "7", 7), ("body:7", "21", 21), ("body:8", "21", 21), ("body:9", "19", 19), ("body:14", "13", 13), ("body:22", "21", 21), ("body:22B", "21", 21), ("body:22C", "21", 21)]
def instr_168_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 49), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-XXXIII-1956", 833), ("body:5A", "ACT-XXXIII-1956", 833), ("body:5A", "ORD-LV-2001", 467), ("body:8", "ACT-XIX-2017", 113), ("body:8", "ACT-VII-2010", 27), ("body:13", "Companies Ordinance, 1984", 962), ("body:13", "ORD-LVII-1962", 49), ("body:21", "ORD-LVII-1962", 49), ("body:21", "ORD-LVII-1962", 49), ("body:22", "ACT-XIX-2017", 113), ("body:22", "ORD-LVII-1962", 49), ("body:22A", "ORD-LVII-1962", 49), ("body:22B", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:22C", "ORD-LVII-1962", 49), ("body:24", "ORD-X-1961", 87), ("body:27", "ACT-V-1908", 108), ("body:28", "ACT-XLV-1860", 652), ("body:31", "Wealth Tax Act, 1963", 962), ("body:31", "ORD-XLIX-2001", 333), ("body:31", "ACT-II-1899", 829), ("body:39", "ACT-XIX-1974", 51), ("body:39", "ACT-XIX-1974", 51)]
def instr_168_defRefs : List (String × String × Nat) :=
  []
def instr_168 : Instr :=
  { code := "ACT-XXXVII-2016",
    title := "Deposit Protection Corporation Act, 2016",
    year := 2016,
    sections := instr_168_sections,
    defs := instr_168_defs,
    internalRefs := instr_168_internalRefs,
    externalRefs := instr_168_externalRefs,
    defRefs := instr_168_defRefs }
theorem instr_168_internal : internalFaults instr_168 = [] := by decide +kernel
theorem instr_168_omitted : omittedRefFaults instr_168 = [] := by decide +kernel
theorem instr_168_external : externalFaults statuteIndex instr_168 = [("body:13", "Companies Ordinance, 1984"), ("body:31", "Wealth Tax Act, 1963")] := by decide +kernel
theorem instr_168_defrefs : defRefFaults instr_168 = [] := by decide +kernel

-- ACT-LXXXIII-1975: Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975
def instr_169_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Assembly", "def:Deputy Chairman", "def:Deputy Speaker", "def:official residence"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "cl:(f)", "cl:(g)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17A", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "19B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := true, subs := [] }]
def instr_169_defs : List String :=
  ["Assembly", "Deputy Chairman", "Deputy Speaker", "official residence"]
def instr_169_internalRefs : List (String × String × Nat) :=
  [("body:9", "10", 10), ("body:9", "10", 10)]
def instr_169_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_169_defRefs : List (String × String × Nat) :=
  []
def instr_169 : Instr :=
  { code := "ACT-LXXXIII-1975",
    title := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_169_sections,
    defs := instr_169_defs,
    internalRefs := instr_169_internalRefs,
    externalRefs := instr_169_externalRefs,
    defRefs := instr_169_defRefs }
theorem instr_169_internal : internalFaults instr_169 = [] := by decide +kernel
theorem instr_169_omitted : omittedRefFaults instr_169 = [] := by decide +kernel
theorem instr_169_external : externalFaults statuteIndex instr_169 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_169_defrefs : defRefFaults instr_169 = [] := by decide +kernel

-- ACT-V-1917: Destruction of Record Act, 1917
def instr_170_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_170_defs : List String :=
  []
def instr_170_internalRefs : List (String × String × Nat) :=
  []
def instr_170_externalRefs : List (String × String × Nat) :=
  [("body:4", "Destruction of Records Act, 1879", 962), ("body:6", "Repealing Act, 1927", 962), ("body:6", "Repealing Act, 1927", 962)]
def instr_170_defRefs : List (String × String × Nat) :=
  []
def instr_170 : Instr :=
  { code := "ACT-V-1917",
    title := "Destruction of Record Act, 1917",
    year := 1917,
    sections := instr_170_sections,
    defs := instr_170_defs,
    internalRefs := instr_170_internalRefs,
    externalRefs := instr_170_externalRefs,
    defRefs := instr_170_defRefs }
theorem instr_170_internal : internalFaults instr_170 = [] := by decide +kernel
theorem instr_170_omitted : omittedRefFaults instr_170 = [] := by decide +kernel
theorem instr_170_external : externalFaults statuteIndex instr_170 = [("body:4", "Destruction of Records Act, 1879"), ("body:6", "Repealing Act, 1927"), ("body:6", "Repealing Act, 1927")] := by decide +kernel
theorem instr_170_defrefs : defRefFaults instr_170 = [] := by decide +kernel

-- ORD-XXVI-1979: Development of Industries (Federal Control) (Repeal) Ordinance, 1979
def instr_171_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Act", "def:commencing day", "def:Corporation", "def:managed company"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_171_defs : List String :=
  ["Act", "commencing day", "Corporation", "managed company"]
def instr_171_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "4", 3)]
def instr_171_externalRefs : List (String × String × Nat) :=
  [("body:2", "Development of Industries (Federal Control) Act, 1972", 962), ("body:2", "Companies Act, 1913", 962), ("body:10", "Development of Industries (Federal Control) Act, 1972", 962)]
def instr_171_defRefs : List (String × String × Nat) :=
  []
def instr_171 : Instr :=
  { code := "ORD-XXVI-1979",
    title := "Development of Industries (Federal Control) (Repeal) Ordinance, 1979",
    year := 1979,
    sections := instr_171_sections,
    defs := instr_171_defs,
    internalRefs := instr_171_internalRefs,
    externalRefs := instr_171_externalRefs,
    defRefs := instr_171_defRefs }
theorem instr_171_internal : internalFaults instr_171 = [] := by decide +kernel
theorem instr_171_omitted : omittedRefFaults instr_171 = [] := by decide +kernel
theorem instr_171_external : externalFaults statuteIndex instr_171 = [("body:2", "Development of Industries (Federal Control) Act, 1972"), ("body:2", "Companies Act, 1913"), ("body:10", "Development of Industries (Federal Control) Act, 1972")] := by decide +kernel
theorem instr_171_defrefs : defRefFaults instr_171 = [] := by decide +kernel

-- ACT-XIII-1949: Development of Industries (Government Control) Act, 1949
def instr_172_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:industry", "def:specified", "def:appropriate Government"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "sch1", label := "27", omitted := false, subs := [] }]
def instr_172_defs : List String :=
  ["industry", "specified", "appropriate Government"]
def instr_172_internalRefs : List (String × String × Nat) :=
  []
def instr_172_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:5", "ACT-X-1897", 287)]
def instr_172_defRefs : List (String × String × Nat) :=
  []
def instr_172 : Instr :=
  { code := "ACT-XIII-1949",
    title := "Development of Industries (Government Control) Act, 1949",
    year := 1949,
    sections := instr_172_sections,
    defs := instr_172_defs,
    internalRefs := instr_172_internalRefs,
    externalRefs := instr_172_externalRefs,
    defRefs := instr_172_defRefs }
theorem instr_172_internal : internalFaults instr_172 = [] := by decide +kernel
theorem instr_172_omitted : omittedRefFaults instr_172 = [] := by decide +kernel
theorem instr_172_external : externalFaults statuteIndex instr_172 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_172_defrefs : defRefFaults instr_172 = [] := by decide +kernel

-- ACT-I-2025: Digital Nation Pakistan Act, 2025
def instr_173_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(pa)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:Authority", "def:Chairperson", "def:Commission", "def:Committee", "def:Data Exchange Layer", "def:data governance", "def:digital citizen journeys", "def:digital economy", "def:digital Identity", "def:digital governance", "def:digital nation", "def:Digital Nation Fund", "def:DPI", "def:digital society", "def:digitalisation", "def:Division concerned", "def:emerging technologies", "def:implementation plan", "def:Member", "def:National Data Strategy", "def:Masterplan", "def:prescribed", "def:regulations", "def:rules", "def:sectoral plan"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "prov", "ss:(14)", "ss:(15)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(1)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] }]
def instr_173_defs : List String :=
  ["Authority", "Chairperson", "Commission", "Committee", "Data Exchange Layer", "data governance", "digital citizen journeys", "digital economy", "digital Identity", "digital governance", "digital nation", "Digital Nation Fund", "DPI", "digital society", "digitalisation", "Division concerned", "emerging technologies", "implementation plan", "Member", "National Data Strategy", "Masterplan", "prescribed", "regulations", "rules", "sectoral plan"]
def instr_173_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "7", 6), ("body:2", "3", 2), ("body:2", "9", 8), ("body:2", "13", 12), ("body:2", "11", 10), ("body:2", "7", 6), ("body:2", "11", 10), ("body:2", "11", 10), ("body:18", "28", 27)]
def instr_173_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-2000", 502), ("body:18", "ACT-V-2019-2", 743), ("body:18", "ACT-V-2019-2", 743), ("body:18", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "ACT-V-2019-2", 743), ("body:21", "ACT-XLV-1860", 652), ("body:21", "ACT-LXXI-1973", 102), ("body:21", "ACT-LXXI-1973", 102)]
def instr_173_defRefs : List (String × String × Nat) :=
  []
def instr_173 : Instr :=
  { code := "ACT-I-2025",
    title := "Digital Nation Pakistan Act, 2025",
    year := 2025,
    sections := instr_173_sections,
    defs := instr_173_defs,
    internalRefs := instr_173_internalRefs,
    externalRefs := instr_173_externalRefs,
    defRefs := instr_173_defRefs }
theorem instr_173_internal : internalFaults instr_173 = [] := by decide +kernel
theorem instr_173_omitted : omittedRefFaults instr_173 = [] := by decide +kernel
theorem instr_173_external : externalFaults statuteIndex instr_173 = [("body:18", "the Constitution of the Islamic Republic of Pakistan"), ("body:18", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_173_defrefs : defRefFaults instr_173 = [] := by decide +kernel

-- ACT-XIX-2025: Digital Presence Proceeds Tax Act, 2025
def instr_174_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Authority", "def:Board", "def:digitally delivered services", "def:e-commerce", "def:e-store", "def:online marketplace", "def:payment Intermediary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)"] }]
def instr_174_defs : List String :=
  ["Authority", "Board", "digitally delivered services", "e-commerce", "e-store", "online marketplace", "payment Intermediary"]
def instr_174_internalRefs : List (String × String × Nat) :=
  [("body:3", "4", 3), ("body:5", "3", 2), ("body:6", "3", 2), ("body:7", "5", 4), ("body:7", "5", 4), ("body:7", "6", 5), ("body:7", "5", 4), ("body:7", "6", 5), ("body:8", "5", 4), ("body:8", "5", 4), ("body:8", "6", 5), ("body:8", "5", 4), ("body:8", "6", 5), ("body:8", "5", 4), ("body:8", "6", 5), ("body:10", "8", 7), ("body:10", "9", 8), ("body:11", "7", 6), ("body:11", "6", 5), ("body:15", "3", 2)]
def instr_174_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 243), ("body:2", "ACT-IV-2007", 243), ("body:7", "ORD-XLIX-2001", 333)]
def instr_174_defRefs : List (String × String × Nat) :=
  []
def instr_174 : Instr :=
  { code := "ACT-XIX-2025",
    title := "Digital Presence Proceeds Tax Act, 2025",
    year := 2025,
    sections := instr_174_sections,
    defs := instr_174_defs,
    internalRefs := instr_174_internalRefs,
    externalRefs := instr_174_externalRefs,
    defRefs := instr_174_defRefs }
theorem instr_174_internal : internalFaults instr_174 = [] := by decide +kernel
theorem instr_174_omitted : omittedRefFaults instr_174 = [] := by decide +kernel
theorem instr_174_external : externalFaults statuteIndex instr_174 = [("body:2", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_174_defrefs : defRefFaults instr_174 = [] := by decide +kernel

-- ACT-XXI-1948: Diplomatic and Consular Officers (Oaths and Fees) Act, 1948
def instr_175_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:consular officer", "def:diplomatic officer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_175_defs : List String :=
  ["consular officer", "diplomatic officer"]
def instr_175_internalRefs : List (String × String × Nat) :=
  []
def instr_175_externalRefs : List (String × String × Nat) :=
  []
def instr_175_defRefs : List (String × String × Nat) :=
  []
def instr_175 : Instr :=
  { code := "ACT-XXI-1948",
    title := "Diplomatic and Consular Officers (Oaths and Fees) Act, 1948",
    year := 1948,
    sections := instr_175_sections,
    defs := instr_175_defs,
    internalRefs := instr_175_internalRefs,
    externalRefs := instr_175_externalRefs,
    defRefs := instr_175_defRefs }
theorem instr_175_internal : internalFaults instr_175 = [] := by decide +kernel
theorem instr_175_omitted : omittedRefFaults instr_175 = [] := by decide +kernel
theorem instr_175_external : externalFaults statuteIndex instr_175 = [] := by decide +kernel
theorem instr_175_defrefs : defRefFaults instr_175 = [] := by decide +kernel

-- ACT-IX-1972: Diplomatic and Consular Privileges Act, 1972
def instr_176_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "32", omitted := false, subs := [] },
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/e", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/f", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] }]
def instr_176_defs : List String :=
  []
def instr_176_internalRefs : List (String × String × Nat) :=
  []
def instr_176_externalRefs : List (String × String × Nat) :=
  [("body:6", "Diplomatic and Consular Privileges Ordinance, 1972", 962)]
def instr_176_defRefs : List (String × String × Nat) :=
  []
def instr_176 : Instr :=
  { code := "ACT-IX-1972",
    title := "Diplomatic and Consular Privileges Act, 1972",
    year := 1972,
    sections := instr_176_sections,
    defs := instr_176_defs,
    internalRefs := instr_176_internalRefs,
    externalRefs := instr_176_externalRefs,
    defRefs := instr_176_defRefs }
theorem instr_176_internal : internalFaults instr_176 = [] := by decide +kernel
theorem instr_176_omitted : omittedRefFaults instr_176 = [] := by decide +kernel
theorem instr_176_external : externalFaults statuteIndex instr_176 = [("body:6", "Diplomatic and Consular Privileges Ordinance, 1972")] := by decide +kernel
theorem instr_176_defrefs : defRefFaults instr_176 = [] := by decide +kernel

-- ACT-XXIX-1957: Diplomatic Immunities (Common wealth Countries Representatives), Act, 1957
def instr_177_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:chief representative", "def:envoy", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_177_defs : List String :=
  ["chief representative", "envoy", "prescribed"]
def instr_177_internalRefs : List (String × String × Nat) :=
  []
def instr_177_externalRefs : List (String × String × Nat) :=
  []
def instr_177_defRefs : List (String × String × Nat) :=
  []
def instr_177 : Instr :=
  { code := "ACT-XXIX-1957",
    title := "Diplomatic Immunities (Common wealth Countries Representatives), Act, 1957",
    year := 1957,
    sections := instr_177_sections,
    defs := instr_177_defs,
    internalRefs := instr_177_internalRefs,
    externalRefs := instr_177_externalRefs,
    defRefs := instr_177_defRefs }
theorem instr_177_internal : internalFaults instr_177 = [] := by decide +kernel
theorem instr_177_omitted : omittedRefFaults instr_177 = [] := by decide +kernel
theorem instr_177_external : externalFaults statuteIndex instr_177 = [] := by decide +kernel
theorem instr_177_defrefs : defRefFaults instr_177 = [] := by decide +kernel

-- ACT-II-1963: Diplomatic Immunities (Conferences with Common wealth Countries) Act, 1963
def instr_178_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:envoy", "def:list", "def:official staff", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_178_defs : List String :=
  ["envoy", "list", "official staff", "Secretary"]
def instr_178_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3)]
def instr_178_externalRefs : List (String × String × Nat) :=
  []
def instr_178_defRefs : List (String × String × Nat) :=
  []
def instr_178 : Instr :=
  { code := "ACT-II-1963",
    title := "Diplomatic Immunities (Conferences with Common wealth Countries) Act, 1963",
    year := 1963,
    sections := instr_178_sections,
    defs := instr_178_defs,
    internalRefs := instr_178_internalRefs,
    externalRefs := instr_178_externalRefs,
    defRefs := instr_178_defRefs }
theorem instr_178_internal : internalFaults instr_178 = [] := by decide +kernel
theorem instr_178_omitted : omittedRefFaults instr_178 = [] := by decide +kernel
theorem instr_178_external : externalFaults statuteIndex instr_178 = [] := by decide +kernel
theorem instr_178_defrefs : defRefFaults instr_178 = [] := by decide +kernel

-- ORD-XL-1981: Disabled Persons (Employment and Rehabilitation) Ordinance, 1981
def instr_179_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "def:Chairman", "def:disabled person", "def:disease", "def:employee", "def:establishment", "def:Fund", "def:Government establishment", "def:National Council", "def:prescribed", "def:Provincial Council", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_179_defs : List String :=
  ["Chairman", "disabled person", "disease", "employee", "establishment", "Fund", "Government establishment", "National Council", "prescribed", "Provincial Council", "Secretary"]
def instr_179_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:2", "3", 2), ("body:2", "5", 4), ("body:10", "12", 11), ("body:11", "10", 9), ("body:16", "15", 14), ("body:17", "11", 10), ("body:20", "11", 10)]
def instr_179_externalRefs : List (String × String × Nat) :=
  []
def instr_179_defRefs : List (String × String × Nat) :=
  []
def instr_179 : Instr :=
  { code := "ORD-XL-1981",
    title := "Disabled Persons (Employment and Rehabilitation) Ordinance, 1981",
    year := 1981,
    sections := instr_179_sections,
    defs := instr_179_defs,
    internalRefs := instr_179_internalRefs,
    externalRefs := instr_179_externalRefs,
    defRefs := instr_179_defRefs }
theorem instr_179_internal : internalFaults instr_179 = [] := by decide +kernel
theorem instr_179_omitted : omittedRefFaults instr_179 = [] := by decide +kernel
theorem instr_179_external : externalFaults statuteIndex instr_179 = [] := by decide +kernel
theorem instr_179_defrefs : defRefFaults instr_179 = [] := by decide +kernel

-- ACT-XXV-1972: Discontinuance of Medical Reimbursement Act, 1972
def instr_180_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_180_defs : List String :=
  []
def instr_180_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_180_externalRefs : List (String × String × Nat) :=
  []
def instr_180_defRefs : List (String × String × Nat) :=
  []
def instr_180 : Instr :=
  { code := "ACT-XXV-1972",
    title := "Discontinuance of Medical Reimbursement Act, 1972",
    year := 1972,
    sections := instr_180_sections,
    defs := instr_180_defs,
    internalRefs := instr_180_internalRefs,
    externalRefs := instr_180_externalRefs,
    defRefs := instr_180_defRefs }
theorem instr_180_internal : internalFaults instr_180 = [] := by decide +kernel
theorem instr_180_omitted : omittedRefFaults instr_180 = [] := by decide +kernel
theorem instr_180_external : externalFaults statuteIndex instr_180 = [] := by decide +kernel
theorem instr_180_defrefs : defRefFaults instr_180 = [] := by decide +kernel

-- ACT-VIII-1939: Dissolution of Muslim Marriages Act, 1939
def instr_181_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "prov", "cl:(viia)", "expl", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(ix)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_181_defs : List String :=
  []
def instr_181_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:4", "2", 1)]
def instr_181_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-1961", 479)]
def instr_181_defRefs : List (String × String × Nat) :=
  []
def instr_181 : Instr :=
  { code := "ACT-VIII-1939",
    title := "Dissolution of Muslim Marriages Act, 1939",
    year := 1939,
    sections := instr_181_sections,
    defs := instr_181_defs,
    internalRefs := instr_181_internalRefs,
    externalRefs := instr_181_externalRefs,
    defRefs := instr_181_defRefs }
theorem instr_181_internal : internalFaults instr_181 = [] := by decide +kernel
theorem instr_181_omitted : omittedRefFaults instr_181 = [] := by decide +kernel
theorem instr_181_external : externalFaults statuteIndex instr_181 = [] := by decide +kernel
theorem instr_181_defrefs : defRefFaults instr_181 = [] := by decide +kernel

-- ORD-LIV-1962: Disturbed Areas (Special Powers) Ordinance, 1962
def instr_182_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "def:disturbed area", "def:officer of the Armed Forces", "def:officer of the Civil Armed Forces"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_182_defs : List String :=
  ["disturbed area", "officer of the Armed Forces", "officer of the Civil Armed Forces"]
def instr_182_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3)]
def instr_182_externalRefs : List (String × String × Nat) :=
  []
def instr_182_defRefs : List (String × String × Nat) :=
  []
def instr_182 : Instr :=
  { code := "ORD-LIV-1962",
    title := "Disturbed Areas (Special Powers) Ordinance, 1962",
    year := 1962,
    sections := instr_182_sections,
    defs := instr_182_defs,
    internalRefs := instr_182_internalRefs,
    externalRefs := instr_182_externalRefs,
    defRefs := instr_182_defRefs }
theorem instr_182_internal : internalFaults instr_182 = [] := by decide +kernel
theorem instr_182_omitted : omittedRefFaults instr_182 = [] := by decide +kernel
theorem instr_182_external : externalFaults statuteIndex instr_182 = [] := by decide +kernel
theorem instr_182_defrefs : defRefFaults instr_182 = [] := by decide +kernel

-- ACT-IV-1869: Divorce Act,1869
def instr_183_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "def:Court of Civil Judge", "def:Court", "def:minor children", "def:incestuous adultery", "def:bigamy with adultery", "def:marriage with another woman'", "def:property"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "17A", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov"] },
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
   { ctx := "body", label := "35", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "51", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := true, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["prov"] }]
def instr_183_defs : List String :=
  ["Court of Civil Judge", "Court", "minor children", "incestuous adultery", "bigamy with adultery", "marriage with another woman'", "property"]
def instr_183_internalRefs : List (String × String × Nat) :=
  [("body:39", "34", 34), ("body:61", "2", 1), ("body:61", "10", 9), ("body:62", "10", 9), ("body:62", "34", 34), ("body:62", "18", 18), ("body:62", "22", 22), ("body:62", "22", 22), ("body:62", "24", 24), ("body:62", "27", 27), ("body:62", "36", 36), ("body:62", "49", 49)]
def instr_183_externalRefs : List (String × String × Nat) :=
  [("body:27", "Indian Succession Act, 1865", 962), ("body:45", "ACT-V-1908", 108), ("body:45", "ACT-V-1908", 108), ("body:62", "ACT-V-1908", 108)]
def instr_183_defRefs : List (String × String × Nat) :=
  []
def instr_183 : Instr :=
  { code := "ACT-IV-1869",
    title := "Divorce Act,1869",
    year := 1869,
    sections := instr_183_sections,
    defs := instr_183_defs,
    internalRefs := instr_183_internalRefs,
    externalRefs := instr_183_externalRefs,
    defRefs := instr_183_defRefs }
theorem instr_183_internal : internalFaults instr_183 = [] := by decide +kernel
theorem instr_183_omitted : omittedRefFaults instr_183 = [] := by decide +kernel
theorem instr_183_external : externalFaults statuteIndex instr_183 = [("body:27", "Indian Succession Act, 1865")] := by decide +kernel
theorem instr_183_defrefs : defRefFaults instr_183 = [] := by decide +kernel

-- ACT-XIX-1934: Dock Labourers Act, 1934
def instr_184_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:the processes", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_184_defs : List String :=
  ["the processes", "worker"]
def instr_184_internalRefs : List (String × String × Nat) :=
  [("body:4", "6", 5), ("body:4", "5", 4), ("body:5", "8", 7), ("body:5", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5), ("body:9", "4", 3)]
def instr_184_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652)]
def instr_184_defRefs : List (String × String × Nat) :=
  []
def instr_184 : Instr :=
  { code := "ACT-XIX-1934",
    title := "Dock Labourers Act, 1934",
    year := 1934,
    sections := instr_184_sections,
    defs := instr_184_defs,
    internalRefs := instr_184_internalRefs,
    externalRefs := instr_184_externalRefs,
    defRefs := instr_184_defRefs }
theorem instr_184_internal : internalFaults instr_184 = [] := by decide +kernel
theorem instr_184_omitted : omittedRefFaults instr_184 = [] := by decide +kernel
theorem instr_184_external : externalFaults statuteIndex instr_184 = [] := by decide +kernel
theorem instr_184_defrefs : defRefFaults instr_184 = [] := by decide +kernel

-- ACT-IX-1974: Dock Workers (Regulation of Employment) Act, 1974
def instr_185_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:cargo", "def:dock worker", "def:scheme"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_185_defs : List String :=
  ["cargo", "dock worker", "scheme"]
def instr_185_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4)]
def instr_185_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 109), ("body:9", "Dock Workers (Regulation of Employment) Ordinance, 1973", 962)]
def instr_185_defRefs : List (String × String × Nat) :=
  []
def instr_185 : Instr :=
  { code := "ACT-IX-1974",
    title := "Dock Workers (Regulation of Employment) Act, 1974",
    year := 1974,
    sections := instr_185_sections,
    defs := instr_185_defs,
    internalRefs := instr_185_internalRefs,
    externalRefs := instr_185_externalRefs,
    defRefs := instr_185_defRefs }
theorem instr_185_internal : internalFaults instr_185 = [] := by decide +kernel
theorem instr_185_omitted : omittedRefFaults instr_185 = [] := by decide +kernel
theorem instr_185_external : externalFaults statuteIndex instr_185 = [("body:9", "Dock Workers (Regulation of Employment) Ordinance, 1973")] := by decide +kernel
theorem instr_185_defrefs : defRefFaults instr_185 = [] := by decide +kernel

-- ACT-X-2026: Domestic Violence (Prevention and Protection) Act, 2026
def instr_186_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "ss:(2)", "def:aggrieved person", "def:child", "def:Code", "def:Court", "def:Division concerned", "def:domestic relationship", "def:household", "def:Government", "def:informer", "def:monetary relief", "def:notification", "def:Penal code", "def:prescribed", "def:Protection Committee", "def:Protection Officer", "def:Protection Order", "def:respondent", "def:residence order", "def:Rules", "def:service provider", "def:vulnerable person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_186_defs : List String :=
  ["aggrieved person", "child", "Code", "Court", "Division concerned", "domestic relationship", "household", "Government", "informer", "monetary relief", "notification", "Penal code", "prescribed", "Protection Committee", "Protection Officer", "Protection Order", "respondent", "residence order", "Rules", "service provider", "vulnerable person"]
def instr_186_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "9", 8), ("body:2", "15", 14), ("body:2", "19", 18), ("body:2", "8", 7), ("body:2", "9", 8), ("body:7", "8", 7), ("body:7", "9", 8), ("body:7", "10", 9), ("body:11", "7", 6), ("body:11", "8", 7), ("body:11", "10", 9), ("body:13", "12", 11), ("body:19", "24", 23), ("body:20", "9", 8), ("body:20", "10", 9)]
def instr_186_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "Courts Act, 1964", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:4", "ACT-XLV-1860", 652), ("body:10", "ACT-VIII-1890", 301), ("body:14", "ACT-XXXV-1964", 858), ("body:17", "ACT-XLV-1860", 652)]
def instr_186_defRefs : List (String × String × Nat) :=
  []
def instr_186 : Instr :=
  { code := "ACT-X-2026",
    title := "Domestic Violence (Prevention and Protection) Act, 2026",
    year := 2026,
    sections := instr_186_sections,
    defs := instr_186_defs,
    internalRefs := instr_186_internalRefs,
    externalRefs := instr_186_externalRefs,
    defRefs := instr_186_defRefs }
theorem instr_186_internal : internalFaults instr_186 = [] := by decide +kernel
theorem instr_186_omitted : omittedRefFaults instr_186 = [] := by decide +kernel
theorem instr_186_external : externalFaults statuteIndex instr_186 = [("body:2", "Courts Act, 1964")] := by decide +kernel
theorem instr_186_defrefs : defRefFaults instr_186 = [] := by decide +kernel

-- ACT-XX-1966: Dormant Funds (Administration) Act, 1966
def instr_187_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_187_defs : List String :=
  []
def instr_187_internalRefs : List (String × String × Nat) :=
  []
def instr_187_externalRefs : List (String × String × Nat) :=
  []
def instr_187_defRefs : List (String × String × Nat) :=
  []
def instr_187 : Instr :=
  { code := "ACT-XX-1966",
    title := "Dormant Funds (Administration) Act, 1966",
    year := 1966,
    sections := instr_187_sections,
    defs := instr_187_defs,
    internalRefs := instr_187_internalRefs,
    externalRefs := instr_187_externalRefs,
    defRefs := instr_187_defRefs }
theorem instr_187_internal : internalFaults instr_187 = [] := by decide +kernel
theorem instr_187_omitted : omittedRefFaults instr_187 = [] := by decide +kernel
theorem instr_187_external : externalFaults statuteIndex instr_187 = [] := by decide +kernel
theorem instr_187_defrefs : defRefFaults instr_187 = [] := by decide +kernel

-- ACT-V-1910: Dourine Act, 1910
def instr_188_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "def:veterinary practitioner"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_188_defs : List String :=
  ["veterinary practitioner"]
def instr_188_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:7", "6", 5), ("body:8", "5", 4), ("body:9", "8", 7), ("body:10", "9", 8), ("body:10", "8", 7), ("body:11", "10", 9), ("body:12", "10", 9), ("body:12", "11", 10), ("body:14", "5", 4), ("body:14", "8", 7), ("body:15", "3", 2), ("body:15", "5", 4)]
def instr_188_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 652)]
def instr_188_defRefs : List (String × String × Nat) :=
  []
def instr_188 : Instr :=
  { code := "ACT-V-1910",
    title := "Dourine Act, 1910",
    year := 1910,
    sections := instr_188_sections,
    defs := instr_188_defs,
    internalRefs := instr_188_internalRefs,
    externalRefs := instr_188_externalRefs,
    defRefs := instr_188_defRefs }
theorem instr_188_internal : internalFaults instr_188 = [] := by decide +kernel
theorem instr_188_omitted : omittedRefFaults instr_188 = [] := by decide +kernel
theorem instr_188_external : externalFaults statuteIndex instr_188 = [] := by decide +kernel
theorem instr_188_defrefs : defRefFaults instr_188 = [] := by decide +kernel

-- ACT-XLIII-1976: Dowry and Bridal Gifts (Restriction) Act, 1976
def instr_189_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:bridal gift", "def:dowry", "def:marriage", "def:parents", "def:present", "def:property", "def:Registrar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8A", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] }]
def instr_189_defs : List String :=
  ["bridal gift", "dowry", "marriage", "parents", "present", "property", "Registrar"]
def instr_189_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "3", 2)]
def instr_189_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:2", "ORD-VIII-1961", 479), ("body:9", "ACT-XXXV-1964", 858), ("body:9", "ACT-V-1898", 109)]
def instr_189_defRefs : List (String × String × Nat) :=
  []
def instr_189 : Instr :=
  { code := "ACT-XLIII-1976",
    title := "Dowry and Bridal Gifts (Restriction) Act, 1976",
    year := 1976,
    sections := instr_189_sections,
    defs := instr_189_defs,
    internalRefs := instr_189_internalRefs,
    externalRefs := instr_189_externalRefs,
    defRefs := instr_189_defRefs }
theorem instr_189_internal : internalFaults instr_189 = [] := by decide +kernel
theorem instr_189_omitted : omittedRefFaults instr_189 = [] := by decide +kernel
theorem instr_189_external : externalFaults statuteIndex instr_189 = [] := by decide +kernel
theorem instr_189_defrefs : defRefFaults instr_189 = [] := by decide +kernel

-- ACT-XIX-1876: Dramatic Performances Act, 1876
def instr_190_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_190_defs : List String :=
  []
def instr_190_internalRefs : List (String × String × Nat) :=
  []
def instr_190_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652)]
def instr_190_defRefs : List (String × String × Nat) :=
  []
def instr_190 : Instr :=
  { code := "ACT-XIX-1876",
    title := "Dramatic Performances Act, 1876",
    year := 1876,
    sections := instr_190_sections,
    defs := instr_190_defs,
    internalRefs := instr_190_internalRefs,
    externalRefs := instr_190_externalRefs,
    defRefs := instr_190_defRefs }
theorem instr_190_internal : internalFaults instr_190 = [] := by decide +kernel
theorem instr_190_omitted : omittedRefFaults instr_190 = [] := by decide +kernel
theorem instr_190_external : externalFaults statuteIndex instr_190 = [] := by decide +kernel
theorem instr_190_defrefs : defRefFaults instr_190 = [] := by decide +kernel

-- ACT-XXI-2012: Drug Regulatory Authority Act, 2012
def instr_191_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "def:Act", "def:Alternative Medicine", "def:Appellate Board", "def:Authority", "def:Biologicals", "def:Board", "def:CEO", "def:Chairperson", "def:civil servant", "def:decision", "def:Director", "def:drug", "def:fee", "def:Fund", "def:Inspector", "def:Licensing Board", "def:Medical Device", "def:Medicated Cosmetics", "def:Member", "def:OTC", "def:penalty", "def:person", "def:Pension Endowment Fund", "def:pharmaceutical field", "def:pharmacy services", "def:pharmaceutical evaluation", "def:pharmaceutical dossier", "def:prescribed", "def:Prohibitions", "def:regulation", "def:Registration Board", "def:rules", "def:Secretary", "def:Schedule", "def:Therapeutic goods"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "cl:(y)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] }]
def instr_191_defs : List String :=
  ["Act", "Alternative Medicine", "Appellate Board", "Authority", "Biologicals", "Board", "CEO", "Chairperson", "civil servant", "decision", "Director", "drug", "fee", "Fund", "Inspector", "Licensing Board", "Medical Device", "Medicated Cosmetics", "Member", "OTC", "penalty", "person", "Pension Endowment Fund", "pharmaceutical field", "pharmacy services", "pharmaceutical evaluation", "pharmaceutical dossier", "prescribed", "Prohibitions", "regulation", "Registration Board", "rules", "Secretary", "Schedule", "Therapeutic goods"]
def instr_191_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "3", 2), ("body:2", "9", 8), ("body:2", "5", 4), ("body:2", "19", 18), ("body:2", "7", 6), ("body:2", "7", 6), ("body:13", "12", 11), ("body:15", "3", 2)]
def instr_191_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXI-1976", 191), ("body:2", "ACT-LXXI-1973", 102), ("body:7", "ACT-XXXI-1976", 191), ("body:16", "ACT-LXXI-1973", 102), ("body:17", "ACT-XLV-1860", 652), ("body:22", "Chartered Accountants Act, 1961", 962), ("body:28", "Act or the Drugs Act, 1976", 962), ("body:32", "ACT-XXXI-1976", 191), ("body:37", "ACT-LIII-1952", 608), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012", 962), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012", 962)]
def instr_191_defRefs : List (String × String × Nat) :=
  []
def instr_191 : Instr :=
  { code := "ACT-XXI-2012",
    title := "Drug Regulatory Authority Act, 2012",
    year := 2012,
    sections := instr_191_sections,
    defs := instr_191_defs,
    internalRefs := instr_191_internalRefs,
    externalRefs := instr_191_externalRefs,
    defRefs := instr_191_defRefs }
theorem instr_191_internal : internalFaults instr_191 = [] := by decide +kernel
theorem instr_191_omitted : omittedRefFaults instr_191 = [] := by decide +kernel
theorem instr_191_external : externalFaults statuteIndex instr_191 = [("body:22", "Chartered Accountants Act, 1961"), ("body:28", "Act or the Drugs Act, 1976"), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012"), ("body:40", "Drug Regulatory Agency of Pakistan Ordinance, 2012")] := by decide +kernel
theorem instr_191_defrefs : defRefFaults instr_191 = [] := by decide +kernel

-- ACT-XXXI-1976: Drugs Act, 1976
def instr_192_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(vi)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zz)", "def:adulterated drug", "def:Appellate Board", "def:batch", "def:batch number", "def:Central Licensing Board", "def:counterfeit drug", "def:drug", "def:expiry date", "def:expert", "def:generic name", "def:Government Analyst", "def:Inspector", "def:label", "def:labelling", "def:licensing authority", "def:misbranded drug", "def:prescribed", "def:Provincial Quality Control Board", "def:Registration Board", "def:registered drug", "def:rules", "def:Drug Court", "def:sell", "def:spurious drug", "def:storage", "def:sub-standard drug"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "ss:(9)", "ss:(10)", "ss:(11)", "cl:(c)", "cl:(d)", "ss:(12)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(6)"] },
   { ctx := "body", label := "11A", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "expl"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] }]
def instr_192_defs : List String :=
  ["adulterated drug", "Appellate Board", "batch", "batch number", "Central Licensing Board", "counterfeit drug", "drug", "expiry date", "expert", "generic name", "Government Analyst", "Inspector", "label", "labelling", "licensing authority", "misbranded drug", "prescribed", "Provincial Quality Control Board", "Registration Board", "registered drug", "rules", "Drug Court", "sell", "spurious drug", "storage", "sub-standard drug"]
def instr_192_internalRefs : List (String × String × Nat) :=
  [("body:3", "9", 8), ("body:3", "5", 4), ("body:3", "16", 17), ("body:3", "17", 18), ("body:3", "11", 11), ("body:3", "7", 6), ("body:3", "7", 6), ("body:3", "31", 32), ("body:9", "12", 13), ("body:18", "19", 20), ("body:19", "18", 19), ("body:19", "32", 33), ("body:19", "18", 19), ("body:19", "30", 31), ("body:22", "32", 33), ("body:22", "19", 20), ("body:26", "7", 6), ("body:27", "23", 24), ("body:28", "27", 28), ("body:28", "27", 28), ("body:28", "27", 28), ("body:29", "27", 28), ("body:30", "19", 20), ("body:30", "23", 24), ("body:30", "24", 25), ("body:32", "23", 24), ("body:32", "23", 24), ("body:33", "27", 28), ("body:43", "44", 45), ("body:43", "14", 15), ("body:43", "22", 23), ("body:43", "33", 34)]
def instr_192_externalRefs : List (String × String × Nat) :=
  [("body:2", "Dangerous Drugs Act, 1930", 962), ("body:18", "ACT-V-1908", 108), ("body:18", "ACT-V-1898", 109), ("body:30", "ACT-V-1898", 109), ("body:31", "ACT-V-1898", 109), ("body:31", "ACT-V-1898", 109), ("body:31", "ACT-IX-1908", 431), ("body:33", "ACT-IV-1969", 150), ("body:37", "ACT-XLV-1860", 652), ("body:45", "Drugs Act, 1940", 962), ("body:45", "Drugs (Generic Names) Act, 1972", 962), ("body:45", "Drugs Ordinance, 1976", 962), ("body:45", "Drugs Act, 1940", 962), ("body:45", "Drugs Act, 1940", 962)]
def instr_192_defRefs : List (String × String × Nat) :=
  []
def instr_192 : Instr :=
  { code := "ACT-XXXI-1976",
    title := "Drugs Act, 1976",
    year := 1976,
    sections := instr_192_sections,
    defs := instr_192_defs,
    internalRefs := instr_192_internalRefs,
    externalRefs := instr_192_externalRefs,
    defRefs := instr_192_defRefs }
theorem instr_192_internal : internalFaults instr_192 = [] := by decide +kernel
theorem instr_192_omitted : omittedRefFaults instr_192 = [] := by decide +kernel
theorem instr_192_external : externalFaults statuteIndex instr_192 = [("body:2", "Dangerous Drugs Act, 1930"), ("body:45", "Drugs Act, 1940"), ("body:45", "Drugs (Generic Names) Act, 1972"), ("body:45", "Drugs Ordinance, 1976"), ("body:45", "Drugs Act, 1940"), ("body:45", "Drugs Act, 1940")] := by decide +kernel
theorem instr_192_defrefs : defRefFaults instr_192 = [] := by decide +kernel

-- ACT-XVII-1957: Drugs and Medicines (lndemnity) Act, 1957
def instr_193_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_193_defs : List String :=
  []
def instr_193_internalRefs : List (String × String × Nat) :=
  []
def instr_193_externalRefs : List (String × String × Nat) :=
  []
def instr_193_defRefs : List (String × String × Nat) :=
  []
def instr_193 : Instr :=
  { code := "ACT-XVII-1957",
    title := "Drugs and Medicines (lndemnity) Act, 1957",
    year := 1957,
    sections := instr_193_sections,
    defs := instr_193_defs,
    internalRefs := instr_193_internalRefs,
    externalRefs := instr_193_externalRefs,
    defRefs := instr_193_defRefs }
theorem instr_193_internal : internalFaults instr_193 = [] := by decide +kernel
theorem instr_193_omitted : omittedRefFaults instr_193 = [] := by decide +kernel
theorem instr_193_external : externalFaults statuteIndex instr_193 = [] := by decide +kernel
theorem instr_193_defrefs : defRefFaults instr_193 = [] := by decide +kernel

-- ACT-XXIV-2022: Dyslexia Special Measures Act, 2022
def instr_194_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:associated disorders", "def:child", "def:dyslexia", "def:Government", "def:rules", "def:special educator"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_194_defs : List String :=
  ["associated disorders", "child", "dyslexia", "Government", "rules", "special educator"]
def instr_194_internalRefs : List (String × String × Nat) :=
  []
def instr_194_externalRefs : List (String × String × Nat) :=
  []
def instr_194_defRefs : List (String × String × Nat) :=
  []
def instr_194 : Instr :=
  { code := "ACT-XXIV-2022",
    title := "Dyslexia Special Measures Act, 2022",
    year := 2022,
    sections := instr_194_sections,
    defs := instr_194_defs,
    internalRefs := instr_194_internalRefs,
    externalRefs := instr_194_externalRefs,
    defRefs := instr_194_defRefs }
theorem instr_194_internal : internalFaults instr_194 = [] := by decide +kernel
theorem instr_194_omitted : omittedRefFaults instr_194 = [] := by decide +kernel
theorem instr_194_external : externalFaults statuteIndex instr_194 = [] := by decide +kernel
theorem instr_194_defrefs : defRefFaults instr_194 = [] := by decide +kernel

-- ACT-V-2011: Earthquake Reconstruction and Rehabilitation Authority Act, 2011
def instr_195_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:affected areas", "def:Authority", "def:Board", "def:Chairman", "def:Council", "def:Deputy Chairman", "def:ECNEC", "def:fund", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)"] },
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
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_195_defs : List String :=
  ["affected areas", "Authority", "Board", "Chairman", "Council", "Deputy Chairman", "ECNEC", "fund", "regulations", "rules"]
def instr_195_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "8", 7), ("body:2", "15", 14)]
def instr_195_externalRefs : List (String × String × Nat) :=
  [("body:19", "ORD-XLIX-2001", 333), ("body:24", "ACT-XLV-1860", 652), ("body:25", "Industrial Relations Ordinance, 2002", 962)]
def instr_195_defRefs : List (String × String × Nat) :=
  []
def instr_195 : Instr :=
  { code := "ACT-V-2011",
    title := "Earthquake Reconstruction and Rehabilitation Authority Act, 2011",
    year := 2011,
    sections := instr_195_sections,
    defs := instr_195_defs,
    internalRefs := instr_195_internalRefs,
    externalRefs := instr_195_externalRefs,
    defRefs := instr_195_defRefs }
theorem instr_195_internal : internalFaults instr_195 = [] := by decide +kernel
theorem instr_195_omitted : omittedRefFaults instr_195 = [] := by decide +kernel
theorem instr_195_external : externalFaults statuteIndex instr_195 = [("body:25", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_195_defrefs : defRefFaults instr_195 = [] := by decide +kernel

-- ACT-V-1882: Easements Act, 1882
def instr_196_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] }]
def instr_196_defs : List String :=
  []
def instr_196_internalRefs : List (String × String × Nat) :=
  [("body:9", "8", 7), ("body:10", "8", 7), ("body:14", "13", 12), ("body:17", "15", 14), ("body:23", "22", 21), ("body:33", "34", 33), ("body:36", "24", 23), ("body:37", "10", 9), ("body:37", "10", 9), ("body:44", "14", 13), ("body:48", "47", 46), ("body:50", "26", 25), ("body:51", "45", 44), ("body:51", "46", 45), ("body:51", "47", 46)]
def instr_196_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-I-1894", 409), ("body:35", "ACT-I-1877", 826), ("body:47", "ACT-XVI-1908", 770)]
def instr_196_defRefs : List (String × String × Nat) :=
  []
def instr_196 : Instr :=
  { code := "ACT-V-1882",
    title := "Easements Act, 1882",
    year := 1882,
    sections := instr_196_sections,
    defs := instr_196_defs,
    internalRefs := instr_196_internalRefs,
    externalRefs := instr_196_externalRefs,
    defRefs := instr_196_defRefs }
theorem instr_196_internal : internalFaults instr_196 = [] := by decide +kernel
theorem instr_196_omitted : omittedRefFaults instr_196 = [] := by decide +kernel
theorem instr_196_external : externalFaults statuteIndex instr_196 = [] := by decide +kernel
theorem instr_196_defrefs : defRefFaults instr_196 = [] := by decide +kernel

-- ORD-XXIII-1981: Ehtram-e-Ramazan Ordinance, 1981
def instr_197_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:public place"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_197_defs : List String :=
  ["public place"]
def instr_197_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:8", "7", 6), ("body:9", "5", 4), ("body:9", "4", 3)]
def instr_197_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 109), ("body:8", "ACT-V-1898", 109)]
def instr_197_defRefs : List (String × String × Nat) :=
  []
def instr_197 : Instr :=
  { code := "ORD-XXIII-1981",
    title := "Ehtram-e-Ramazan Ordinance, 1981",
    year := 1981,
    sections := instr_197_sections,
    defs := instr_197_defs,
    internalRefs := instr_197_internalRefs,
    externalRefs := instr_197_externalRefs,
    defRefs := instr_197_defRefs }
theorem instr_197_internal : internalFaults instr_197 = [] := by decide +kernel
theorem instr_197_omitted : omittedRefFaults instr_197 = [] := by decide +kernel
theorem instr_197_external : externalFaults statuteIndex instr_197 = [] := by decide +kernel
theorem instr_197_defrefs : defRefFaults instr_197 = [] := by decide +kernel

end PkLaw.Gen
