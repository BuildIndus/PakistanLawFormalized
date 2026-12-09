-- shard-weight: 89359 heavy=false
-- Generated shard pk-acts-17 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-IX-1894, ACT-IV-1974, ACT-VI-2012, ORD-VI-2001, ORD-LII-2000, ACT-IX-1968, ORD-XLV-1960, ACT-XX-1941, ORD-LXXIV-2002, PO-4-1979, ACT-IV-2010, ORD-XCIII-2002, ORD-V-2002, ACT-XII-1992, ACT-XXIII-2021, ACT-X-2014, ACT-XVII-1948, ACT-XIX-1925, ORD-X-1965, ORD-XXXVIII-1962, ACT-V-1920, ORD-XIX-1965, ACT-XXXII-1974, ACT-XVI-1931, ACT-XII-1850, ACT-XVIII-1944, ACT-V-2019-2, ACT-III-1867, ORD-XXI-1944, ACT-XXXVI-2017, ORD-XLVI-1960, ORD-IX-1958, ORD-XV-1958, ACT-VIII-2017, ORD-XXII-2002, ACT-XIII-2016, ACT-LIV-1973, ACT-IV-1872, PO-X-1984, ACT-XXVIII-1973, ORD-XXVII-1971, ORD-XCII-2002, ORD-XIX-1944, ACT-XXV-1941, ACT-XII-1947, ACT-IX-1890, PO-33-1962, ACT-XVII-2011, ACT-XIX-1853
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

-- ACT-IX-1894: Prisons Act, 1894
def instr_718_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:prison", "def:criminal prisoner", "def:convicted criminal prisoner", "def:civil prisoner", "def:remission system", "def:history-ticket", "def:Inspector-General", "def:Deputy Inspector-General", "def:Medical Subordinate", "def:prohibited article"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "prov", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)"] },
   { ctx := "body", label := "60", omitted := true, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] }]
def instr_718_defs : List String :=
  ["prison", "criminal prisoner", "convicted criminal prisoner", "civil prisoner", "remission system", "history-ticket", "Inspector-General", "Deputy Inspector-General", "Medical Subordinate", "prohibited article"]
def instr_718_internalRefs : List (String × String × Nat) :=
  [("body:12", "59", 58), ("body:18", "12", 11), ("body:43", "42", 41), ("body:44", "42", 41), ("body:45", "59", 58), ("body:47", "46", 45), ("body:48", "46", 45), ("body:48", "47", 46), ("body:50", "46", 45), ("body:50", "12", 11), ("body:51", "12", 11), ("body:52", "46", 45), ("body:59", "28", 27), ("body:61", "59", 58)]
def instr_718_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-III-1900", 716), ("body:23", "ACT-XLV-1860", 652), ("body:59", "ACT-XLV-1860", 652), ("body:59", "ACT-V-1898", 109)]
def instr_718_defRefs : List (String × String × Nat) :=
  []
def instr_718 : Instr :=
  { code := "ACT-IX-1894",
    title := "Prisons Act, 1894",
    year := 1894,
    sections := instr_718_sections,
    defs := instr_718_defs,
    internalRefs := instr_718_internalRefs,
    externalRefs := instr_718_externalRefs,
    defRefs := instr_718_defRefs }
theorem instr_718_internal : internalFaults instr_718 = [] := by decide +kernel
theorem instr_718_omitted : omittedRefFaults instr_718 = [] := by decide +kernel
theorem instr_718_external : externalFaults statuteIndex instr_718 = [] := by decide +kernel
theorem instr_718_defrefs : defRefFaults instr_718 = [] := by decide +kernel

-- ACT-IV-1974: Private Military Organizations (Abolition and Prohibition) Act, 1973
def instr_719_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_719_defs : List String :=
  []
def instr_719_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:3", "2", 1)]
def instr_719_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_719_defRefs : List (String × String × Nat) :=
  []
def instr_719 : Instr :=
  { code := "ACT-IV-1974",
    title := "Private Military Organizations (Abolition and Prohibition) Act, 1973",
    year := 1973,
    sections := instr_719_sections,
    defs := instr_719_defs,
    internalRefs := instr_719_internalRefs,
    externalRefs := instr_719_externalRefs,
    defRefs := instr_719_defRefs }
theorem instr_719_internal : internalFaults instr_719 = [] := by decide +kernel
theorem instr_719_omitted : omittedRefFaults instr_719 = [] := by decide +kernel
theorem instr_719_external : externalFaults statuteIndex instr_719 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_719_defrefs : defRefFaults instr_719 = [] := by decide +kernel

-- ACT-VI-2012: Private Power and Infrastructure Board Act, 2012
def instr_720_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:Alternative or renewable energy", "def:Board", "def:Chairman", "def:Fund", "def:institute", "def:Managing Director", "def:member", "def:organization", "def:person", "def:prescribed", "def:Prime Minister", "def:private power", "def:property", "def:Public Sector Power Projects", "def:regulations", "def:rules", "def:sponsor", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(ba)", "cl:(bb)", "cl:(bc)", "cl:(bd)", "cl:(be)", "cl:(bf)", "cl:(bg)", "cl:(bh)", "cl:(bi)", "cl:(bj)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "5B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] }]
def instr_720_defs : List String :=
  ["Alternative or renewable energy", "Board", "Chairman", "Fund", "institute", "Managing Director", "member", "organization", "person", "prescribed", "Prime Minister", "private power", "property", "Public Sector Power Projects", "regulations", "rules", "sponsor", "staff"]
def instr_720_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 15), ("body:2", "7", 8), ("body:2", "6", 7), ("body:2", "7", 8), ("body:2", "24", 25), ("body:2", "23", 24), ("body:5", "11", 12), ("body:7", "9", 10), ("body:29", "7", 8), ("body:29", "7", 8)]
def instr_720_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 652), ("body:29", "ACT-LXXI-1973", 102), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "ACT-LXXI-1973", 102), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Private Power Infrastructure Board (Amendment) Act, 2021", 962), ("body:31", "ORD-XLIX-2001", 333), ("body:33", "Energy Development Board Act, 2010", 962)]
def instr_720_defRefs : List (String × String × Nat) :=
  []
def instr_720 : Instr :=
  { code := "ACT-VI-2012",
    title := "Private Power and Infrastructure Board Act, 2012",
    year := 2012,
    sections := instr_720_sections,
    defs := instr_720_defs,
    internalRefs := instr_720_internalRefs,
    externalRefs := instr_720_externalRefs,
    defRefs := instr_720_defRefs }
theorem instr_720_internal : internalFaults instr_720 = [] := by decide +kernel
theorem instr_720_omitted : omittedRefFaults instr_720 = [] := by decide +kernel
theorem instr_720_external : externalFaults statuteIndex instr_720 = [("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Private Power Infrastructure Board (Amendment) Act, 2021"), ("body:33", "Energy Development Board Act, 2010")] := by decide +kernel
theorem instr_720_defrefs : defRefFaults instr_720 = [] := by decide +kernel

-- ORD-VI-2001: Private Security Companies Ordinance, 2001
def instr_721_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:company", "def:Competent Authority", "def:licence", "def:licensee", "def:Licensing Officer", "def:private security company", "def:prescribed", "def:security guard"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_721_defs : List String :=
  ["company", "Competent Authority", "licence", "licensee", "Licensing Officer", "private security company", "prescribed", "security guard"]
def instr_721_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5), ("body:11", "10", 9), ("body:15", "14", 13)]
def instr_721_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:6", "Companies Ordinance 1984", 962), ("body:17", "ACT-V-1898", 109), ("body:21", "ACT-IV-1974", 718)]
def instr_721_defRefs : List (String × String × Nat) :=
  []
def instr_721 : Instr :=
  { code := "ORD-VI-2001",
    title := "Private Security Companies Ordinance, 2001",
    year := 2001,
    sections := instr_721_sections,
    defs := instr_721_defs,
    internalRefs := instr_721_internalRefs,
    externalRefs := instr_721_externalRefs,
    defRefs := instr_721_defRefs }
theorem instr_721_internal : internalFaults instr_721 = [] := by decide +kernel
theorem instr_721_omitted : omittedRefFaults instr_721 = [] := by decide +kernel
theorem instr_721_external : externalFaults statuteIndex instr_721 = [("body:2", "Companies Ordinance, 1984"), ("body:6", "Companies Ordinance 1984")] := by decide +kernel
theorem instr_721_defrefs : defRefFaults instr_721 = [] := by decide +kernel

-- ORD-LII-2000: Privatization Commission Ordinance, 2000
def instr_722_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "def:Board", "def:Chairman", "def:Commission", "def:Commission Account", "def:member", "def:person", "def:prescribed", "def:privatization", "def:Privatisation Fund", "def:privatisation proceeds", "def:property", "def:regulations", "def:regulatory authority", "def:rules", "def:Secretary", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] }]
def instr_722_defs : List String :=
  ["Board", "Chairman", "Commission", "Commission Account", "member", "person", "prescribed", "privatization", "Privatisation Fund", "privatisation proceeds", "property", "regulations", "regulatory authority", "rules", "Secretary", "staff"]
def instr_722_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "14", 13), ("body:2", "16", 15), ("body:2", "41", 40), ("body:2", "40", 39), ("body:3", "7", 6), ("body:3", "7", 6), ("body:3", "7", 6)]
def instr_722_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Telecommunication (Re-Organisation) Act, 1996", 962), ("body:2", "ACT-XL-1997", 772), ("body:2", "ORD-I-2000", 544), ("body:3", "ACT-LXXI-1973", 102), ("body:3", "ACT-LXXI-1973", 102), ("body:10", "ACT-LXXI-1973", 102), ("body:12", "ACT-XLV-1860", 652), ("body:18", "ACT-II-1882", 882), ("body:28", "ACT-V-1908", 108), ("body:28", "ACT-V-1898", 109), ("body:31", "Privatization Commission (Amendment) Act, 2023", 962)]
def instr_722_defRefs : List (String × String × Nat) :=
  []
def instr_722 : Instr :=
  { code := "ORD-LII-2000",
    title := "Privatization Commission Ordinance, 2000",
    year := 2000,
    sections := instr_722_sections,
    defs := instr_722_defs,
    internalRefs := instr_722_internalRefs,
    externalRefs := instr_722_externalRefs,
    defRefs := instr_722_defRefs }
theorem instr_722_internal : internalFaults instr_722 = [] := by decide +kernel
theorem instr_722_omitted : omittedRefFaults instr_722 = [] := by decide +kernel
theorem instr_722_external : externalFaults statuteIndex instr_722 = [("body:2", "Pakistan Telecommunication (Re-Organisation) Act, 1996"), ("body:31", "Privatization Commission (Amendment) Act, 2023")] := by decide +kernel
theorem instr_722_defrefs : defRefFaults instr_722 = [] := by decide +kernel

-- ACT-IX-1968: Privy Purses (Charged Expenditure) Act, 1968
def instr_723_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_723_defs : List String :=
  []
def instr_723_internalRefs : List (String × String × Nat) :=
  []
def instr_723_externalRefs : List (String × String × Nat) :=
  []
def instr_723_defRefs : List (String × String × Nat) :=
  []
def instr_723 : Instr :=
  { code := "ACT-IX-1968",
    title := "Privy Purses (Charged Expenditure) Act, 1968",
    year := 1968,
    sections := instr_723_sections,
    defs := instr_723_defs,
    internalRefs := instr_723_internalRefs,
    externalRefs := instr_723_externalRefs,
    defRefs := instr_723_defRefs }
theorem instr_723_internal : internalFaults instr_723 = [] := by decide +kernel
theorem instr_723_omitted : omittedRefFaults instr_723 = [] := by decide +kernel
theorem instr_723_external : externalFaults statuteIndex instr_723 = [] := by decide +kernel
theorem instr_723_defrefs : defRefFaults instr_723 = [] := by decide +kernel

-- ORD-XLV-1960: Probation of Offenders Ordinance, 1960
def instr_724_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Code", "def:Court", "def:Officer-in-charge", "def:probation officer", "def:probation order", "def:Probation Department"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "prov", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_724_defs : List String :=
  ["Code", "Court", "Officer-in-charge", "probation officer", "probation order", "Probation Department"]
def instr_724_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "5", 4), ("body:3", "4", 3), ("body:3", "5", 4), ("body:6", "4", 3), ("body:6", "5", 4), ("body:7", "5", 4), ("body:7", "5", 4), ("body:7", "6", 5), ("body:8", "4", 3), ("body:8", "5", 4), ("body:10", "5", 4), ("body:11", "4", 3), ("body:11", "5", 4), ("body:13", "5", 4)]
def instr_724_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:5", "ACT-XLV-1860", 652), ("body:17", "ACT-VIII-1897", 766), ("body:17", "Punjab Borstal Act, 1926", 962), ("body:17", "Punjab Children Ordinance, 1983", 962), ("body:17", "Punjab Youthful Offenders Ordinance, 1983", 962), ("body:17", "Sind Children Act, 1955", 962)]
def instr_724_defRefs : List (String × String × Nat) :=
  []
def instr_724 : Instr :=
  { code := "ORD-XLV-1960",
    title := "Probation of Offenders Ordinance, 1960",
    year := 1960,
    sections := instr_724_sections,
    defs := instr_724_defs,
    internalRefs := instr_724_internalRefs,
    externalRefs := instr_724_externalRefs,
    defRefs := instr_724_defRefs }
theorem instr_724_internal : internalFaults instr_724 = [] := by decide +kernel
theorem instr_724_omitted : omittedRefFaults instr_724 = [] := by decide +kernel
theorem instr_724_external : externalFaults statuteIndex instr_724 = [("body:17", "Punjab Borstal Act, 1926"), ("body:17", "Punjab Children Ordinance, 1983"), ("body:17", "Punjab Youthful Offenders Ordinance, 1983"), ("body:17", "Sind Children Act, 1955")] := by decide +kernel
theorem instr_724_defrefs : defRefFaults instr_724 = [] := by decide +kernel

-- ACT-XX-1941: Professions Tax Limitation Act, 1941
def instr_725_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_725_defs : List String :=
  []
def instr_725_internalRefs : List (String × String × Nat) :=
  []
def instr_725_externalRefs : List (String × String × Nat) :=
  [("body:3", "Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_725_defRefs : List (String × String × Nat) :=
  []
def instr_725 : Instr :=
  { code := "ACT-XX-1941",
    title := "Professions Tax Limitation Act, 1941",
    year := 1941,
    sections := instr_725_sections,
    defs := instr_725_defs,
    internalRefs := instr_725_internalRefs,
    externalRefs := instr_725_externalRefs,
    defRefs := instr_725_defRefs }
theorem instr_725_internal : internalFaults instr_725 = [] := by decide +kernel
theorem instr_725_omitted : omittedRefFaults instr_725 = [] := by decide +kernel
theorem instr_725_external : externalFaults statuteIndex instr_725 = [("body:3", "Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_725_defrefs : defRefFaults instr_725 = [] := by decide +kernel

-- ORD-LXXIV-2002: Prohibitation of Smoking and Protection of Non-Smokers Health Ordinance, 2002
def instr_726_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:advertisement", "def:authorized officer", "def:place of public work or use", "def:promotion", "def:public service vehicle", "def:rule", "def:smoking"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] }]
def instr_726_defs : List String :=
  ["advertisement", "authorized officer", "place of public work or use", "promotion", "public service vehicle", "rule", "smoking"]
def instr_726_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2), ("body:11", "5", 4), ("body:11", "6", 5), ("body:11", "10", 9), ("body:11", "7", 6), ("body:11", "8", 7), ("body:11", "9", 8)]
def instr_726_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 738), ("body:4", "ACT-XLV-1860", 652), ("body:6", "ORD-XIX-1965", 738), ("body:13", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109)]
def instr_726_defRefs : List (String × String × Nat) :=
  []
def instr_726 : Instr :=
  { code := "ORD-LXXIV-2002",
    title := "Prohibitation of Smoking and Protection of Non-Smokers Health Ordinance, 2002",
    year := 2002,
    sections := instr_726_sections,
    defs := instr_726_defs,
    internalRefs := instr_726_internalRefs,
    externalRefs := instr_726_externalRefs,
    defRefs := instr_726_defRefs }
theorem instr_726_internal : internalFaults instr_726 = [] := by decide +kernel
theorem instr_726_omitted : omittedRefFaults instr_726 = [] := by decide +kernel
theorem instr_726_external : externalFaults statuteIndex instr_726 = [] := by decide +kernel
theorem instr_726_defrefs : defRefFaults instr_726 = [] := by decide +kernel

-- PO-4-1979: Prohibition (Enforcement of Hadd) Order, 1979
def instr_727_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:adult", "def:authorised medical officer", "def:bottling", "def:buying", "def:Collector", "def:had", "def:intoxicant", "def:intoxicating liquor", "def:manufacture", "def:place", "def:Prohibition Officer", "def:public place", "def:rectification", "def:selling", "def:ta'zir", "def:transport"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] }]
def instr_727_defs : List String :=
  ["adult", "authorised medical officer", "bottling", "buying", "Collector", "had", "intoxicant", "intoxicating liquor", "manufacture", "place", "Prohibition Officer", "public place", "rectification", "selling", "ta'zir", "transport"]
def instr_727_internalRefs : List (String × String × Nat) :=
  []
def instr_727_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109), ("body:26", "ACT-XLV-1860", 652), ("body:26", "ACT-XLV-1860", 652), ("body:27", "ACT-V-1898", 109), ("body:27", "ACT-V-1898", 109), ("body:33", "Prohibition Act, 1977", 962), ("body:33", "Balochistan Prohibition Ordinance, 1978", 962), ("body:33", "North-West Frontier Province Prohibition Ordinance, 1978", 962), ("body:33", "Punjab Prohibition Ordinance, 1978", 962), ("body:33", "Sind Prohibition Ordinance, 1978", 962), ("sch1:4", "Dangerous Drugs Act, 1930", 962)]
def instr_727_defRefs : List (String × String × Nat) :=
  []
def instr_727 : Instr :=
  { code := "PO-4-1979",
    title := "Prohibition (Enforcement of Hadd) Order, 1979",
    year := 1979,
    sections := instr_727_sections,
    defs := instr_727_defs,
    internalRefs := instr_727_internalRefs,
    externalRefs := instr_727_externalRefs,
    defRefs := instr_727_defRefs }
theorem instr_727_internal : internalFaults instr_727 = [] := by decide +kernel
theorem instr_727_omitted : omittedRefFaults instr_727 = [] := by decide +kernel
theorem instr_727_external : externalFaults statuteIndex instr_727 = [("body:33", "Prohibition Act, 1977"), ("body:33", "Balochistan Prohibition Ordinance, 1978"), ("body:33", "North-West Frontier Province Prohibition Ordinance, 1978"), ("body:33", "Punjab Prohibition Ordinance, 1978"), ("body:33", "Sind Prohibition Ordinance, 1978"), ("sch1:4", "Dangerous Drugs Act, 1930")] := by decide +kernel
theorem instr_727_defrefs : defRefFaults instr_727 = [] := by decide +kernel

-- ACT-IV-2010: Protection Against Harassment of Women at the Work Place Act, 2010
def instr_728_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "def:accused", "def:CBA", "def:Code", "def:Competent Authority", "def:complainant", "def:employee", "def:harassment", "def:Inquiry Committee", "def:management", "def:Ombudsperson", "def:organization", "def:workplace"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "scl:(i)", "scl:(ii)", "cl:(da)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_728_defs : List String :=
  ["accused", "CBA", "Code", "Competent Authority", "complainant", "employee", "harassment", "Inquiry Committee", "management", "Ombudsperson", "organization", "workplace"]
def instr_728_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "7", 6), ("body:5", "4", 3), ("body:6", "7", 6), ("body:9", "8", 7), ("body:10", "4", 3), ("body:11", "3", 2), ("body:11", "4", 3)]
def instr_728_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Act, 2008", 962), ("body:2", "ACT-XIX-2017", 113), ("body:10", "ACT-V-1908", 108)]
def instr_728_defRefs : List (String × String × Nat) :=
  []
def instr_728 : Instr :=
  { code := "ACT-IV-2010",
    title := "Protection Against Harassment of Women at the Work Place Act, 2010",
    year := 2010,
    sections := instr_728_sections,
    defs := instr_728_defs,
    internalRefs := instr_728_internalRefs,
    externalRefs := instr_728_externalRefs,
    defRefs := instr_728_defRefs }
theorem instr_728_internal : internalFaults instr_728 = [] := by decide +kernel
theorem instr_728_omitted : omittedRefFaults instr_728 = [] := by decide +kernel
theorem instr_728_external : externalFaults statuteIndex instr_728 = [("body:2", "Industrial Relations Act, 2008")] := by decide +kernel
theorem instr_728_defrefs : defRefFaults instr_728 = [] := by decide +kernel

-- ORD-XCIII-2002: Protection of Breast Feeding and Child Nutrition Ordinance, 2002
def instr_729_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:infant", "def:advertising", "def:Board", "def:container", "def:designated product", "def:complementary food", "def:infant-formula", "def:feeding bottle", "def:nipple shield", "def:pacifier", "def:follow-up formula", "def:distributor", "def:health care facility", "def:health professional", "def:health worker", "def:Inspector", "def:label", "def:manufacturer", "def:market", "def:person", "def:prescribed", "def:promotion", "def:Provincial Committee", "def:rules", "def:sample"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_729_defs : List String :=
  ["infant", "advertising", "Board", "container", "designated product", "complementary food", "infant-formula", "feeding bottle", "nipple shield", "pacifier", "follow-up formula", "distributor", "health care facility", "health professional", "health worker", "Inspector", "label", "manufacturer", "market", "person", "prescribed", "promotion", "Provincial Committee", "rules", "sample"]
def instr_729_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "12", 12), ("body:2", "3", 2), ("body:7", "8", 7), ("body:10", "9", 8), ("body:15", "13", 13), ("body:17", "8", 7), ("body:17", "11", 11)]
def instr_729_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-IX-1908", 431), ("body:16", "Medical and Dental Council Ordinance, 1962", 962)]
def instr_729_defRefs : List (String × String × Nat) :=
  []
def instr_729 : Instr :=
  { code := "ORD-XCIII-2002",
    title := "Protection of Breast Feeding and Child Nutrition Ordinance, 2002",
    year := 2002,
    sections := instr_729_sections,
    defs := instr_729_defs,
    internalRefs := instr_729_internalRefs,
    externalRefs := instr_729_externalRefs,
    defRefs := instr_729_defRefs }
theorem instr_729_internal : internalFaults instr_729 = [] := by decide +kernel
theorem instr_729_omitted : omittedRefFaults instr_729 = [] := by decide +kernel
theorem instr_729_external : externalFaults statuteIndex instr_729 = [("body:16", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_729_defrefs : defRefFaults instr_729 = [] := by decide +kernel

-- ORD-V-2002: Protection of Communal Properties of Minorities Ordinance, 2001
def instr_730_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Commission", "def:Property"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_730_defs : List String :=
  ["Commission", "Property"]
def instr_730_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2)]
def instr_730_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XIII-1975", 224)]
def instr_730_defRefs : List (String × String × Nat) :=
  []
def instr_730 : Instr :=
  { code := "ORD-V-2002",
    title := "Protection of Communal Properties of Minorities Ordinance, 2001",
    year := 2001,
    sections := instr_730_sections,
    defs := instr_730_defs,
    internalRefs := instr_730_internalRefs,
    externalRefs := instr_730_externalRefs,
    defRefs := instr_730_defRefs }
theorem instr_730_internal : internalFaults instr_730 = [] := by decide +kernel
theorem instr_730_omitted : omittedRefFaults instr_730 = [] := by decide +kernel
theorem instr_730_external : externalFaults statuteIndex instr_730 = [] := by decide +kernel
theorem instr_730_defrefs : defRefFaults instr_730 = [] := by decide +kernel

-- ACT-XII-1992: Protection of Economic Reforms Act, 1992
def instr_731_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Government", "def:economic reforms"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] }]
def instr_731_defs : List String :=
  ["Government", "economic reforms"]
def instr_731_internalRefs : List (String × String × Nat) :=
  []
def instr_731_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-1947", 276), ("body:3", "ACT-IV-1969", 150), ("body:3", "Income Tax Ordinance, 1979", 962), ("body:4", "Foreign Exchange Regulations Act, 1947", 962), ("sch1:1", "Income Tax Ordinance, 1979", 962), ("sch1:2", "ACT-IV-1969", 150)]
def instr_731_defRefs : List (String × String × Nat) :=
  []
def instr_731 : Instr :=
  { code := "ACT-XII-1992",
    title := "Protection of Economic Reforms Act, 1992",
    year := 1992,
    sections := instr_731_sections,
    defs := instr_731_defs,
    internalRefs := instr_731_internalRefs,
    externalRefs := instr_731_externalRefs,
    defRefs := instr_731_defRefs }
theorem instr_731_internal : internalFaults instr_731 = [] := by decide +kernel
theorem instr_731_omitted : omittedRefFaults instr_731 = [] := by decide +kernel
theorem instr_731_external : externalFaults statuteIndex instr_731 = [("body:3", "Income Tax Ordinance, 1979"), ("body:4", "Foreign Exchange Regulations Act, 1947"), ("sch1:1", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_731_defrefs : defRefFaults instr_731 = [] := by decide +kernel

-- ACT-XXIII-2021: Protection of Journalists and Media Professionals Act, 2021
def instr_732_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "def:Act", "def:Authority", "def:Commission", "def:Compensation", "def:Constitution", "def:Federal Ombudsman", "def:Government", "def:Harassment", "def:Intimidation", "def:Journalist", "def:Media professional", "def:Media owner", "def:Non-journalist", "def:Sources", "def:Schedule", "def:Torture"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] }]
def instr_732_defs : List String :=
  ["Act", "Authority", "Commission", "Compensation", "Constitution", "Federal Ombudsman", "Government", "Harassment", "Intimidation", "Journalist", "Media professional", "Media owner", "Non-journalist", "Sources", "Schedule", "Torture"]
def instr_732_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:5", "5", 4), ("body:7", "7", 6), ("body:8", "2", 1), ("body:8", "8", 7), ("body:9", "9", 8), ("body:11", "11", 10)]
def instr_732_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XVI-2020", 421), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Harassment Against Women at Workplace Act, 2012", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:3", "the Constitution", 962), ("body:20", "ACT-V-1908", 108), ("body:20", "ACT-XLV-1860", 652), ("body:20", "ACT-V-1898", 109), ("body:20", "ACT-V-1898", 109), ("body:20", "ACT-XLV-1860", 652)]
def instr_732_defRefs : List (String × String × Nat) :=
  []
def instr_732 : Instr :=
  { code := "ACT-XXIII-2021",
    title := "Protection of Journalists and Media Professionals Act, 2021",
    year := 2021,
    sections := instr_732_sections,
    defs := instr_732_defs,
    internalRefs := instr_732_internalRefs,
    externalRefs := instr_732_externalRefs,
    defRefs := instr_732_defRefs }
theorem instr_732_internal : internalFaults instr_732 = [] := by decide +kernel
theorem instr_732_omitted : omittedRefFaults instr_732 = [] := by decide +kernel
theorem instr_732_external : externalFaults statuteIndex instr_732 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Harassment Against Women at Workplace Act, 2012"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_732_defrefs : defRefFaults instr_732 = [] := by decide +kernel

-- ACT-X-2014: Protection of Pakistan Act, 2014
def instr_733_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:armed forces", "def:civil armed forces", "def:Code", "def:enemy alien", "def:Government", "def:militant", "def:Police", "def:Preparing to commit a scheduled offence", "def:Prosecuting agency", "def:Prosecutor General", "def:Schedule", "def:Scheduled offence", "def:Special Court", "def:Special Judicial Magistrate"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "prov", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "prov", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_733_defs : List String :=
  ["armed forces", "civil armed forces", "Code", "enemy alien", "Government", "militant", "Police", "Preparing to commit a scheduled offence", "Prosecuting agency", "Prosecutor General", "Schedule", "Scheduled offence", "Special Court", "Special Judicial Magistrate"]
def instr_733_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "8", 7), ("body:2", "8", 7), ("body:5", "3", 2), ("body:5", "2", 1), ("body:5", "15", 14), ("body:6", "5", 4), ("body:6", "9", 8)]
def instr_733_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-II-1951", 591), ("body:2", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "Protection of Pakistan (Amendment) Ordinance, 2014", 962), ("body:7", "PO-X-1984", 755), ("body:9", "the Constitution", 962), ("body:14", "ACT-V-1898", 109), ("body:16", "ACT-XLV-1860", 652)]
def instr_733_defRefs : List (String × String × Nat) :=
  []
def instr_733 : Instr :=
  { code := "ACT-X-2014",
    title := "Protection of Pakistan Act, 2014",
    year := 2014,
    sections := instr_733_sections,
    defs := instr_733_defs,
    internalRefs := instr_733_internalRefs,
    externalRefs := instr_733_externalRefs,
    defRefs := instr_733_defRefs }
theorem instr_733_internal : internalFaults instr_733 = [] := by decide +kernel
theorem instr_733_omitted : omittedRefFaults instr_733 = [] := by decide +kernel
theorem instr_733_external : externalFaults statuteIndex instr_733 = [("body:2", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "Protection of Pakistan (Amendment) Ordinance, 2014"), ("body:9", "the Constitution")] := by decide +kernel
theorem instr_733_defrefs : defRefFaults instr_733 = [] := by decide +kernel

-- ACT-XVII-1948: Protection of Ports (Special Measures) Act, 1948
def instr_734_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:port", "def:protected area"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_734_defs : List String :=
  ["port", "protected area"]
def instr_734_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3)]
def instr_734_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-1908", 695)]
def instr_734_defRefs : List (String × String × Nat) :=
  []
def instr_734 : Instr :=
  { code := "ACT-XVII-1948",
    title := "Protection of Ports (Special Measures) Act, 1948",
    year := 1948,
    sections := instr_734_sections,
    defs := instr_734_defs,
    internalRefs := instr_734_internalRefs,
    externalRefs := instr_734_externalRefs,
    defRefs := instr_734_defRefs }
theorem instr_734_internal : internalFaults instr_734 = [] := by decide +kernel
theorem instr_734_omitted : omittedRefFaults instr_734 = [] := by decide +kernel
theorem instr_734_external : externalFaults statuteIndex instr_734 = [] := by decide +kernel
theorem instr_734_defrefs : defRefFaults instr_734 = [] := by decide +kernel

-- ACT-XIX-1925: Provident Funds Act, 1925
def instr_735_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "def:compulsory deposit", "def:contribution", "def:contributory Provident Fund", "def:dependant", "def:Government Provident Fund", "def:Provident Fund", "def:Railway administration", "def:Railway Provident Fund"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "40", omitted := false, subs := [] },
   { ctx := "sch1", label := "41", omitted := false, subs := [] },
   { ctx := "sch1", label := "42", omitted := false, subs := [] }]
def instr_735_defs : List String :=
  ["compulsory deposit", "contribution", "contributory Provident Fund", "dependant", "Government Provident Fund", "Provident Fund", "Railway administration", "Railway Provident Fund"]
def instr_735_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "6", 5)]
def instr_735_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1920", 737), ("body:4", "ACT-XXXIX-1925", 838), ("body:5", "ACT-XXXIX-1925", 838), ("body:5", "Provident Funds (Amendment) Act, 1946", 962), ("body:8", "ACT-IX-1914", 436), ("body:8", "the Constitution", 962), ("body:8", "ACT-XXI-1860", 819)]
def instr_735_defRefs : List (String × String × Nat) :=
  []
def instr_735 : Instr :=
  { code := "ACT-XIX-1925",
    title := "Provident Funds Act, 1925",
    year := 1925,
    sections := instr_735_sections,
    defs := instr_735_defs,
    internalRefs := instr_735_internalRefs,
    externalRefs := instr_735_externalRefs,
    defRefs := instr_735_defRefs }
theorem instr_735_internal : internalFaults instr_735 = [] := by decide +kernel
theorem instr_735_omitted : omittedRefFaults instr_735 = [] := by decide +kernel
theorem instr_735_external : externalFaults statuteIndex instr_735 = [("body:5", "Provident Funds (Amendment) Act, 1946"), ("body:8", "the Constitution")] := by decide +kernel
theorem instr_735_defrefs : defRefFaults instr_735 = [] := by decide +kernel

-- ORD-X-1965: Provincial Employees' Social Security Ordinance, 1965
def instr_736_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(25a)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "def:appointed day", "def:Chairman", "def:Commissioner", "def:confinement", "def:contribution", "def:dependent", "def:disablement", "def:domestic servant", "def:employee", "def:employer", "def:employment injury", "def:establishment", "def:Fund", "def:Governing Body", "def:Government", "def:industry", "def:Institution", "def:Medical Advisor", "def:medical board", "def:medical practitioner", "def:Member", "def:prescribed", "def:registered Trade Union", "def:regulations", "def:rules", "def:secured person", "def:Self-Assessment Scheme", "def:sickness", "def:Social Security Area", "def:Social Security Court", "def:wages", "def:week"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "54A", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "55A", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xvi)", "cl:(xvii)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] }]
def instr_736_defs : List String :=
  ["appointed day", "Chairman", "Commissioner", "confinement", "contribution", "dependent", "disablement", "domestic servant", "employee", "employer", "employment injury", "establishment", "Fund", "Governing Body", "Government", "industry", "Institution", "Medical Advisor", "medical board", "medical practitioner", "Member", "prescribed", "registered Trade Union", "regulations", "rules", "secured person", "Self-Assessment Scheme", "sickness", "Social Security Area", "Social Security Court", "wages", "week"]
def instr_736_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "3", 2), ("body:2", "15", 14), ("body:2", "17", 16), ("body:2", "60", 63), ("body:9", "5", 4), ("body:22", "21", 21), ("body:22", "20A", 20), ("body:23", "20", 19), ("body:29", "28", 28), ("body:31", "28", 28), ("body:31", "70", 73), ("body:31", "70", 73), ("body:38", "36", 36), ("body:44", "45", 46), ("body:51", "35", 35), ("body:51", "36", 36), ("body:51", "39", 40), ("body:54A", "35", 35), ("body:54A", "36", 36), ("body:54A", "37", 37), ("body:54A", "39", 40), ("body:54A", "40", 41), ("body:54A", "41", 42), ("body:54A", "42", 43), ("body:54A", "43", 44), ("body:55A", "45", 46), ("body:56", "17", 16), ("body:58", "57", 60), ("body:59", "57", 60), ("body:59", "58", 61), ("body:61", "57", 60), ("body:61", "58", 61), ("body:66", "23", 23), ("body:66", "70", 73), ("body:70", "1", 0), ("body:70", "26", 26), ("body:70", "20", 19), ("body:71", "2", 1), ("body:71", "2", 1), ("body:79", "23", 23), ("body:79", "26", 26), ("body:80", "17", 16), ("body:80", "35", 35), ("body:80", "36", 36), ("body:80", "39", 40), ("body:80", "22", 22)]
def instr_736_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Unions Act, 1926", 962), ("body:2", "Industrial Disputes Ordinance, 1959", 962), ("body:2", "ORD-XXXIX-1961", 472), ("body:50", "ACT-II-1899", 829), ("body:62", "ACT-V-1898", 109), ("body:64", "ACT-IX-1908", 431), ("body:75", "ACT-XLV-1860", 652), ("body:81", "ACT-VIII-1923", 958), ("body:81", "ACT-XXIV-1938", 206), ("body:81", "ACT-XIX-1941", 470), ("body:81", "ORD-XXXII-1958", 928), ("body:82", "ORD-XXII-1962", 205)]
def instr_736_defRefs : List (String × String × Nat) :=
  []
def instr_736 : Instr :=
  { code := "ORD-X-1965",
    title := "Provincial Employees' Social Security Ordinance, 1965",
    year := 1965,
    sections := instr_736_sections,
    defs := instr_736_defs,
    internalRefs := instr_736_internalRefs,
    externalRefs := instr_736_externalRefs,
    defRefs := instr_736_defRefs }
theorem instr_736_internal : internalFaults instr_736 = [] := by decide +kernel
theorem instr_736_omitted : omittedRefFaults instr_736 = [] := by decide +kernel
theorem instr_736_external : externalFaults statuteIndex instr_736 = [("body:2", "Trade Unions Act, 1926"), ("body:2", "Industrial Disputes Ordinance, 1959")] := by decide +kernel
theorem instr_736_defrefs : defRefFaults instr_736 = [] := by decide +kernel

-- ORD-XXXVIII-1962: Provincial Industrial Development Corporation (West Pakistan) Ordinance, 1962
def instr_737_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Board", "def:Chairman", "def:Corporation", "def:Director", "def:Government", "def:Minerals", "def:prescribed", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "expl"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "15A", omitted := true, subs := [] },
   { ctx := "body", label := "15B", omitted := false, subs := [] },
   { ctx := "body", label := "15C", omitted := true, subs := [] },
   { ctx := "body", label := "15D", omitted := true, subs := [] },
   { ctx := "body", label := "15E", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15F", omitted := true, subs := [] },
   { ctx := "body", label := "15G", omitted := true, subs := [] },
   { ctx := "body", label := "15H", omitted := true, subs := [] },
   { ctx := "body", label := "15I", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "14", omitted := false, subs := [] }]
def instr_737_defs : List String :=
  ["Board", "Chairman", "Corporation", "Director", "Government", "Minerals", "prescribed", "regulations", "rules"]
def instr_737_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "6", 5), ("body:6", "15", 15), ("body:6", "9", 8), ("body:7", "5", 4), ("body:8", "6", 5), ("body:8", "7", 6), ("body:15E", "15", 15), ("body:19", "5", 4), ("body:21A", "18", 27), ("body:21A", "19", 28), ("body:24", "15", 15)]
def instr_737_externalRefs : List (String × String × Nat) :=
  [("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:15", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:15", "Companies Act, 1913", 962), ("body:15", "Companies Act, 1913", 962), ("body:15I", "Books Evidence Act, 1891", 962), ("body:17", "ACT-II-1882", 882), ("body:19", "Chartered Accountants Ordinance, 1961", 962), ("body:22", "ACT-XLV-1860", 652)]
def instr_737_defRefs : List (String × String × Nat) :=
  []
def instr_737 : Instr :=
  { code := "ORD-XXXVIII-1962",
    title := "Provincial Industrial Development Corporation (West Pakistan) Ordinance, 1962",
    year := 1962,
    sections := instr_737_sections,
    defs := instr_737_defs,
    internalRefs := instr_737_internalRefs,
    externalRefs := instr_737_externalRefs,
    defRefs := instr_737_defRefs }
theorem instr_737_internal : internalFaults instr_737 = [] := by decide +kernel
theorem instr_737_omitted : omittedRefFaults instr_737 = [] := by decide +kernel
theorem instr_737_external : externalFaults statuteIndex instr_737 = [("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:15", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:15", "Companies Act, 1913"), ("body:15", "Companies Act, 1913"), ("body:15I", "Books Evidence Act, 1891"), ("body:19", "Chartered Accountants Ordinance, 1961")] := by decide +kernel
theorem instr_737_defrefs : defRefFaults instr_737 = [] := by decide +kernel

-- ACT-V-1920: Provincial Insolvency Act, 1920
def instr_738_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "def:creditor", "def:debt", "def:debtor", "def:District Court", "def:prescribed", "def:property", "def:secured creditor", "def:transfer of property"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54A", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "59A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "67A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(b)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := [] },
   { ctx := "sch2", label := "42", omitted := false, subs := [] },
   { ctx := "sch2", label := "66", omitted := false, subs := [] }]
def instr_738_defs : List String :=
  ["creditor", "debt", "debtor", "District Court", "prescribed", "property", "secured creditor", "transfer of property"]
def instr_738_internalRefs : List (String × String × Nat) :=
  [("body:26", "25", 24), ("body:35", "10", 9), ("body:39", "37", 36), ("body:42", "41", 41), ("body:43", "37", 36), ("body:54A", "53", 53), ("body:54A", "54", 54), ("body:56", "20", 19), ("body:57", "56", 57), ("body:69", "22", 21), ("body:70", "69", 72), ("body:70", "69", 72), ("body:71", "69", 72), ("body:73", "35", 34), ("body:74", "33", 32), ("body:75", "4", 3), ("body:78", "28", 27), ("body:80", "68", 71)]
def instr_738_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:12", "ACT-V-1908", 108), ("body:13", "ACT-V-1908", 108), ("body:18", "ACT-V-1908", 108), ("body:20", "ACT-V-1908", 108), ("body:21", "ACT-V-1908", 108), ("body:28", "ACT-V-1908", 108), ("body:60", "ACT-V-1908", 108), ("body:70", "ACT-V-1898", 109), ("body:75", "ACT-V-1908", 108), ("body:78", "ACT-IX-1908", 431), ("body:82", "ACT-XVII-1879", 165), ("body:83", "Code of Civil Procedure, 1877", 962), ("body:83", "ACT-V-1908", 108)]
def instr_738_defRefs : List (String × String × Nat) :=
  []
def instr_738 : Instr :=
  { code := "ACT-V-1920",
    title := "Provincial Insolvency Act, 1920",
    year := 1920,
    sections := instr_738_sections,
    defs := instr_738_defs,
    internalRefs := instr_738_internalRefs,
    externalRefs := instr_738_externalRefs,
    defRefs := instr_738_defRefs }
theorem instr_738_internal : internalFaults instr_738 = [] := by decide +kernel
theorem instr_738_omitted : omittedRefFaults instr_738 = [] := by decide +kernel
theorem instr_738_external : externalFaults statuteIndex instr_738 = [("body:83", "Code of Civil Procedure, 1877")] := by decide +kernel
theorem instr_738_defrefs : defRefFaults instr_738 = [] := by decide +kernel

-- ORD-XIX-1965: Provincial Motor Vehicles Ordinance, 1965
def instr_739_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "ss:(33)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)", "ss:(42)", "ss:(43)", "ss:(44)", "def:ambulance", "def:axle weight", "def:Corporation", "def:certificate of registration", "def:contract carriage", "def:delivery van", "def:driver", "def:emergency vehicle", "def:fares", "def:goods", "def:goods vehicle", "def:Government", "def:heavy transport vehicle", "def:intersection", "def:invalid carriage", "def:licence", "def:licensing authority", "def:light transport vehicle", "def:locomotive", "def:motor cab", "def:motor car", "def:motor cycle", "def:motor vehicle", "def:owner", "def:permit", "def:prescribed", "def:private carrier", "def:public carrier", "def:public highway", "def:public place", "def:public service vehicle", "def:registered axle weight", "def:registered laden weight", "def:registering authority", "def:school bus", "def:semi-trailer", "def:stage carriage", "def:tractor", "def:traffic signs", "def:trailer", "def:transport vehicle", "def:unladen weight", "def:weight"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32A", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "prov", "ss:(3)", "expl"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "scl:(iii)", "scl:(iv)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47A", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "expl"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := true, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "67A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "67C", omitted := false, subs := [] },
   { ctx := "body", label := "67D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67F", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "67G", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(7A)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "89A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "101A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "111A", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "112AA", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "116A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "sch2", label := "sectionI/k", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/4A", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionII/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/e", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/f", omitted := false, subs := [] },
   { ctx := "sch2", label := "sectionIII/g", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := [] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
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
   { ctx := "sch7", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch7", label := "15", omitted := false, subs := [] },
   { ctx := "sch7", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch7", label := "17", omitted := false, subs := [] },
   { ctx := "sch7", label := "18", omitted := false, subs := [] },
   { ctx := "sch7", label := "19", omitted := false, subs := [] },
   { ctx := "sch7", label := "20", omitted := false, subs := ["expl"] },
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
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/9", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch3", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch3", label := "partII", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII/a", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII/b", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII/c", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII/d", omitted := false, subs := [] },
   { ctx := "sch3", label := "partIII/e", omitted := false, subs := [] },
   { ctx := "sch4", label := "partA", omitted := false, subs := [] },
   { ctx := "sch4", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch4", label := "partA/3", omitted := false, subs := [] },
   { ctx := "sch4", label := "partA/4", omitted := false, subs := [] },
   { ctx := "sch4", label := "partB", omitted := false, subs := [] },
   { ctx := "sch4", label := "partC", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/1", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/3", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/4", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/5", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/7", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/8", omitted := false, subs := [] },
   { ctx := "sch5", label := "partA/9", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/1", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/2", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/4", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/5", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/7", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/8", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/9", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/10", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/11", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/12", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/13", omitted := false, subs := [] },
   { ctx := "sch5", label := "partB/14", omitted := false, subs := [] },
   { ctx := "sch8", label := "1", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch8", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch8", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch8", label := "4", omitted := false, subs := [] },
   { ctx := "sch9", label := "partI", omitted := false, subs := [] },
   { ctx := "sch9", label := "partI/131", omitted := false, subs := [] },
   { ctx := "sch10", label := "1", omitted := false, subs := [] },
   { ctx := "sch10", label := "2", omitted := false, subs := [] },
   { ctx := "sch10", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "sch10", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch10", label := "5", omitted := false, subs := [] },
   { ctx := "sch10", label := "6", omitted := false, subs := [] },
   { ctx := "sch10", label := "7", omitted := false, subs := [] },
   { ctx := "sch10", label := "8", omitted := false, subs := [] },
   { ctx := "sch10", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch11", label := "1", omitted := false, subs := [] },
   { ctx := "sch11", label := "2", omitted := false, subs := [] },
   { ctx := "sch11", label := "3", omitted := false, subs := [] },
   { ctx := "sch11", label := "4", omitted := false, subs := [] },
   { ctx := "sch11", label := "5", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch12", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch12", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/13", omitted := false, subs := [] },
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
   { ctx := "sch12", label := "partI/43", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/44", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/45", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/46", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/47", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/48", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/49", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/50", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/51", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/52", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/53", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/54", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/55", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/56", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/57", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/58", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/59", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/60", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/61", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/62", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/63", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/64", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/65", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/66", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/67", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/68", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/69", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/70", omitted := false, subs := [] },
   { ctx := "sch12", label := "partI/71", omitted := false, subs := [] },
   { ctx := "sch14", label := "1", omitted := false, subs := [] },
   { ctx := "sch14", label := "125", omitted := false, subs := [] },
   { ctx := "sch14", label := "2", omitted := false, subs := [] },
   { ctx := "sch14", label := "3", omitted := false, subs := [] },
   { ctx := "sch14", label := "4", omitted := false, subs := [] },
   { ctx := "sch14", label := "5", omitted := false, subs := [] },
   { ctx := "sch14", label := "6", omitted := false, subs := [] },
   { ctx := "sch14", label := "7", omitted := false, subs := [] },
   { ctx := "sch14", label := "8", omitted := false, subs := [] }]
def instr_739_defs : List String :=
  ["ambulance", "axle weight", "Corporation", "certificate of registration", "contract carriage", "delivery van", "driver", "emergency vehicle", "fares", "goods", "goods vehicle", "Government", "heavy transport vehicle", "intersection", "invalid carriage", "licence", "licensing authority", "light transport vehicle", "locomotive", "motor cab", "motor car", "motor cycle", "motor vehicle", "owner", "permit", "prescribed", "private carrier", "public carrier", "public highway", "public place", "public service vehicle", "registered axle weight", "registered laden weight", "registering authority", "school bus", "semi-trailer", "stage carriage", "tractor", "traffic signs", "trailer", "transport vehicle", "unladen weight", "weight"]
def instr_739_internalRefs : List (String × String × Nat) :=
  [("body:2", "70", 79), ("body:2", "44", 45), ("body:5", "3", 2), ("body:5", "4", 3), ("body:5", "3", 2), ("body:5", "4", 3), ("body:7", "4", 3), ("body:7", "4", 3), ("body:8", "15", 15), ("body:8", "7", 6), ("body:9", "8", 8), ("body:9", "7", 6), ("body:12", "7", 6), ("body:12", "7", 6), ("body:13", "11", 11), ("body:13", "12", 12), ("body:16", "18", 18), ("body:18", "98", 109), ("body:18", "99", 110), ("body:18", "100", 111), ("body:18", "92", 103), ("body:18", "94", 105), ("body:18", "101", 112), ("body:18", "103", 115), ("body:18", "106", 118), ("body:18", "101", 112), ("body:19", "18", 18), ("body:20", "19", 19), ("body:21", "97", 108), ("body:22", "4", 3), ("body:22", "7", 6), ("body:22", "13", 13), ("body:23", "24", 24), ("body:23", "26", 26), ("body:23", "40", 41), ("body:23", "41", 42), ("body:24", "26", 26), ("body:24", "40", 41), ("body:24", "41", 42), ("body:24", "43", 44), ("body:26", "24", 24), ("body:29", "30", 30), ("body:30", "29", 29), ("body:30", "25", 25), ("body:30", "43", 44), ("body:34", "44", 45), ("body:35", "31", 31), ("body:35", "32", 32), ("body:35", "33", 34), ("body:35", "34", 35), ("body:36", "28", 28), ("body:36", "39", 40), ("body:36", "34", 35), ("body:36", "35", 36), ("body:36", "39", 40), ("body:39", "40", 41), ("body:39", "23", 23), ("body:39", "60", 62), ("body:40", "24", 24), ("body:43", "38", 39), ("body:43", "39", 40), ("body:44", "69", 78), ("body:45", "70", 79), ("body:46", "69", 78), ("body:49", "48", 50), ("body:49", "67", 69), ("body:53", "52", 54), ("body:53", "69", 78), ("body:53", "51", 53), ("body:55", "54", 56), ("body:55", "65", 67), ("body:57", "56", 58), ("body:57", "65", 67), ("body:60", "64", 66), ("body:61", "62", 64), ("body:61", "45", 46), ("body:61", "76", 86), ("body:62", "61", 63), ("body:66", "45", 46), ("body:67A", "67", 69), ("body:67B", "67", 69), ("body:67C", "67B", 71), ("body:67C", "67", 69), ("body:67D", "67C", 72), ("body:67F", "49", 51), ("body:67F", "49", 51), ("body:67F", "49", 51), ("body:67F", "49", 51), ("body:75", "79", 89), ("body:75", "40", 41), ("body:77", "76", 86), ("body:77", "76", 86), ("body:78", "79", 89), ("body:82", "79", 89), ("body:90", "39", 40), ("body:90", "44", 45), ("body:90", "39", 40), ("body:92", "99", 110), ("body:97", "10", 10), ("body:98", "75", 85), ("body:98", "75", 85), ("body:98", "75", 85), ("body:102", "99", 110), ("body:102", "100", 111), ("body:102", "101", 112), ("body:106", "44", 45), ("body:107", "78", 88), ("body:108", "92", 103), ("body:108", "94", 105), ("body:111A", "74", 84), ("body:113", "99", 110), ("body:113", "100", 111), ("body:113", "110", 122), ("body:113", "100", 111), ("body:115", "23", 23), ("body:115", "44", 45), ("body:117", "99", 110), ("body:121", "14", 14), ("body:121", "16", 16), ("body:121", "17", 17), ("body:121", "36", 37), ("body:121", "66", 68), ("sch5:partA/1", "19", 19), ("sch5:partA/2", "92", 103), ("sch5:partA/3", "97", 108), ("sch5:partA/4", "99", 110), ("sch5:partA/5", "100", 111), ("sch5:partA/6", "99", 110), ("sch5:partA/6", "100", 111), ("sch5:partA/7", "103", 115), ("sch5:partB/1", "3", 2), ("sch5:partB/2", "6", 5), ("sch5:partB/3", "98", 109), ("sch5:partB/4", "101", 112), ("sch5:partB/5", "98", 109), ("sch5:partB/5", "101", 112), ("sch5:partB/6", "90", 101), ("sch5:partB/7", "92", 103), ("sch5:partB/8", "23", 23), ("sch5:partB/9", "39", 40), ("sch5:partB/10", "74", 84), ("sch5:partB/11", "107", 119), ("sch5:partB/12", "77", 87), ("sch5:partB/13", "104", 116), ("sch5:partB/14", "44", 45), ("sch12:partI/71", "50", 52), ("sch12:partI/71", "53", 55), ("sch12:partI/71", "67", 69)]
def instr_739_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXI-1860", 819), ("body:24", "ACT-IV-1939", 476), ("body:25", "Provincial Motor Vehicle (Amendment) Ordinance 1981", 962), ("body:34", "ACT-XXXII-1958", 929), ("body:45", "West Pakistan General Clauses Act, 1956", 962), ("body:67", "ACT-IV-1939", 476), ("body:67D", "ACT-V-1898", 109), ("body:70", "ACT-XLV-1860", 652), ("body:70", "ACT-XLV-1860", 652), ("body:75", "ACT-V-1938", 442), ("body:114", "ACT-XLV-1860", 652), ("body:120", "ACT-XLV-1860", 652), ("sch14:1", "ACT-IV-1939", 476), ("sch14:5", "Province (Amendment) Act, 1953", 962)]
def instr_739_defRefs : List (String × String × Nat) :=
  []
def instr_739 : Instr :=
  { code := "ORD-XIX-1965",
    title := "Provincial Motor Vehicles Ordinance, 1965",
    year := 1965,
    sections := instr_739_sections,
    defs := instr_739_defs,
    internalRefs := instr_739_internalRefs,
    externalRefs := instr_739_externalRefs,
    defRefs := instr_739_defRefs }
theorem instr_739_internal : internalFaults instr_739 = [] := by decide +kernel
theorem instr_739_omitted : omittedRefFaults instr_739 = [("body:55", "65"), ("body:57", "65")] := by decide +kernel
theorem instr_739_external : externalFaults statuteIndex instr_739 = [("body:2", "Companies Act, 1913"), ("body:25", "Provincial Motor Vehicle (Amendment) Ordinance 1981"), ("body:45", "West Pakistan General Clauses Act, 1956"), ("sch14:5", "Province (Amendment) Act, 1953")] := by decide +kernel
theorem instr_739_defrefs : defRefFaults instr_739 = [] := by decide +kernel

-- ACT-XXXII-1974: Provincial Service Tribunals (Extension of Provisions of the Constitution) Act, 1974
def instr_740_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_740_defs : List String :=
  []
def instr_740_internalRefs : List (String × String × Nat) :=
  []
def instr_740_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_740_defRefs : List (String × String × Nat) :=
  []
def instr_740 : Instr :=
  { code := "ACT-XXXII-1974",
    title := "Provincial Service Tribunals (Extension of Provisions of the Constitution) Act, 1974",
    year := 1974,
    sections := instr_740_sections,
    defs := instr_740_defs,
    internalRefs := instr_740_internalRefs,
    externalRefs := instr_740_externalRefs,
    defRefs := instr_740_defRefs }
theorem instr_740_internal : internalFaults instr_740 = [] := by decide +kernel
theorem instr_740_omitted : omittedRefFaults instr_740 = [] := by decide +kernel
theorem instr_740_external : externalFaults statuteIndex instr_740 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_740_defrefs : defRefFaults instr_740 = [] := by decide +kernel

-- ACT-XVI-1931: Provisional Collection of Taxes Act, 1931
def instr_741_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:declared provision"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_741_defs : List String :=
  ["declared provision"]
def instr_741_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3)]
def instr_741_externalRefs : List (String × String × Nat) :=
  []
def instr_741_defRefs : List (String × String × Nat) :=
  []
def instr_741 : Instr :=
  { code := "ACT-XVI-1931",
    title := "Provisional Collection of Taxes Act, 1931",
    year := 1931,
    sections := instr_741_sections,
    defs := instr_741_defs,
    internalRefs := instr_741_internalRefs,
    externalRefs := instr_741_externalRefs,
    defRefs := instr_741_defRefs }
theorem instr_741_internal : internalFaults instr_741 = [] := by decide +kernel
theorem instr_741_omitted : omittedRefFaults instr_741 = [] := by decide +kernel
theorem instr_741_external : externalFaults statuteIndex instr_741 = [] := by decide +kernel
theorem instr_741_defrefs : defRefFaults instr_741 = [] := by decide +kernel

-- ACT-XII-1850: Public Accountants´ Default Act, 1850
def instr_742_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] }]
def instr_742_defs : List String :=
  []
def instr_742_internalRefs : List (String × String × Nat) :=
  [("body:3", "1", 0), ("body:3", "2", 1), ("body:3", "4", 3), ("body:3", "5", 4)]
def instr_742_externalRefs : List (String × String × Nat) :=
  []
def instr_742_defRefs : List (String × String × Nat) :=
  []
def instr_742 : Instr :=
  { code := "ACT-XII-1850",
    title := "Public Accountants´ Default Act, 1850",
    year := 1850,
    sections := instr_742_sections,
    defs := instr_742_defs,
    internalRefs := instr_742_internalRefs,
    externalRefs := instr_742_externalRefs,
    defRefs := instr_742_defRefs }
theorem instr_742_internal : internalFaults instr_742 = [] := by decide +kernel
theorem instr_742_omitted : omittedRefFaults instr_742 = [] := by decide +kernel
theorem instr_742_external : externalFaults statuteIndex instr_742 = [] := by decide +kernel
theorem instr_742_defrefs : defRefFaults instr_742 = [] := by decide +kernel

-- ACT-XVIII-1944: Public Debt, Act, 1944
def instr_743_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(3)", "ss:(4)", "def:the Bank", "def:Government security", "def:prescribed", "def:promissory note"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(n)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_743_defs : List String :=
  ["the Bank", "Government security", "prescribed", "promissory note"]
def instr_743_internalRefs : List (String × String × Nat) :=
  [("body:3", "5", 4), ("body:5", "3", 2), ("body:7", "9", 8), ("body:9", "7", 6), ("body:11", "2", 1), ("body:11", "2", 1), ("body:11", "19", 18), ("body:15", "11", 10), ("body:28", "2", 1), ("body:28", "7", 6)]
def instr_743_externalRefs : List (String × String × Nat) :=
  [("body:3", "Public Debt Federal Government (Amendment) Ordinance, 1961", 962), ("body:4", "ACT-XXVI-1881", 548), ("body:7", "ACT-XXXIX-1925", 838), ("body:8", "ACT-IX-1872", 122), ("body:8", "Companies Act, 1913", 962), ("body:8", "ACT-II-1912", 105), ("body:26", "Evidence Act, 1872", 962), ("body:26", "ACT-V-1908", 108), ("body:29", "ACT-X-1920", 799)]
def instr_743_defRefs : List (String × String × Nat) :=
  []
def instr_743 : Instr :=
  { code := "ACT-XVIII-1944",
    title := "Public Debt, Act, 1944",
    year := 1944,
    sections := instr_743_sections,
    defs := instr_743_defs,
    internalRefs := instr_743_internalRefs,
    externalRefs := instr_743_externalRefs,
    defRefs := instr_743_defRefs }
theorem instr_743_internal : internalFaults instr_743 = [] := by decide +kernel
theorem instr_743_omitted : omittedRefFaults instr_743 = [] := by decide +kernel
theorem instr_743_external : externalFaults statuteIndex instr_743 = [("body:3", "Public Debt Federal Government (Amendment) Ordinance, 1961"), ("body:8", "Companies Act, 1913"), ("body:26", "Evidence Act, 1872")] := by decide +kernel
theorem instr_743_defrefs : defRefFaults instr_743 = [] := by decide +kernel

-- ACT-V-2019-2: Public Finance Management Act, 2019
def instr_744_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(ma)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "expl", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "prov", "cl:(ua)", "scl:(v)", "cl:(w)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(x)", "cl:(y)", "cl:(z)", "def:appropriation", "def:Auditor-General", "def:authorization of expenditure", "def:bank", "def:commitment", "def:constitution", "def:Controller General of Accounts", "def:contingent liability", "def:Federal Consolidated Fund", "def:financial propriety", "def:financial year", "def:Government", "def:medium-term", "def:non-tax revenue", "def:outcomes", "def:outputs", "def:prescribed", "def:principal accounting officer", "def:secretary", "def:Public Account", "def:public moneys", "def:public servant", "def:re-appropriation", "def:revenue collection office", "def:supplementary grant", "def:technical supplementary grant", "def:tax expenditure", "def:treasury single account", "def:voted expenditure"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "40A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] }]
def instr_744_defs : List String :=
  ["appropriation", "Auditor-General", "authorization of expenditure", "bank", "commitment", "constitution", "Controller General of Accounts", "contingent liability", "Federal Consolidated Fund", "financial propriety", "financial year", "Government", "medium-term", "non-tax revenue", "outcomes", "outputs", "prescribed", "principal accounting officer", "secretary", "Public Account", "public moneys", "public servant", "re-appropriation", "revenue collection office", "supplementary grant", "technical supplementary grant", "tax expenditure", "treasury single account", "voted expenditure"]
def instr_744_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:16", "14", 13), ("body:40B", "36", 35), ("body:40C", "40B", 41), ("body:40D", "40B", 41), ("body:40E", "40B", 41), ("body:40E", "40D", 43)]
def instr_744_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ORD-XXIV-2001", 125), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:8", "the Constitution", 962), ("body:10", "the Constitution", 962), ("body:21", "the Constitution", 962), ("body:23", "the Constitution", 962), ("body:25", "the Constitution", 962), ("body:31", "ACT-XXXIII-1956", 833), ("body:33", "ORD-XXIV-2001", 125), ("body:40C", "the Constitution", 962), ("body:40E", "ORD-XLIX-2001", 333)]
def instr_744_defRefs : List (String × String × Nat) :=
  []
def instr_744 : Instr :=
  { code := "ACT-V-2019-2",
    title := "Public Finance Management Act, 2019",
    year := 2019,
    sections := instr_744_sections,
    defs := instr_744_defs,
    internalRefs := instr_744_internalRefs,
    externalRefs := instr_744_externalRefs,
    defRefs := instr_744_defRefs }
theorem instr_744_internal : internalFaults instr_744 = [] := by decide +kernel
theorem instr_744_omitted : omittedRefFaults instr_744 = [] := by decide +kernel
theorem instr_744_external : externalFaults statuteIndex instr_744 = [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:4", "the Constitution"), ("body:8", "the Constitution"), ("body:10", "the Constitution"), ("body:21", "the Constitution"), ("body:23", "the Constitution"), ("body:25", "the Constitution"), ("body:40C", "the Constitution")] := by decide +kernel
theorem instr_744_defrefs : defRefFaults instr_744 = [] := by decide +kernel

-- ACT-III-1867: Public Gambling Act, 1867
def instr_745_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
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
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_745_defs : List String :=
  []
def instr_745_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 12), ("body:2", "17", 16), ("body:15", "3", 2), ("body:15", "4", 3), ("body:16", "3", 2), ("body:16", "4", 3)]
def instr_745_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652), ("body:4", "ACT-XLV-1860", 652), ("body:10", "ACT-XLV-1860", 652), ("body:14", "ACT-V-1898", 109), ("body:17", "ACT-V-1898", 109)]
def instr_745_defRefs : List (String × String × Nat) :=
  []
def instr_745 : Instr :=
  { code := "ACT-III-1867",
    title := "Public Gambling Act, 1867",
    year := 1867,
    sections := instr_745_sections,
    defs := instr_745_defs,
    internalRefs := instr_745_internalRefs,
    externalRefs := instr_745_externalRefs,
    defRefs := instr_745_defRefs }
theorem instr_745_internal : internalFaults instr_745 = [] := by decide +kernel
theorem instr_745_omitted : omittedRefFaults instr_745 = [] := by decide +kernel
theorem instr_745_external : externalFaults statuteIndex instr_745 = [] := by decide +kernel
theorem instr_745_defrefs : defRefFaults instr_745 = [] := by decide +kernel

-- ORD-XXI-1944: Public Health (Emergency Provision) Ordinance, 1944
def instr_746_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:appropriate Government", "def:local area", "def:medical establishment", "def:public health establishment", "def:purpose of this Ordinance"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_746_defs : List String :=
  ["appropriate Government", "local area", "medical establishment", "public health establishment", "purpose of this Ordinance"]
def instr_746_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "10", 9), ("body:2", "14", 13), ("body:9", "10", 9), ("body:12", "3", 2), ("body:12", "5", 4), ("body:12", "6", 5), ("body:12", "9", 8)]
def instr_746_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-X-1897", 287), ("body:12", "ACT-XLV-1860", 652)]
def instr_746_defRefs : List (String × String × Nat) :=
  []
def instr_746 : Instr :=
  { code := "ORD-XXI-1944",
    title := "Public Health (Emergency Provision) Ordinance, 1944",
    year := 1944,
    sections := instr_746_sections,
    defs := instr_746_defs,
    internalRefs := instr_746_internalRefs,
    externalRefs := instr_746_externalRefs,
    defRefs := instr_746_defRefs }
theorem instr_746_internal : internalFaults instr_746 = [] := by decide +kernel
theorem instr_746_omitted : omittedRefFaults instr_746 = [] := by decide +kernel
theorem instr_746_external : externalFaults statuteIndex instr_746 = [] := by decide +kernel
theorem instr_746_defrefs : defRefFaults instr_746 = [] := by decide +kernel

-- ACT-XXXVI-2017: Public Interest Disclosures Act, 2017
def instr_747_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Competent Authority", "def:complainant", "def:disclosure", "def:Government", "def:Head of Organization", "def:Organization", "def:person", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] }]
def instr_747_defs : List String :=
  ["Competent Authority", "complainant", "disclosure", "Government", "Head of Organization", "Organization", "person", "prescribed"]
def instr_747_internalRefs : List (String × String × Nat) :=
  [("body:22", "3", 2), ("body:22", "6", 5), ("body:22", "21", 20)]
def instr_747_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Accountability Bureau Ordinance, 1999", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XLV-1860", 652), ("body:7", "ACT-V-1908", 108), ("body:7", "ACT-V-1898", 109), ("body:7", "ACT-XLV-1860", 652), ("body:19", "ACT-V-1898", 109)]
def instr_747_defRefs : List (String × String × Nat) :=
  []
def instr_747 : Instr :=
  { code := "ACT-XXXVI-2017",
    title := "Public Interest Disclosures Act, 2017",
    year := 2017,
    sections := instr_747_sections,
    defs := instr_747_defs,
    internalRefs := instr_747_internalRefs,
    externalRefs := instr_747_externalRefs,
    defRefs := instr_747_defRefs }
theorem instr_747_internal : internalFaults instr_747 = [] := by decide +kernel
theorem instr_747_omitted : omittedRefFaults instr_747 = [] := by decide +kernel
theorem instr_747_external : externalFaults statuteIndex instr_747 = [("body:2", "National Accountability Bureau Ordinance, 1999"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_747_defrefs : defRefFaults instr_747 = [] := by decide +kernel

-- ORD-XLVI-1960: Public Investments (Financial Safeguards) Ordinance, 1960
def instr_748_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "def:appropriate Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_748_defs : List String :=
  ["appropriate Government"]
def instr_748_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3), ("body:8", "6", 5), ("body:10", "9A", 9)]
def instr_748_externalRefs : List (String × String × Nat) :=
  [("body:4", "Companies Ordinance, 1984", 962), ("body:9A", "ORD-LII-2000", 721)]
def instr_748_defRefs : List (String × String × Nat) :=
  []
def instr_748 : Instr :=
  { code := "ORD-XLVI-1960",
    title := "Public Investments (Financial Safeguards) Ordinance, 1960",
    year := 1960,
    sections := instr_748_sections,
    defs := instr_748_defs,
    internalRefs := instr_748_internalRefs,
    externalRefs := instr_748_externalRefs,
    defRefs := instr_748_defRefs }
theorem instr_748_internal : internalFaults instr_748 = [] := by decide +kernel
theorem instr_748_omitted : omittedRefFaults instr_748 = [] := by decide +kernel
theorem instr_748_external : externalFaults statuteIndex instr_748 = [("body:4", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_748_defrefs : defRefFaults instr_748 = [] := by decide +kernel

-- ORD-IX-1958: Public Order (Meetings) Ordinance, 1958
def instr_749_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:meeting", "def:public meeting", "def:public place"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_749_defs : List String :=
  ["meeting", "public meeting", "public place"]
def instr_749_internalRefs : List (String × String × Nat) :=
  []
def instr_749_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:6", "ACT-V-1898", 109)]
def instr_749_defRefs : List (String × String × Nat) :=
  []
def instr_749 : Instr :=
  { code := "ORD-IX-1958",
    title := "Public Order (Meetings) Ordinance, 1958",
    year := 1958,
    sections := instr_749_sections,
    defs := instr_749_defs,
    internalRefs := instr_749_internalRefs,
    externalRefs := instr_749_externalRefs,
    defRefs := instr_749_defRefs }
theorem instr_749_internal : internalFaults instr_749 = [] := by decide +kernel
theorem instr_749_omitted : omittedRefFaults instr_749 = [] := by decide +kernel
theorem instr_749_external : externalFaults statuteIndex instr_749 = [] := by decide +kernel
theorem instr_749_defrefs : defRefFaults instr_749 = [] := by decide +kernel

-- ORD-XV-1958: Public Order (Political Uniforms) Ordinance, 1958
def instr_750_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_750_defs : List String :=
  []
def instr_750_internalRefs : List (String × String × Nat) :=
  []
def instr_750_externalRefs : List (String × String × Nat) :=
  []
def instr_750_defRefs : List (String × String × Nat) :=
  []
def instr_750 : Instr :=
  { code := "ORD-XV-1958",
    title := "Public Order (Political Uniforms) Ordinance, 1958",
    year := 1958,
    sections := instr_750_sections,
    defs := instr_750_defs,
    internalRefs := instr_750_internalRefs,
    externalRefs := instr_750_externalRefs,
    defRefs := instr_750_defRefs }
theorem instr_750_internal : internalFaults instr_750 = [] := by decide +kernel
theorem instr_750_omitted : omittedRefFaults instr_750 = [] := by decide +kernel
theorem instr_750_external : externalFaults statuteIndex instr_750 = [] := by decide +kernel
theorem instr_750_defrefs : defRefFaults instr_750 = [] := by decide +kernel

-- ACT-VIII-2017: Public Private Partnership Authority Act, 2017.
def instr_751_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "scl:(iv)", "scl:(v)", "prov", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "def:P3A", "def:Board", "def:CDWP", "def:IPDF", "def:dispute", "def:ECNEC", "def:implementing agency", "def:lender", "def:P3A fund", "def:P3WP", "def:person", "def:prescribed", "def:private party", "def:project", "def:project development facility", "def:project proposal", "def:project support", "def:public private partnership", "def:public private partnership agreement", "def:qualified project", "def:request for proposal", "def:risk management unit", "def:users"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(k)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "25A", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] }]
def instr_751_defs : List String :=
  ["P3A", "Board", "CDWP", "IPDF", "dispute", "ECNEC", "implementing agency", "lender", "P3A fund", "P3WP", "person", "prescribed", "private party", "project", "project development facility", "project proposal", "project support", "public private partnership", "public private partnership agreement", "qualified project", "request for proposal", "risk management unit", "users"]
def instr_751_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "10", 11), ("body:2", "13A", 16), ("body:2", "12", 13), ("body:2", "12A", 14), ("body:2", "11", 12), ("body:14", "12A", 14)]
def instr_751_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:5", "ACT-LXXI-1973", 102), ("body:5", "ACT-XLV-1860", 652), ("body:9", "ACT-XIX-2017", 113), ("body:9A", "the Constitution", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2022", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:23", "ACT-XVII-1967", 926), ("body:29", "Public Procurement Regulatory Authority Act, 2002", 962), ("body:30", "Public Private Partnership Authority (Amendment) Act, 2021", 962), ("body:31", "ORD-XXII-2002", 751)]
def instr_751_defRefs : List (String × String × Nat) :=
  []
def instr_751 : Instr :=
  { code := "ACT-VIII-2017",
    title := "Public Private Partnership Authority Act, 2017.",
    year := 2017,
    sections := instr_751_sections,
    defs := instr_751_defs,
    internalRefs := instr_751_internalRefs,
    externalRefs := instr_751_externalRefs,
    defRefs := instr_751_defRefs }
theorem instr_751_internal : internalFaults instr_751 = [] := by decide +kernel
theorem instr_751_omitted : omittedRefFaults instr_751 = [] := by decide +kernel
theorem instr_751_external : externalFaults statuteIndex instr_751 = [("body:9A", "the Constitution"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2022"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021"), ("body:14", "Public Private Partnership Authority (Amendment) Act, 2021"), ("body:29", "Public Procurement Regulatory Authority Act, 2002"), ("body:30", "Public Private Partnership Authority (Amendment) Act, 2021")] := by decide +kernel
theorem instr_751_defrefs : defRefFaults instr_751 = [] := by decide +kernel

-- ORD-XXII-2002: Public Procurement Regulatory Authority Ordinance (PPRA), 2002
def instr_752_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "cl:(ja)", "cl:(k)", "cl:(l)", "scl:(iii)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Authority", "def:Board", "def:Chairperson", "def:disposal", "def:Fund", "def:goods", "def:Managing Director", "def:member", "def:misprocurement", "def:prescribed", "def:procuring agency", "def:public asset", "def:Public Fund", "def:public procurement", "def:regulations", "def:rules", "def:service", "def:works"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(7)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] }]
def instr_752_defs : List String :=
  ["Authority", "Board", "Chairperson", "disposal", "Fund", "goods", "Managing Director", "member", "misprocurement", "prescribed", "procuring agency", "public asset", "Public Fund", "public procurement", "regulations", "rules", "service", "works"]
def instr_752_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "9", 8), ("body:2", "8", 6), ("body:20", "21", 21)]
def instr_752_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-XLV-1860", 652), ("body:21A", "ORD-LII-2000", 721)]
def instr_752_defRefs : List (String × String × Nat) :=
  []
def instr_752 : Instr :=
  { code := "ORD-XXII-2002",
    title := "Public Procurement Regulatory Authority Ordinance (PPRA), 2002",
    year := 2002,
    sections := instr_752_sections,
    defs := instr_752_defs,
    internalRefs := instr_752_internalRefs,
    externalRefs := instr_752_externalRefs,
    defRefs := instr_752_defRefs }
theorem instr_752_internal : internalFaults instr_752 = [] := by decide +kernel
theorem instr_752_omitted : omittedRefFaults instr_752 = [] := by decide +kernel
theorem instr_752_external : externalFaults statuteIndex instr_752 = [] := by decide +kernel
theorem instr_752_defrefs : defRefFaults instr_752 = [] := by decide +kernel

-- ACT-XIII-2016: Publication of Laws of Pakistan Act, 2016
def instr_753_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(ab)", "cl:(b)", "cl:(ba)", "cl:(c)", "cl:(d)", "prov", "cl:(da)", "cl:(db)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:administrative department", "def:administrative division", "def:bookseller", "def:Cell", "def:Chairperson", "def:law of Pakistan", "def:member", "def:prescribed", "def:public sector organization", "def:publisher", "def:reviewer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "26A", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] }]
def instr_753_defs : List String :=
  ["administrative department", "administrative division", "bookseller", "Cell", "Chairperson", "law of Pakistan", "member", "prescribed", "public sector organization", "publisher", "reviewer"]
def instr_753_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:7", "19", 18), ("body:11", "23", 21), ("body:11", "23", 21), ("body:19", "15", 14), ("body:21", "19", 18), ("body:21", "20", 19), ("body:21", "20", 19), ("body:21", "20", 19), ("body:23", "19", 18)]
def instr_753_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ACT-XLV-1860", 652), ("body:6", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:21", "ACT-V-1898", 109)]
def instr_753_defRefs : List (String × String × Nat) :=
  []
def instr_753 : Instr :=
  { code := "ACT-XIII-2016",
    title := "Publication of Laws of Pakistan Act, 2016",
    year := 2016,
    sections := instr_753_sections,
    defs := instr_753_defs,
    internalRefs := instr_753_internalRefs,
    externalRefs := instr_753_externalRefs,
    defRefs := instr_753_defRefs }
theorem instr_753_internal : internalFaults instr_753 = [] := by decide +kernel
theorem instr_753_omitted : omittedRefFaults instr_753 = [] := by decide +kernel
theorem instr_753_external : externalFaults statuteIndex instr_753 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:6", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_753_defrefs : defRefFaults instr_753 = [] := by decide +kernel

-- ACT-LIV-1973: Publication of the Holy Quran (Elimination of Printing Errors) Act, 1973
def instr_754_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "def:Ayah", "def:Committee", "def:damaged or Shaheed copy of the Holy Quran", "def:disposal", "def:Holy Quran", "def:prescribed", "def:Quran Board", "def:record of the Holy Qur'an", "def:recording company", "def:standard copy"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(5)", "ss:(5a)", "ss:(6)"] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "5B", omitted := false, subs := [] },
   { ctx := "body", label := "5C", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_754_defs : List String :=
  ["Ayah", "Committee", "damaged or Shaheed copy of the Holy Quran", "disposal", "Holy Quran", "prescribed", "Quran Board", "record of the Holy Qur'an", "recording company", "standard copy"]
def instr_754_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "4", 3), ("body:2", "3", 2), ("body:5A", "6", 8), ("body:5B", "6", 8), ("body:6", "5", 4), ("body:7", "6", 8)]
def instr_754_externalRefs : List (String × String × Nat) :=
  []
def instr_754_defRefs : List (String × String × Nat) :=
  []
def instr_754 : Instr :=
  { code := "ACT-LIV-1973",
    title := "Publication of the Holy Quran (Elimination of Printing Errors) Act, 1973",
    year := 1973,
    sections := instr_754_sections,
    defs := instr_754_defs,
    internalRefs := instr_754_internalRefs,
    externalRefs := instr_754_externalRefs,
    defRefs := instr_754_defRefs }
theorem instr_754_internal : internalFaults instr_754 = [] := by decide +kernel
theorem instr_754_omitted : omittedRefFaults instr_754 = [] := by decide +kernel
theorem instr_754_external : externalFaults statuteIndex instr_754 = [] := by decide +kernel
theorem instr_754_defrefs : defRefFaults instr_754 = [] := by decide +kernel

-- ACT-IV-1872: Punjab Laws Act, 1872
def instr_755_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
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
   { ctx := "body", label := "36", omitted := true, subs := [] },
   { ctx := "body", label := "37", omitted := true, subs := [] },
   { ctx := "body", label := "38", omitted := true, subs := [] },
   { ctx := "body", label := "39", omitted := true, subs := [] },
   { ctx := "body", label := "39A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "39B", omitted := false, subs := [] },
   { ctx := "body", label := "39C", omitted := false, subs := [] },
   { ctx := "body", label := "39D", omitted := false, subs := [] },
   { ctx := "body", label := "39E", omitted := false, subs := [] },
   { ctx := "body", label := "39F", omitted := false, subs := [] },
   { ctx := "body", label := "39G", omitted := true, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := true, subs := [] },
   { ctx := "body", label := "45", omitted := true, subs := [] },
   { ctx := "body", label := "46", omitted := true, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := true, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "50A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50B", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] }]
def instr_755_defs : List String :=
  []
def instr_755_internalRefs : List (String × String × Nat) :=
  [("body:2", "1", 0), ("body:39C", "39A", 39), ("body:39D", "39C", 41), ("body:50", "43", 49), ("body:50", "48", 54), ("body:50", "43", 49), ("body:50", "47", 53), ("body:50", "48", 54)]
def instr_755_externalRefs : List (String × String × Nat) :=
  [("body:52", "Northern India Takkavi Act, 1879", 962)]
def instr_755_defRefs : List (String × String × Nat) :=
  []
def instr_755 : Instr :=
  { code := "ACT-IV-1872",
    title := "Punjab Laws Act, 1872",
    year := 1872,
    sections := instr_755_sections,
    defs := instr_755_defs,
    internalRefs := instr_755_internalRefs,
    externalRefs := instr_755_externalRefs,
    defRefs := instr_755_defRefs }
theorem instr_755_internal : internalFaults instr_755 = [] := by decide +kernel
theorem instr_755_omitted : omittedRefFaults instr_755 = [] := by decide +kernel
theorem instr_755_external : externalFaults statuteIndex instr_755 = [("body:52", "Northern India Takkavi Act, 1879")] := by decide +kernel
theorem instr_755_defrefs : defRefFaults instr_755 = [] := by decide +kernel

-- PO-X-1984: Qanun-e-Shahadat Order, 1984 (QSO)
def instr_756_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:Court", "def:document", "def:evidence", "def:fact", "def:facts in issue"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "46A", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "62", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "69", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "78A", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "103", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "134", omitted := false, subs := [] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := [] }]
def instr_756_defs : List String :=
  ["Court", "document", "evidence", "fact", "facts in issue"]
def instr_756_internalRefs : List (String × String × Nat) :=
  []
def instr_756_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LI-2002", 200), ("body:2", "ORD-LI-2002", 200), ("body:39", "ACT-V-1898", 109), ("body:64", "ACT-IV-1869", 182), ("body:64", "ACT-XLV-1860", 652), ("body:79", "ACT-XVI-1908", 770), ("body:85", "ORD-LI-2002", 200), ("body:96", "ACT-X-1897", 287), ("body:110", "ACT-XXXIX-1925", 838), ("body:121", "ACT-XLV-1860", 652), ("body:121", "ACT-XLV-1860", 652), ("body:158", "ACT-XLV-1860", 652), ("body:166", "Evidence Act, 1872", 962)]
def instr_756_defRefs : List (String × String × Nat) :=
  []
def instr_756 : Instr :=
  { code := "PO-X-1984",
    title := "Qanun-e-Shahadat Order, 1984 (QSO)",
    year := 1984,
    sections := instr_756_sections,
    defs := instr_756_defs,
    internalRefs := instr_756_internalRefs,
    externalRefs := instr_756_externalRefs,
    defRefs := instr_756_defRefs }
theorem instr_756_internal : internalFaults instr_756 = [] := by decide +kernel
theorem instr_756_omitted : omittedRefFaults instr_756 = [] := by decide +kernel
theorem instr_756_external : externalFaults statuteIndex instr_756 = [("body:166", "Evidence Act, 1872")] := by decide +kernel
theorem instr_756_defrefs : defRefFaults instr_756 = [] := by decide +kernel

-- ACT-XXVIII-1973: Quaid-e-Azam University Act, 1973
def instr_757_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:Academic Council", "def:affiliated college", "def:Authority", "def:Chancellor", "def:College", "def:constituent college", "def:Dean", "def:Director", "def:educational institution", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:Principal", "def:Pro-Chancellor", "def:Vice-Chancellor", "def:Registered graduate", "def:Rules", "def:Syndicate", "def:Teachers", "def:Teaching Department", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "13A", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xii)", "cl:(xiii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "30B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "30C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30D", omitted := false, subs := [] },
   { ctx := "body", label := "30E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30F", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "30G", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "36A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := true, subs := [] },
   { ctx := "body", label := "43", omitted := true, subs := [] },
   { ctx := "body", label := "43A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "44A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := true, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "7A", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] }]
def instr_757_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "College", "constituent college", "Dean", "Director", "educational institution", "Faculty", "Government", "Institute", "prescribed", "Principal", "Pro-Chancellor", "Vice-Chancellor", "Registered graduate", "Rules", "Syndicate", "Teachers", "Teaching Department", "University", "University Teacher"]
def instr_757_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 19), ("body:22", "28", 29), ("body:28", "6", 5), ("body:30E", "30B", 33), ("body:41", "27", 28)]
def instr_757_externalRefs : List (String × String × Nat) :=
  [("body:3", "University of Islamabad (Amendment) Act, 1976", 962), ("body:22", "ACT-II-1882", 882), ("body:35", "ACT-XIX-1925", 734)]
def instr_757_defRefs : List (String × String × Nat) :=
  []
def instr_757 : Instr :=
  { code := "ACT-XXVIII-1973",
    title := "Quaid-e-Azam University Act, 1973",
    year := 1973,
    sections := instr_757_sections,
    defs := instr_757_defs,
    internalRefs := instr_757_internalRefs,
    externalRefs := instr_757_externalRefs,
    defRefs := instr_757_defRefs }
theorem instr_757_internal : internalFaults instr_757 = [] := by decide +kernel
theorem instr_757_omitted : omittedRefFaults instr_757 = [] := by decide +kernel
theorem instr_757_external : externalFaults statuteIndex instr_757 = [("body:3", "University of Islamabad (Amendment) Act, 1976")] := by decide +kernel
theorem instr_757_defrefs : defRefFaults instr_757 = [] := by decide +kernel

-- ORD-XXVII-1971: Quaid-e-Azam's Mazar (Protection and Maintenance) Ordinance, 1971
def instr_758_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Peripheral Area", "def:Quaid-i-Azam's Mazar"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] }]
def instr_758_defs : List String :=
  ["Peripheral Area", "Quaid-i-Azam's Mazar"]
def instr_758_internalRefs : List (String × String × Nat) :=
  []
def instr_758_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-V-1898", 109)]
def instr_758_defRefs : List (String × String × Nat) :=
  []
def instr_758 : Instr :=
  { code := "ORD-XXVII-1971",
    title := "Quaid-e-Azam's Mazar (Protection and Maintenance) Ordinance, 1971",
    year := 1971,
    sections := instr_758_sections,
    defs := instr_758_defs,
    internalRefs := instr_758_internalRefs,
    externalRefs := instr_758_externalRefs,
    defRefs := instr_758_defRefs }
theorem instr_758_internal : internalFaults instr_758 = [] := by decide +kernel
theorem instr_758_omitted : omittedRefFaults instr_758 = [] := by decide +kernel
theorem instr_758_external : externalFaults statuteIndex instr_758 = [] := by decide +kernel
theorem instr_758_defrefs : defRefFaults instr_758 = [] := by decide +kernel

-- ORD-XCII-2002: Railway Regulatory Authority Ordinance, 2002
def instr_759_sections : List Section :=
  [{ ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zd)", "cl:(ze)", "def:accident", "def:Act", "def:Authority", "def:Chairman", "def:decision", "def:decide", "def:emergency", "def:goods", "def:integrated license", "def:license", "def:licensed section", "def:licensee", "def:license fee", "def:Member", "def:policy guidelines", "def:prescribed", "def:person", "def:railway employee", "def:railway infrastructure", "def:railway infrastructure fund", "def:railway services", "def:railway network", "def:rate", "def:regulated activity", "def:regulations", "def:rolling stock", "def:rules", "def:terminal", "def:track access agreement", "def:track access charge"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "scl:(ii)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/e", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/f", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/g", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/h", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/i", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/j", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/k", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/l", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/m", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch2", label := "partI/v", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/n", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/o", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/p", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/q", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/r", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/s", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/t", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/u", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/v", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/w", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch2", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iv)"] },
   { ctx := "sch2", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/14A", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/83", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/d", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/e", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/14", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/15", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/16", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/17", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/18", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/19", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/20", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/21", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/22", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/23", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/24", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/147", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/18", omitted := false, subs := [] }]
def instr_759_defs : List String :=
  ["accident", "Act", "Authority", "Chairman", "decision", "decide", "emergency", "goods", "integrated license", "license", "licensed section", "licensee", "license fee", "Member", "policy guidelines", "prescribed", "person", "railway employee", "railway infrastructure", "railway infrastructure fund", "railway services", "railway network", "rate", "regulated activity", "regulations", "rolling stock", "rules", "terminal", "track access agreement", "track access charge"]
def instr_759_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 3), ("body:9", "13", 13), ("body:9", "40", 39), ("body:9", "41", 40), ("body:10", "22", 22), ("body:19", "18", 18), ("body:31", "37", 36), ("body:34", "10", 10)]
def instr_759_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 762), ("body:7", "ACT-LXXI-1973", 102), ("body:8", "ACT-XLV-1860", 652), ("body:25", "ORD-X-1961", 87), ("body:29", "Companies Ordinance, 1984", 962), ("body:43", "ACT-I-1894", 409), ("sch2:partI/1", "ACT-IX-1890", 762), ("sch2:partI/w", "ACT-XI-1886", 870), ("sch2:partI/a", "ACT-XLV-1860", 652), ("sch2:partII/2", "ACT-VII-1977", 655)]
def instr_759_defRefs : List (String × String × Nat) :=
  [("sch2:partI/3", "railway employee", 17), ("sch2:partI/4", "licensee", 11), ("sch2:partI/a", "Authority", 2), ("sch2:partI/i", "Authority", 2), ("sch2:partI/7", "Authority", 2), ("sch2:partI/14A", "licensee", 11), ("sch2:partI/12", "Act", 1), ("sch2:partI/a", "Act", 1), ("sch2:partI/16", "licensee", 11), ("sch2:partI/18", "rolling stock", 25), ("sch2:partI/19", "Act", 1), ("sch2:partI/21", "Act", 1), ("sch2:partI/22", "rolling stock", 25), ("sch2:partI/23", "Act", 1)]
def instr_759 : Instr :=
  { code := "ORD-XCII-2002",
    title := "Railway Regulatory Authority Ordinance, 2002",
    year := 2002,
    sections := instr_759_sections,
    defs := instr_759_defs,
    internalRefs := instr_759_internalRefs,
    externalRefs := instr_759_externalRefs,
    defRefs := instr_759_defRefs }
theorem instr_759_internal : internalFaults instr_759 = [] := by decide +kernel
theorem instr_759_omitted : omittedRefFaults instr_759 = [] := by decide +kernel
theorem instr_759_external : externalFaults statuteIndex instr_759 = [("body:29", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_759_defrefs : defRefFaults instr_759 = [] := by decide +kernel

-- ORD-XIX-1944: Railway Stores (Unlawful Possession) Ordinance, 1944
def instr_760_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:railway stores"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_760_defs : List String :=
  ["railway stores"]
def instr_760_internalRefs : List (String × String × Nat) :=
  []
def instr_760_externalRefs : List (String × String × Nat) :=
  []
def instr_760_defRefs : List (String × String × Nat) :=
  []
def instr_760 : Instr :=
  { code := "ORD-XIX-1944",
    title := "Railway Stores (Unlawful Possession) Ordinance, 1944",
    year := 1944,
    sections := instr_760_sections,
    defs := instr_760_defs,
    internalRefs := instr_760_internalRefs,
    externalRefs := instr_760_externalRefs,
    defRefs := instr_760_defRefs }
theorem instr_760_internal : internalFaults instr_760 = [] := by decide +kernel
theorem instr_760_omitted : omittedRefFaults instr_760 = [] := by decide +kernel
theorem instr_760_external : externalFaults statuteIndex instr_760 = [] := by decide +kernel
theorem instr_760_defrefs : defRefFaults instr_760 = [] := by decide +kernel

-- ACT-XXV-1941: Railways (Local Authorities, Taxation) Act, 1941
def instr_761_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(6)", "def:local authority"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_761_defs : List String :=
  ["local authority"]
def instr_761_internalRefs : List (String × String × Nat) :=
  []
def instr_761_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-1897", 287), ("body:2", "ACT-IX-1890", 762)]
def instr_761_defRefs : List (String × String × Nat) :=
  []
def instr_761 : Instr :=
  { code := "ACT-XXV-1941",
    title := "Railways (Local Authorities, Taxation) Act, 1941",
    year := 1941,
    sections := instr_761_sections,
    defs := instr_761_defs,
    internalRefs := instr_761_internalRefs,
    externalRefs := instr_761_externalRefs,
    defRefs := instr_761_defRefs }
theorem instr_761_internal : internalFaults instr_761 = [] := by decide +kernel
theorem instr_761_omitted : omittedRefFaults instr_761 = [] := by decide +kernel
theorem instr_761_external : externalFaults statuteIndex instr_761 = [] := by decide +kernel
theorem instr_761_defrefs : defRefFaults instr_761 = [] := by decide +kernel

-- ACT-XII-1947: Railways (Transport of Goods) Act, 1947
def instr_762_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(a)", "def:grains and pulses"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "11", omitted := false, subs := [] }]
def instr_762_defs : List String :=
  ["grains and pulses"]
def instr_762_internalRefs : List (String × String × Nat) :=
  []
def instr_762_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 762), ("body:4", "ACT-IX-1890", 762), ("body:5", "ACT-IX-1890", 762)]
def instr_762_defRefs : List (String × String × Nat) :=
  []
def instr_762 : Instr :=
  { code := "ACT-XII-1947",
    title := "Railways (Transport of Goods) Act, 1947",
    year := 1947,
    sections := instr_762_sections,
    defs := instr_762_defs,
    internalRefs := instr_762_internalRefs,
    externalRefs := instr_762_externalRefs,
    defRefs := instr_762_defRefs }
theorem instr_762_internal : internalFaults instr_762 = [] := by decide +kernel
theorem instr_762_omitted : omittedRefFaults instr_762 = [] := by decide +kernel
theorem instr_762_external : externalFaults statuteIndex instr_762 = [] := by decide +kernel
theorem instr_762_defrefs : defRefFaults instr_762 = [] := by decide +kernel

-- ACT-IX-1890: Railways Act, 1890
def instr_763_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "def:accident", "def:Authority", "def:Collector", "def:ferry", "def:goods", "def:inland water", "def:licence", "def:licensee", "def:one kilogram", "def:Ordinance", "def:pass", "def:railway", "def:railway administration", "def:railway employee", "def:rate", "def:rolling-stock", "def:terminals", "def:through traffic", "def:ticket", "def:traffic", "def:tramway"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8A", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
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
   { ctx := "body", label := "27", omitted := true, subs := [] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := true, subs := [] },
   { ctx := "body", label := "35", omitted := true, subs := [] },
   { ctx := "body", label := "36", omitted := true, subs := [] },
   { ctx := "body", label := "37", omitted := true, subs := [] },
   { ctx := "body", label := "38", omitted := true, subs := [] },
   { ctx := "body", label := "39", omitted := true, subs := [] },
   { ctx := "body", label := "40", omitted := true, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := true, subs := [] },
   { ctx := "body", label := "43", omitted := true, subs := [] },
   { ctx := "body", label := "44", omitted := true, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46A", omitted := true, subs := [] },
   { ctx := "body", label := "46B", omitted := true, subs := [] },
   { ctx := "body", label := "47", omitted := true, subs := [] },
   { ctx := "body", label := "48", omitted := true, subs := [] },
   { ctx := "body", label := "49", omitted := true, subs := [] },
   { ctx := "body", label := "50", omitted := true, subs := [] },
   { ctx := "body", label := "51", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := true, subs := [] },
   { ctx := "body", label := "82", omitted := true, subs := [] },
   { ctx := "body", label := "82A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := true, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "113A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "114", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := [] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "130A", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "131A", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "133A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := true, subs := [] },
   { ctx := "body", label := "140", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := true, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "146", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "149", omitted := true, subs := [] },
   { ctx := "body", label := "150", omitted := true, subs := [] }]
def instr_763_defs : List String :=
  ["accident", "Authority", "Collector", "ferry", "goods", "inland water", "licence", "licensee", "one kilogram", "Ordinance", "pass", "railway", "railway administration", "railway employee", "rate", "rolling-stock", "terminals", "through traffic", "ticket", "traffic", "tramway"]
def instr_763_internalRefs : List (String × String × Nat) :=
  [("body:78", "58", 58), ("body:87", "13", 10), ("body:87", "13", 10), ("body:89", "54", 54), ("body:89", "65", 65), ("body:89", "54", 54), ("body:89", "65", 65), ("body:92", "85", 86), ("body:93", "53", 53), ("body:93", "63", 63), ("body:93", "53", 53), ("body:93", "63", 63), ("body:94", "62", 62), ("body:94", "62", 62), ("body:95", "64", 64), ("body:95", "64", 64), ("body:96", "83", 84), ("body:96", "84", 85), ("body:96", "83", 84), ("body:96", "84", 85), ("body:99", "60", 60), ("body:99", "60", 60), ("body:102", "63", 63), ("body:103", "83", 84), ("body:103", "84", 85), ("body:106", "58", 58), ("body:107", "59", 59), ("body:109", "63", 63), ("body:109", "63", 63), ("body:112", "68", 68), ("body:113", "69", 69), ("body:113", "68", 68), ("body:113A", "69", 69), ("body:113A", "113", 112), ("body:115", "112", 111), ("body:117", "71", 71), ("body:117", "71", 71), ("body:131", "100", 99), ("body:131", "101", 100), ("body:131", "130", 130), ("body:132", "113", 112), ("body:143", "22", 20), ("body:143", "34", 32), ("body:143", "84", 85), ("body:143", "47", 47), ("body:147", "8A", 5), ("body:147", "11", 8), ("body:148", "3", 2), ("body:148", "3", 2), ("body:148", "5", 154), ("body:148", "21", 19), ("body:148", "83", 84), ("body:148", "100", 99), ("body:148", "101", 100), ("body:148", "103", 102), ("body:148", "104", 103), ("body:148", "121", 121), ("body:148", "122", 122), ("body:148", "125", 125)]
def instr_763_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XCII-2002", 758), ("body:3", "ACT-XI-1886", 870), ("body:10", "ACT-I-1894", 409), ("body:59", "ACT-IV-1884", 233), ("body:72", "ACT-IX-1872", 122), ("body:72", "ACT-III-1865", 74), ("body:83", "ACT-XLV-1860", 652), ("body:112", "ACT-XLV-1860", 652), ("body:125", "ACT-I-1871", 76), ("body:125", "ACT-I-1871", 76), ("body:125", "ACT-I-1871", 76), ("body:125", "Catt1e-trespass Act, 1871", 962), ("body:126", "ACT-VI-1908", 232), ("body:130", "ACT-XLV-1860", 652), ("body:131A", "ACT-V-1898", 109), ("body:132", "ACT-V-1898", 109), ("body:133A", "ACT-V-1898", 109), ("body:135", "ACT-X-1897", 287), ("body:137", "ACT-XLV-1860", 652), ("body:141", "ACT-VI-1898", 696), ("body:145", "ACT-V-1898", 109)]
def instr_763_defRefs : List (String × String × Nat) :=
  [("body:14A", "licensee", 7), ("body:148", "railway", 11)]
def instr_763 : Instr :=
  { code := "ACT-IX-1890",
    title := "Railways Act, 1890",
    year := 1890,
    sections := instr_763_sections,
    defs := instr_763_defs,
    internalRefs := instr_763_internalRefs,
    externalRefs := instr_763_externalRefs,
    defRefs := instr_763_defRefs }
theorem instr_763_internal : internalFaults instr_763 = [("body:148", "5")] := by decide +kernel
theorem instr_763_omitted : omittedRefFaults instr_763 = [("body:143", "22"), ("body:143", "34"), ("body:143", "47"), ("body:148", "21")] := by decide +kernel
theorem instr_763_external : externalFaults statuteIndex instr_763 = [("body:125", "Catt1e-trespass Act, 1871")] := by decide +kernel
theorem instr_763_defrefs : defRefFaults instr_763 = [] := by decide +kernel

-- PO-33-1962: Railways Order, 1962
def instr_764_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Board", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "cl:(d)", "cl:(e)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_764_defs : List String :=
  ["Board", "prescribed"]
def instr_764_internalRefs : List (String × String × Nat) :=
  []
def instr_764_externalRefs : List (String × String × Nat) :=
  [("body:4", "Railway Board Ordinance, 1959", 962), ("body:4", "ACT-IX-1890", 762), ("body:4A", "ORD-XCII-2002", 758), ("body:4A", "ACT-XXXV-2022", 277)]
def instr_764_defRefs : List (String × String × Nat) :=
  []
def instr_764 : Instr :=
  { code := "PO-33-1962",
    title := "Railways Order, 1962",
    year := 1962,
    sections := instr_764_sections,
    defs := instr_764_defs,
    internalRefs := instr_764_internalRefs,
    externalRefs := instr_764_externalRefs,
    defRefs := instr_764_defRefs }
theorem instr_764_internal : internalFaults instr_764 = [] := by decide +kernel
theorem instr_764_omitted : omittedRefFaults instr_764 = [] := by decide +kernel
theorem instr_764_external : externalFaults statuteIndex instr_764 = [("body:4", "Railway Board Ordinance, 1959")] := by decide +kernel
theorem instr_764_defrefs : defRefFaults instr_764 = [] := by decide +kernel

-- ACT-XVII-2011: Recognition and Enforcement (Arbitration Agreement and Foreign Arbitral) Act, 2011
def instr_765_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Article", "def:Contracting State", "def:Convention", "def:Court", "def:foreign arbitral award"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] }]
def instr_765_defs : List String :=
  ["Article", "Contracting State", "Convention", "Court", "foreign arbitral award"]
def instr_765_internalRefs : List (String × String × Nat) :=
  [("body:6", "7", 6), ("body:10", "2", 1)]
def instr_765_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1908", 108), ("body:3", "ACT-V-1908", 108), ("body:10", "Arbitration (Protocol and Convention) Act, 1937", 962)]
def instr_765_defRefs : List (String × String × Nat) :=
  []
def instr_765 : Instr :=
  { code := "ACT-XVII-2011",
    title := "Recognition and Enforcement (Arbitration Agreement and Foreign Arbitral) Act, 2011",
    year := 2011,
    sections := instr_765_sections,
    defs := instr_765_defs,
    internalRefs := instr_765_internalRefs,
    externalRefs := instr_765_externalRefs,
    defRefs := instr_765_defRefs }
theorem instr_765_internal : internalFaults instr_765 = [] := by decide +kernel
theorem instr_765_omitted : omittedRefFaults instr_765 = [] := by decide +kernel
theorem instr_765_external : externalFaults statuteIndex instr_765 = [("body:10", "Arbitration (Protocol and Convention) Act, 1937")] := by decide +kernel
theorem instr_765_defrefs : defRefFaults instr_765 = [] := by decide +kernel

-- ACT-XIX-1853: Recusant Witnesses Act, 1853
def instr_766_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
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
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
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
   { ctx := "body", label := "39", omitted := true, subs := [] },
   { ctx := "body", label := "40", omitted := true, subs := [] },
   { ctx := "body", label := "41", omitted := true, subs := [] },
   { ctx := "body", label := "42", omitted := true, subs := [] },
   { ctx := "body", label := "43", omitted := true, subs := [] },
   { ctx := "body", label := "44", omitted := true, subs := [] }]
def instr_766_defs : List String :=
  []
def instr_766_internalRefs : List (String × String × Nat) :=
  []
def instr_766_externalRefs : List (String × String × Nat) :=
  []
def instr_766_defRefs : List (String × String × Nat) :=
  []
def instr_766 : Instr :=
  { code := "ACT-XIX-1853",
    title := "Recusant Witnesses Act, 1853",
    year := 1853,
    sections := instr_766_sections,
    defs := instr_766_defs,
    internalRefs := instr_766_internalRefs,
    externalRefs := instr_766_externalRefs,
    defRefs := instr_766_defRefs }
theorem instr_766_internal : internalFaults instr_766 = [] := by decide +kernel
theorem instr_766_omitted : omittedRefFaults instr_766 = [] := by decide +kernel
theorem instr_766_external : externalFaults statuteIndex instr_766 = [] := by decide +kernel
theorem instr_766_defrefs : defRefFaults instr_766 = [] := by decide +kernel

end PkLaw.Gen
