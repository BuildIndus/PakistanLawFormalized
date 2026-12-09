-- shard-weight: 89276 heavy=false
-- Generated shard pk-acts-21 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-II-1882, ACT-II-1965, ACT-VII-1956, ACT-XX-1948, ACT-XIV-1948, ACT-XXXV-2021, ACT-X-1918, ACT-XIII-1880, ACT-LXXIV-1950, ACT-LXIII-1975, ACT-XIII-2026, ORD-LII-2002, ACT-XXX-2018-2, ORD-XLVI-1961, ACT-XXIII-1943, ORD-VII-1941, ORD-XXXII-1971, ACT-XXIII-1863, ACT-V-1967, ORD-VII-1959, ACT-XVIII-1958, ORD-XXVIII-1959, ACT-XVII-1958, PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965, ACT-III-1963, ORD-XX-1961, ORD-II-1962, ORD-VI-1960, ORD-XXXV-1959, ACT-XLV-1958, ACT-XXXVI-1958, ACT-XXXIV-1958, ORD-XXX-1961, ACT-XX-1958, ORD-XLII-1959, ORD-XXII-1962-2, ORD-XI-1960, ORD-XIV-1960, ACT-XXV-1958, ORD-XI-1959, ORD-V-1960, ACT-IV-1958, ORD-IV-1963, ACT-XXXIX-2018, ACT-XVII-1967, ORD-XXXI-1960, ORD-XXXII-1958, ACT-XXXII-1958, ACT-V-1962, ACT-XXXIII-1958, ORD-XX-1970-2, ORD-II-1960, ACT-I-2019, ACT-XIX-1964, ORD-XI-1962, ORD-XV-1960, ORD-XIII-1970, ACT-XXX-1958, ORD-LVIII-1959, PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969, ACT-III-1972, ORD-XXXIV-1959, ACT-XXXVIII-1958, ORD-VIII-1962, ORD-XXII-1959, ACT-V-1958, ORD-XVIII-1959, ORD-XXVII-1958, ORD-XX-1958, ACT-V-1913, ACT-VIII-1912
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

-- ACT-II-1882: Trust Act, 1882
def instr_883_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:registered"] },
   { ctx := "body", label := "4", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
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
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "96", omitted := false, subs := [] }]
def instr_883_defs : List String :=
  ["registered"]
def instr_883_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:16", "20", 19), ("body:20A", "20", 19), ("body:20A", "20", 19), ("body:21", "20", 19), ("body:23", "20", 19), ("body:23", "20", 19), ("body:23", "20", 19), ("body:26", "13", 12), ("body:26", "15", 14), ("body:30", "23", 23), ("body:30", "26", 26), ("body:36", "17", 16), ("body:40", "20", 19), ("body:41", "20", 19), ("body:64", "63", 63), ("body:64", "63", 63), ("body:72", "11", 10), ("body:74", "73", 73), ("body:75", "73", 73), ("body:75", "74", 74)]
def instr_883_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1872", 122), ("body:3", "ACT-IX-1872", 122), ("body:13", "Indian Registration Act, 1877", 962), ("body:20", "Part XIII of the Government of India Act, 1935", 962), ("body:21", "ACT-XIX-1883", 411), ("body:64", "ACT-IX-1872", 122), ("body:82", "ACT-V-1908", 108)]
def instr_883_defRefs : List (String × String × Nat) :=
  []
def instr_883 : Instr :=
  { code := "ACT-II-1882",
    title := "Trust Act, 1882",
    year := 1882,
    sections := instr_883_sections,
    defs := instr_883_defs,
    internalRefs := instr_883_internalRefs,
    externalRefs := instr_883_externalRefs,
    defRefs := instr_883_defRefs }
theorem instr_883_internal : internalFaults instr_883 = [] := by decide +kernel
theorem instr_883_omitted : omittedRefFaults instr_883 = [] := by decide +kernel
theorem instr_883_external : externalFaults statuteIndex instr_883 = [("body:13", "Indian Registration Act, 1877"), ("body:20", "Part XIII of the Government of India Act, 1935")] := by decide +kernel
theorem instr_883_defrefs : defRefFaults instr_883 = [] := by decide +kernel

-- ACT-II-1965: Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965
def instr_884_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(cc)", "cl:(ccc)", "cl:(cccc)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:approved", "def:Committee", "def:Council", "def:Homoeopathy", "def:Homeopath", "def:list", "def:meeting", "def:misconduct", "def:prescribed", "def:President", "def:qualified", "def:recognized", "def:register", "def:registered practitioner", "def:Registrar", "def:Tabib", "def:Unani and Ayurvedic systems of medicine", "def:Vaid", "def:Vice-President"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := true, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := true, subs := [] },
   { ctx := "body", label := "35", omitted := true, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "37A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] }]
def instr_884_defs : List String :=
  ["approved", "Committee", "Council", "Homoeopathy", "Homeopath", "list", "meeting", "misconduct", "prescribed", "President", "qualified", "recognized", "register", "registered practitioner", "Registrar", "Tabib", "Unani and Ayurvedic systems of medicine", "Vaid", "Vice-President"]
def instr_884_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "27", 26), ("body:12", "13", 12), ("body:13", "22", 21), ("body:33", "25", 24), ("body:36", "33", 32), ("body:37A", "17", 16), ("body:41", "36", 35)]
def instr_884_externalRefs : List (String × String × Nat) :=
  [("body:2", "Ayurvedic and Homoeopathic Practitioners (Amendment) Ordinance, 1978", 962), ("body:16", "ACT-XLV-1860", 652), ("body:24", "Medical and Dental Council Ordinance, 1962", 962)]
def instr_884_defRefs : List (String × String × Nat) :=
  []
def instr_884 : Instr :=
  { code := "ACT-II-1965",
    title := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965",
    year := 1965,
    sections := instr_884_sections,
    defs := instr_884_defs,
    internalRefs := instr_884_internalRefs,
    externalRefs := instr_884_externalRefs,
    defRefs := instr_884_defRefs }
theorem instr_884_internal : internalFaults instr_884 = [] := by decide +kernel
theorem instr_884_omitted : omittedRefFaults instr_884 = [("body:2", "27"), ("body:33", "25")] := by decide +kernel
theorem instr_884_external : externalFaults statuteIndex instr_884 = [("body:2", "Ayurvedic and Homoeopathic Practitioners (Amendment) Ordinance, 1978"), ("body:24", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_884_defrefs : defRefFaults instr_884 = [] := by decide +kernel

-- ACT-VII-1956: United Nations (Declaration of Death of Missing Persons) Act, 1956
def instr_885_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] }]
def instr_885_defs : List String :=
  []
def instr_885_internalRefs : List (String × String × Nat) :=
  []
def instr_885_externalRefs : List (String × String × Nat) :=
  [("body:5", "(Repeal.) Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_885_defRefs : List (String × String × Nat) :=
  []
def instr_885 : Instr :=
  { code := "ACT-VII-1956",
    title := "United Nations (Declaration of Death of Missing Persons) Act, 1956",
    year := 1956,
    sections := instr_885_sections,
    defs := instr_885_defs,
    internalRefs := instr_885_internalRefs,
    externalRefs := instr_885_externalRefs,
    defRefs := instr_885_defRefs }
theorem instr_885_internal : internalFaults instr_885 = [] := by decide +kernel
theorem instr_885_omitted : omittedRefFaults instr_885 = [] := by decide +kernel
theorem instr_885_external : externalFaults statuteIndex instr_885 = [("body:5", "(Repeal.) Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_885_defrefs : defRefFaults instr_885 = [] := by decide +kernel

-- ACT-XX-1948: United Nations (Privileges and Immunities) Act, 1948
def instr_886_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_886_defs : List String :=
  []
def instr_886_internalRefs : List (String × String × Nat) :=
  []
def instr_886_externalRefs : List (String × String × Nat) :=
  []
def instr_886_defRefs : List (String × String × Nat) :=
  []
def instr_886 : Instr :=
  { code := "ACT-XX-1948",
    title := "United Nations (Privileges and Immunities) Act, 1948",
    year := 1948,
    sections := instr_886_sections,
    defs := instr_886_defs,
    internalRefs := instr_886_internalRefs,
    externalRefs := instr_886_externalRefs,
    defRefs := instr_886_defRefs }
theorem instr_886_internal : internalFaults instr_886 = [] := by decide +kernel
theorem instr_886_omitted : omittedRefFaults instr_886 = [] := by decide +kernel
theorem instr_886_external : externalFaults statuteIndex instr_886 = [] := by decide +kernel
theorem instr_886_defrefs : defRefFaults instr_886 = [] := by decide +kernel

-- ACT-XIV-1948: United Nations (Security Council) Act, 1948
def instr_887_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_887_defs : List String :=
  []
def instr_887_internalRefs : List (String × String × Nat) :=
  []
def instr_887_externalRefs : List (String × String × Nat) :=
  []
def instr_887_defRefs : List (String × String × Nat) :=
  []
def instr_887 : Instr :=
  { code := "ACT-XIV-1948",
    title := "United Nations (Security Council) Act, 1948",
    year := 1948,
    sections := instr_887_sections,
    defs := instr_887_defs,
    internalRefs := instr_887_internalRefs,
    externalRefs := instr_887_externalRefs,
    defRefs := instr_887_defRefs }
theorem instr_887_internal : internalFaults instr_887 = [] := by decide +kernel
theorem instr_887_omitted : omittedRefFaults instr_887 = [] := by decide +kernel
theorem instr_887_external : externalFaults statuteIndex instr_887 = [] := by decide +kernel
theorem instr_887_defrefs : defRefFaults instr_887 = [] := by decide +kernel

-- ACT-XXXV-2021: University of Islamabad Act, 2021
def instr_888_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "def:Academic Council", "def:Authority", "def:Board of Governors", "def:Chancellor", "def:Controller Examinations", "def:Commission", "def:Constituent College", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Foundation", "def:Government", "def:Patron", "def:Prescribed", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Treasurer", "def:Teachers", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxxi)", "scl:(xxx)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "cl:(c)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] }]
def instr_888_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chancellor", "Controller Examinations", "Commission", "Constituent College", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Foundation", "Government", "Patron", "Prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Treasurer", "Teachers", "University", "University Teacher"]
def instr_888_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 23), ("body:2", "9", 8), ("body:2", "12", 11), ("body:3", "16", 15), ("body:9", "20", 19), ("body:17", "24", 23), ("body:18", "26", 25), ("body:18", "27", 26), ("body:18", "28", 27), ("body:20", "24", 23), ("body:22", "24", 23), ("body:24", "17", 16), ("body:24", "20", 19), ("body:24", "22", 21), ("body:27", "6", 5)]
def instr_888_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311)]
def instr_888_defRefs : List (String × String × Nat) :=
  []
def instr_888 : Instr :=
  { code := "ACT-XXXV-2021",
    title := "University of Islamabad Act, 2021",
    year := 2021,
    sections := instr_888_sections,
    defs := instr_888_defs,
    internalRefs := instr_888_internalRefs,
    externalRefs := instr_888_externalRefs,
    defRefs := instr_888_defRefs }
theorem instr_888_internal : internalFaults instr_888 = [] := by decide +kernel
theorem instr_888_omitted : omittedRefFaults instr_888 = [] := by decide +kernel
theorem instr_888_external : externalFaults statuteIndex instr_888 = [] := by decide +kernel
theorem instr_888_defrefs : defRefFaults instr_888 = [] := by decide +kernel

-- ACT-X-1918: Usurious Loans Act, 1918
def instr_889_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "def:Interest", "def:Loan", "def:Suit to which this Act applies"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "expl", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_889_defs : List String :=
  ["Interest", "Loan", "Suit to which this Act applies"]
def instr_889_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_889_externalRefs : List (String × String × Nat) :=
  [("body:3", "Usury Laws Repeal Act, 1855", 962), ("body:3", "ACT-IV-1882", 875)]
def instr_889_defRefs : List (String × String × Nat) :=
  []
def instr_889 : Instr :=
  { code := "ACT-X-1918",
    title := "Usurious Loans Act, 1918",
    year := 1918,
    sections := instr_889_sections,
    defs := instr_889_defs,
    internalRefs := instr_889_internalRefs,
    externalRefs := instr_889_externalRefs,
    defRefs := instr_889_defRefs }
theorem instr_889_internal : internalFaults instr_889 = [] := by decide +kernel
theorem instr_889_omitted : omittedRefFaults instr_889 = [] := by decide +kernel
theorem instr_889_external : externalFaults statuteIndex instr_889 = [("body:3", "Usury Laws Repeal Act, 1855")] := by decide +kernel
theorem instr_889_defrefs : defRefFaults instr_889 = [] := by decide +kernel

-- ACT-XIII-1880: Vaccination Act, 1880
def instr_890_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "def:Municipal Commissioners", "def:parent", "def:guardian", "def:unprotected child", "def:inoculation", "def:vaccination-circle", "def:vaccinator", "def:vaccination-season"] },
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
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_890_defs : List String :=
  ["Municipal Commissioners", "parent", "guardian", "unprotected child", "inoculation", "vaccination-circle", "vaccinator", "vaccination-season"]
def instr_890_internalRefs : List (String × String × Nat) :=
  [("body:21", "19", 18), ("body:21", "20", 19)]
def instr_890_externalRefs : List (String × String × Nat) :=
  []
def instr_890_defRefs : List (String × String × Nat) :=
  []
def instr_890 : Instr :=
  { code := "ACT-XIII-1880",
    title := "Vaccination Act, 1880",
    year := 1880,
    sections := instr_890_sections,
    defs := instr_890_defs,
    internalRefs := instr_890_internalRefs,
    externalRefs := instr_890_externalRefs,
    defRefs := instr_890_defRefs }
theorem instr_890_internal : internalFaults instr_890 = [] := by decide +kernel
theorem instr_890_omitted : omittedRefFaults instr_890 = [] := by decide +kernel
theorem instr_890_external : externalFaults statuteIndex instr_890 = [] := by decide +kernel
theorem instr_890_defrefs : defRefFaults instr_890 = [] := by decide +kernel

-- ACT-LXXIV-1950: Vagrancy (Capital of the Federation) Act, 1950
def instr_891_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "prov", "def:Child", "def:Poor House", "def:Prescribed", "def:Public place", "def:Special Magistrate", "def:Vagrant", "def:vagrant"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_891_defs : List String :=
  ["Child", "Poor House", "Prescribed", "Public place", "Special Magistrate", "Vagrant", "vagrant"]
def instr_891_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3), ("body:7", "5", 4), ("body:7", "11", 10), ("body:8", "7", 6), ("body:9", "5", 4), ("body:9", "6", 5), ("body:9", "7", 6), ("body:14", "13", 12), ("body:15", "13", 12)]
def instr_891_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 109)]
def instr_891_defRefs : List (String × String × Nat) :=
  []
def instr_891 : Instr :=
  { code := "ACT-LXXIV-1950",
    title := "Vagrancy (Capital of the Federation) Act, 1950",
    year := 1950,
    sections := instr_891_sections,
    defs := instr_891_defs,
    internalRefs := instr_891_internalRefs,
    externalRefs := instr_891_externalRefs,
    defRefs := instr_891_defRefs }
theorem instr_891_internal : internalFaults instr_891 = [] := by decide +kernel
theorem instr_891_omitted : omittedRefFaults instr_891 = [] := by decide +kernel
theorem instr_891_external : externalFaults statuteIndex instr_891 = [] := by decide +kernel
theorem instr_891_defrefs : defRefFaults instr_891 = [] := by decide +kernel

-- ACT-LXIII-1975: Validation of Laws Act, 1975
def instr_892_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "40", omitted := false, subs := [] },
   { ctx := "sch1", label := "41", omitted := false, subs := [] },
   { ctx := "sch1", label := "42", omitted := false, subs := [] },
   { ctx := "sch1", label := "43", omitted := false, subs := [] },
   { ctx := "sch1", label := "44", omitted := false, subs := [] },
   { ctx := "sch1", label := "45", omitted := false, subs := [] },
   { ctx := "sch1", label := "46", omitted := false, subs := [] },
   { ctx := "sch1", label := "47", omitted := false, subs := [] },
   { ctx := "sch1", label := "48", omitted := false, subs := [] },
   { ctx := "sch1", label := "49", omitted := false, subs := [] },
   { ctx := "sch1", label := "50", omitted := false, subs := [] },
   { ctx := "sch1", label := "51", omitted := false, subs := [] },
   { ctx := "sch1", label := "52", omitted := false, subs := [] },
   { ctx := "sch1", label := "53", omitted := false, subs := [] },
   { ctx := "sch1", label := "54", omitted := false, subs := [] },
   { ctx := "sch1", label := "55", omitted := false, subs := [] },
   { ctx := "sch1", label := "56", omitted := false, subs := [] },
   { ctx := "sch1", label := "57", omitted := false, subs := [] },
   { ctx := "sch1", label := "58", omitted := false, subs := [] },
   { ctx := "sch1", label := "59", omitted := false, subs := [] },
   { ctx := "sch1", label := "60", omitted := false, subs := [] },
   { ctx := "sch1", label := "61", omitted := false, subs := [] },
   { ctx := "sch1", label := "62", omitted := false, subs := [] },
   { ctx := "sch1", label := "63", omitted := false, subs := [] },
   { ctx := "sch1", label := "64", omitted := false, subs := [] },
   { ctx := "sch1", label := "65", omitted := false, subs := [] },
   { ctx := "sch1", label := "66", omitted := false, subs := [] },
   { ctx := "sch1", label := "67", omitted := false, subs := [] },
   { ctx := "sch1", label := "68", omitted := false, subs := [] },
   { ctx := "sch1", label := "69", omitted := false, subs := [] },
   { ctx := "sch1", label := "70", omitted := false, subs := [] },
   { ctx := "sch1", label := "71", omitted := false, subs := [] },
   { ctx := "sch1", label := "72", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "40", omitted := false, subs := [] },
   { ctx := "sch1", label := "41", omitted := false, subs := [] },
   { ctx := "sch1", label := "42", omitted := false, subs := [] },
   { ctx := "sch1", label := "43", omitted := false, subs := [] },
   { ctx := "sch1", label := "44", omitted := false, subs := [] },
   { ctx := "sch1", label := "45", omitted := false, subs := [] },
   { ctx := "sch1", label := "46", omitted := false, subs := [] },
   { ctx := "sch1", label := "47", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "16", omitted := false, subs := [] }]
def instr_892_defs : List String :=
  []
def instr_892_internalRefs : List (String × String × Nat) :=
  []
def instr_892_externalRefs_0 : List (String × String × Nat) :=
  [("sch1:1", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("sch1:2", "High Courts (Establishment) Order, 1970", 962), ("sch1:3", "High Court Judges (Leave, Pension and Privileges) Order, 1970", 962), ("sch1:4", "Preparation of Electoral Rolls (Centrally Administered Tribal Areas) Order, 1970", 962), ("sch1:5", "High Court Judges (Leave, Pension and Privileges) (Amendment) Order, 1970", 962), ("sch1:6", "High Courts (Establishment) (Amendment) Order, 1970", 962), ("sch1:7", "High Courts (Establishment) (Second Amendment) Order, 1970", 962), ("sch1:8", "Judges (Compulsory Leave) Order, 1970", 962), ("sch1:9", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971", 962), ("sch1:10", "West Pakistan Statutory Corporations (Financing) Order, 1971", 962), ("sch1:11", "West Pakistan Water and Power Development Authority (Financing) Order, 1971", 962), ("sch1:12", "Pakistan Western Railway (Budgetary Arrangements and Investments) Order, 1971", 962), ("sch1:13", "Distribution of Revenues Order, 1971", 962), ("sch1:14", "Islamabad Capital Territory (Administration) Order, 1971", 962), ("sch1:15", "(Special Court) Order, 1971", 962), ("sch1:16", "West Pakistan Rangers (Reconstitution) Order, 1971", 962), ("sch1:17", "Sitting of the Supreme Court Order, 1971", 962), ("sch1:1", "Improper Acquisition of Property (Special Committees) Ordinance, 1969", 962), ("sch1:2", "International Monetary Fund and Bank (Amendment) Ordinance, 1969", 962), ("sch1:3", "State Bank of Pakistan (Amendment) Ordinance, 1969", 962), ("sch1:4", "Improper Acquisition of Property (Special Committees) (Amendment) Ordinance, 1969", 962), ("sch1:5", "British Statutes (Application to Pakistan) Repeal Ordinance, 1969", 962), ("sch1:6", "Income-tax (Amendment) Ordinance, 1969", 962), ("sch1:7", "Sales Tax (Amendment) Ordinance, 1969", 962), ("sch1:8", "Finance Ordinance, 1969", 962), ("sch1:9", "Securities and Exchange Ordinance, 1969", 962), ("sch1:10", "Improper Acquisition of Property (Special Committees) (Second Amendment) Ordinance, 1969", 962), ("sch1:11", "ORD-XIX-1969", 162), ("sch1:12", "Code of Criminal Procedure (Amendment) Ordinance, 1969", 962), ("sch1:14", "Industrial Relations Ordinance, 1969", 962), ("sch1:15", "Equity Participation Fund Ordinance, 1970", 962), ("sch1:16", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1970", 962), ("sch1:17", "State Bank of Pakistan (Amendment) Ordinance, 1970", 962), ("sch1:18", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("sch1:19", "Code of Civil Procedure (Amendment) Ordinance, 1970", 962), ("sch1:20", "ORD-VII-1970", 80), ("sch1:21", "Imports and Exports (Control) (Amendment) Ordinance, 1970", 962), ("sch1:22", "Chartered Accountants (Amendment) Ordinance, 1970", 962), ("sch1:23", "Wireless Telegraphy (Amendment) Ordinance, 1970", 962), ("sch1:24", "Finance Ordinance, 1970", 962), ("sch1:25", "Companies Profits (Workers Participation) (Amendment) Ordinance, 1970", 962), ("sch1:26", "National and Provincial Assemblies (Elections) Ordinance, 1970", 962), ("sch1:27", "National Bank of Pakistan (Amendment) Ordinance, 1970", 962)]
def instr_892_externalRefs_1 : List (String × String × Nat) :=
  [("sch1:28", "Sales Tax (Amendment) Ordinance, 1970", 962), ("sch1:29", "Census (Amendment) Ordinance, 1970", 962), ("sch1:30", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1970", 962), ("sch1:31", "National and Provincial Assemblies (Elections) (Second Amendment) Ordinance, 1970", 962), ("sch1:32", "Industrial Relations (Amendment) Ordinance, 1970", 962), ("sch1:33", "ORD-XX-1970", 839), ("sch1:34", "National and Provincial Assemblies (Elections) (Third Amendment) Ordinance, 1970", 962), ("sch1:35", "ORD-XXII-1970", 642), ("sch1:36", "National and Provincial Assemblies (Elections) (Fourth Amendment) Ordinance, 1970", 962), ("sch1:37", "Cotton (Amendment) Ordinance, 1970", 962), ("sch1:38", "Insurance (Amendment) Ordinance, 1970", 962), ("sch1:39", "National and Provincial Assemblies (Elections) (Fifth Amendment) Ordinance, 1970", 962), ("sch1:40", "Tax Laws (Amendment) Ordinance, 1971", 962), ("sch1:41", "ORD-II-1971", 10), ("sch1:42", "Oil and Gas Development Corporation (Amendment) Ordinance, 1971", 962), ("sch1:43", "Trade Marks (Amendment) Ordinance, 1971", 962), ("sch1:44", "Pakistan Tobacco Board (Amendment) Ordinance, 1971", 962), ("sch1:45", "Commander-in-Chief (Delegation of Powers) Ordinance, 1971", 962), ("sch1:46", "Banking Companies (Amendment) Ordinance, 1971", 962), ("sch1:47", "Regulation of Mines and Oil-fields and Mineral Development (Government Control) (Amendment) Ordinance, 1971", 962), ("sch1:48", "ORD-IX-1971", 41), ("sch1:49", "Price Equalization Surcharge (Validation) Ordinance, 1971", 962), ("sch1:50", "ORD-XI-1971", 552), ("sch1:51", "Investment Corporation of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:52", "Pakistan Army Act (Amendment) Ordinance, 1971", 962), ("sch1:53", "Finance Ordinance, 1971", 962), ("sch1:54", "Railway Surcharge (Pakistan Western Railway) Ordinance, 1971", 962), ("sch1:55", "Equity Participation Fund (Amendment) Ordinance, 1971", 962), ("sch1:56", "Finance (Supplementary Provisions) Ordinance, 1971", 962), ("sch1:57", "Decorations (Amendment) Ordinance, 1971", 962), ("sch1:58", "Soldiers (Litigation) (Amendment) Ordinance, 1971", 962), ("sch1:59", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:61", "State Bank of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:62", "Agricultural Development Bank (Amendment) Ordinance, 1971", 962), ("sch1:63", "Provincial Industrial Development Corporation (West Pakistan) (Amendment) Ordinance, 1971", 962), ("sch1:64", "Quaid-i-Azam's Mazar (Protection and Maintenance) Ordinance, 1971", 962), ("sch1:65", "Malaria Eradication Board (Amendment) Ordinance, 1971", 962), ("sch1:66", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1971", 962), ("sch1:67", "Defence of Pakistan Ordinance, 1971", 962), ("sch1:68", "ORD-XXXI-1971", 116), ("sch1:69", "ORD-XXXII-1971", 898), ("sch1:70", "Civil Aviation (Amendment) Ordinance, 1971", 962), ("sch1:71", "Control of Employment (Amendment) Ordinance, 1971", 962), ("sch1:72", "ORD-XXXVI-1971", 957), ("sch1:1", "Income-tax (Correction of Returns and False Declarations) Regulation, 1969", 962)]
def instr_892_externalRefs_2 : List (String × String × Nat) :=
  [("sch1:2", "Improper Acquisition of Property Regulation, 1969", 962), ("sch1:5", "Improper Acquisition of Property Regulation, 1969", 962), ("sch1:6", "Government Agricultural Land (Recovery of Illegal Possession) Regulation, 1969", 962), ("sch1:7", "Enemy Property (Payment of Money Due to Enemy) Regulation, 1970", 962), ("sch1:8", "Withdrawal of Currency Notes (High Denominations) Regulation, 1971", 962), ("sch1:9", "Peshawar District and Tribal Areas (Settlement of Disputes) Regulation, 1971", 962), ("sch1:10", "Convention Muslim League and Awami League (Scrutiny of Funds) Regulation, 1971", 962), ("sch1:1", "National Assembly (Elections) (Centrally Administered Tribal Areas) Regulation, 1970", 962), ("sch1:2", "Centrally Administered Tribal Areas Development Corporation Regulation, 1970", 962), ("sch1:3", "National Assembly (Elections) (Centrally Administered Tribal Areas) (Amendment) Regulation, 1970", 962), ("sch1:1", "West Pakistan Tribunals of Inquiry Ordinance, 1969", 962), ("sch1:2", "West Pakistan Railway Servants Benevolent Fund Ordinance, 1969", 962), ("sch1:3", "Whipping (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:4", "West Pakistan Finance Ordinance, 1969", 962), ("sch1:5", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 941), ("sch1:6", "West Pakistan Railway Servants' Welfare Fund Ordinance, 1969", 962), ("sch1:7", "West Pakistan Publication of Books (Regulation and Control) Ordinance, 1969", 962), ("sch1:8", "West Pakistan Duty on Excessive Wastage of Spirits in Distilleries (Validation) Ordinance, 1969", 962), ("sch1:9", "ORD-XX-1969", 471), ("sch1:11", "West Pakistan Board of Intermediate and Secondary Education (Quetta) Ordinance, 1969", 962), ("sch1:12", "West Pakistan Civil Services (Appellate Tribunals) Ordinance, 1969", 962), ("sch1:13", "North-West Frontier Province Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969", 962), ("sch1:14", "Punjab Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969", 962), ("sch1:15", "Criminal Law (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:16", "West Pakistan Urban Immovable Property (Validation of Valuation List and Tax) Ordinance, 1969", 962), ("sch1:17", "Colonization of Government Lands (Punjab) (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:18", "West Pakistan Privy Purses (Charged Expenditure) Ordinance, 1969", 962), ("sch1:19", "ACT-VIII-1873", 61), ("sch1:19", "(Extension to III Lora Canal of Bannu District) Ordinance, 1969", 962), ("sch1:20", "Notaries (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:21", "Land Acquisition (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:22", "Canal and Drainage (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:23", "Prevention of Corruption (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:24", "West Pakistan Anti-Corruption Establishment (Amendment) Ordinance, 1970", 962), ("sch1:25", "Canal and Drainage Act (West Pakistan Second Amendment) Ordinance, 1970", 962), ("sch1:26", "Railways (Transport of Goods) (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:27", "West Pakistan Urban Rent Restriction (Amendment) Ordinance, 1970", 962), ("sch1:28", "Pakistan Criminal Law (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:30", "West Pakistan Motor Vehicles (Amendment) Ordinance, 1970", 962), ("sch1:31", "West Pakistan Land Revenue (Amendment) Ordinance, 1970", 962), ("sch1:32", "Minimum Wages (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:33", "Agricultural Produce Markets (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:34", "West Pakistan Requisition of Stage Carriages (Temporary Powers) Ordinance, 1970", 962)]
def instr_892_externalRefs_3 : List (String × String × Nat) :=
  [("sch1:35", "West Pakistan Jamia Islamia (Bahawalpur) (Amendment) Ordinance, 1970", 962), ("sch1:36", "West Pakistan Local Councils High Schools (Taking Over) Ordinance, 1970", 962), ("sch1:37", "West Pakistan Motor Vehicles (Amendment) Amending Ordinance, 1970", 962), ("sch1:38", "West Pakistan Repealing Ordinance, 1970", 962), ("sch1:40", "ORD-XX-1970-2", 932), ("sch1:41", "West Pakistan (Punjab) Finance Ordinance, 1970", 962), ("sch1:42", "West Pakistan (Sind) Finance Ordinance, 1970", 962), ("sch1:43", "West Pakistan (North-West Frontier Province) Finance Ordinance, 1970", 962), ("sch1:44", "West Pakistan (Baluchistan) Finance Ordinance, 1970", 962), ("sch1:45", "West Pakistan Motor Vehicles (Second Amendment) Ordinance, 1970", 962), ("sch1:46", "West Pakistan Land Reforms Regulation (Amendment) Ordinance, 1970", 962), ("sch1:47", "West Pakistan Publication of Textbooks (Regulation and Control) Ordinance, 1970", 962), ("sch1:1", "Chitral and Swat (Administration) Regulation, 1969", 962), ("sch1:2", "Amb (Administration) Regulation, 1969", 962), ("sch1:3", "Co-operative Societies Act, 1925", 962), ("sch1:3", "(Application to Tribal Areas of Peshawar, Dera Ismail Khan and Malakand Divisions) Regulation, 1970", 962), ("sch1:1", "West Pakistan Urban Immovable Property Tax (Punjab Amendment) Ordinance, 1970", 962), ("sch1:2", "Punjab Social Services Board Ordinance, 1970", 962), ("sch1:3", "West Pakistan Nursing Services (Punjab Amendment) Ordinance, 1970", 962), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Punjab Amendment) Ordinance, 1970", 962), ("sch1:5", "Soil Reclamation (Punjab Amendment) Ordinance, 1970", 962), ("sch1:6", "Medical Colleges (Governing Bodies) (Punjab Repeal) Ordinance, 1970", 962), ("sch1:7", "West Pakistan Animals Slaughter Control (Punjab Amendment) Ordinance, 1970", 962), ("sch1:8", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1970", 962), ("sch1:9", "West Pakistan Private Colleges (Management and Control) (Punjab Amendment) Ordinance, 1970", 962), ("sch1:10", "West Pakistan Co-operative Board (Dissolution) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:11", "Thal (Increase in Value) (Validation of Levy of Tax) Ordinance, 1971", 962), ("sch1:12", "West Pakistan Board of Technical Education (Punjab Amendment) Ordinance, 1971", 962), ("sch1:13", "West Pakistan Consolidation of Holdings (Punjab Amendment) Ordinance, 1971", 962), ("sch1:14", "West Pakistan Text Book Board (Punjab Amendment) Ordinance, 1971", 962), ("sch1:15", "West Pakistan Publication of Textbooks (Regulation and Control) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:16", "West Pakistan Criminal Law (Amendment) Act (Transfer of Pending Cases) Ordinance, 1971", 962), ("sch1:17", "Punjab Taunsa Barrage Betterment Tax Ordinance, 1971", 962), ("sch1:18", "Code of Criminal Procedure (Punjab Amendment) Ordinance, 1971", 962), ("sch1:19", "West Pakistan Employees' Social Security (Punjab Amendment) Ordinance, 1971", 962), ("sch1:20", "Punjab Finance Ordinance, 1971", 962), ("sch1:21", "West Pakistan Entertainments Duty (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:22", "Punjab Fair Price Shops (Factories) Ordinance, 1971", 962), ("sch1:23", "Sewerage and Drainage (Amendment) Ordinance, 1971", 962), ("sch1:24", "Thal Development (Validating) Ordinance, 1971", 962), ("sch1:25", "West Pakistan Waqf Properties (Punjab Amendment) Ordinance, 1971", 962)]
def instr_892_externalRefs_4 : List (String × String × Nat) :=
  [("sch1:26", "West Pakistan Agricultural University (Punjab Amendment) Ordinance, 1971", 962), ("sch1:27", "Canal and Drainage (Punjab Amendment) Ordinance, 1971", 962), ("sch1:28", "Punjab Cotton Control (Validation of Levy of Fees) Ordinance, 1971", 962), ("sch1:29", "West Pakistan (Board of Intermediate and Secondary Education, Lahore) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:30", "West Pakistan Board of Technical Education (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:31", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1971", 962), ("sch1:32", "Child Marriage Restraint (Punjab Amendment) Ordinance, 1971", 962), ("sch1:33", "West Pakistan Family Courts (Punjab Amendment) Ordinance, 1971", 962), ("sch1:34", "Punjab Local Government Institution (Dissolution) (Extension of Limitation) Ordinance, 1971", 962), ("sch1:35", "West Pakistan Employees' Social Security (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:37", "West Pakistan Finance (Punjab Amendment) Ordinance, 1971", 962), ("sch1:1", "West Pakistan Board of Revenue (Sind Amendment) Ordinance, 1970", 962), ("sch1:2", "West Pakistan Requisitioning of Immovable Property (Temporary Powers) (Sind Amendment) Ordinance, 1970", 962), ("sch1:3", "West Pakistan Horse-race Betting Tax (Sind Amendment) Ordinance, 1970", 962), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Sind Amendment) Ordinance, 1970", 962), ("sch1:5", "Sind Abkari Act (Amendment) Ordinance, 1970", 962), ("sch1:6", "West Pakistan Tobacco Vend Act (Sind Amendment) Ordinance, 1970", 962), ("sch1:7", "Sind Private Colleges (Management and Control) Ordinance, 1970", 962), ("sch1:8", "Sind Consumption of Intoxicants Restriction Act (Amendment) Ordinance, 1970", 962), ("sch1:9", "Sind Textbook Board Ordinance, 1970", 962), ("sch1:10", "Civil Courts (Sind Amendment) Ordinance, 1970", 962), ("sch1:11", "West Pakistan Finance Act (Sind Amendment) Ordinance, 1970", 962), ("sch1:12", "Sind Board of Technical Education Ordinance, 1970", 962), ("sch1:13", "West Pakistan Criminal Law (Amendment) Act (Repeal) (Sind Amendment) Ordinance, 1971", 962), ("sch1:14", "West Pakistan Urban Immovable Property Tax Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:15", "Factories Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:16", "Land Acquisition (West Pakistan Amendment) (Repeal) Ordinance, 1971", 962), ("sch1:17", "Sind Finance Ordinance, 1971", 962), ("sch1:18", "Boilers Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:19", "West Pakistan Historical Mosques and Shrines Fund Cess (Sind Amendment) Ordinance, 1971", 962), ("sch1:20", "West Pakistan Motor Vehicles (Sind Amendment) Ordinance, 1971", 962), ("sch1:21", "Sugar Factories Control Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:22", "Sind (Town Committee, Bhirya Road) Validation of Octroi Tax Ordinance, 1971", 962), ("sch1:23", "West Pakistan Civil Courts (Sind Amendment) Ordinance, 1971", 962), ("sch1:23", "Cooperative Societies Act, 1925", 962), ("sch1:1", "West Pakistan Board of Revenue (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:2", "West Pakistan Employees' Social Security (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:3", "West Pakistan Motor Vehicles (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:4", "North-West Frontier Province Text Book Board Ordinance, 1971", 962), ("sch1:5", "North-West Frontier Province Government Educational and Training Institutions Ordinance, 1971", 962), ("sch1:6", "North-West Frontier Province Finance Ordinance, 1971", 962)]
def instr_892_externalRefs_5 : List (String × String × Nat) :=
  [("sch1:7", "North West Frontier Province Cheshma Right Bank Canal Project (Control and Prevention of Speculation in Land) Ordinance, 1971", 962), ("sch1:8", "Factories Act (North-West Frontier Province Amendment) Ordinance, 1971", 962), ("sch1:8", "REGULATION The Tribal Areas (Application of Laws) Regulation, 1970", 962), ("sch1:1", "University of Baluchistan Ordinance, 1970", 962), ("sch1:2", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1970", 962), ("sch1:3", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) Ordinance, 1970", 962), ("sch1:4", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Amendment) Ordinance, 1971", 962), ("sch1:5", "West Pakistan Publication of Books (Regulation and Control) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:6", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1971", 962), ("sch1:7", "Criminal Law (Special Provisions) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:8", "Criminal Law (Special Provisions) (Baluchistan Second Amendment) Ordinance, 1971", 962), ("sch1:9", "Civil Procedure (Special Provisions) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:10", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Second Amendment) Ordinance, 1971", 962), ("sch1:11", "Baluchistan Finance Ordinance, 1971", 962), ("sch1:12", "Baluchistan Sea Fisheries Ordinance, 1971", 962), ("sch1:13", "West Pakistan Motor Vehicles (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:14", "University of Baluchistan (Amendment) Ordinance, 1971", 962), ("sch1:15", "West Pakistan Motor Vehicles (Baluchistan Second Amendment) Ordinance, 1971", 962), ("sch1:16", "Baluchistan Ministerial (English) Service Joint Cadre (Dissolution) Ordinance, 1971", 962), ("sch1:16", "REGULATION The West Pakistan Foodstuffs (Control) Act (Application to Tribal Areas) Regulation, 1971", 962)]
def instr_892_externalRefs : List (String × String × Nat) :=
  instr_892_externalRefs_0 ++ (instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))))
def instr_892_defRefs : List (String × String × Nat) :=
  []
def instr_892 : Instr :=
  { code := "ACT-LXIII-1975",
    title := "Validation of Laws Act, 1975",
    year := 1975,
    sections := instr_892_sections,
    defs := instr_892_defs,
    internalRefs := instr_892_internalRefs,
    externalRefs := instr_892_externalRefs,
    defRefs := instr_892_defRefs }
theorem instr_892_internal : internalFaults instr_892 = [] := by decide +kernel
theorem instr_892_omitted : omittedRefFaults instr_892 = [] := by decide +kernel
def instr_892_external_expected_0 : List (String × String) :=
  [("sch1:1", "Province of West Pakistan (Dissolution) Order, 1970"), ("sch1:2", "High Courts (Establishment) Order, 1970"), ("sch1:3", "High Court Judges (Leave, Pension and Privileges) Order, 1970"), ("sch1:4", "Preparation of Electoral Rolls (Centrally Administered Tribal Areas) Order, 1970"), ("sch1:5", "High Court Judges (Leave, Pension and Privileges) (Amendment) Order, 1970"), ("sch1:6", "High Courts (Establishment) (Amendment) Order, 1970"), ("sch1:7", "High Courts (Establishment) (Second Amendment) Order, 1970"), ("sch1:8", "Judges (Compulsory Leave) Order, 1970"), ("sch1:9", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971"), ("sch1:10", "West Pakistan Statutory Corporations (Financing) Order, 1971"), ("sch1:11", "West Pakistan Water and Power Development Authority (Financing) Order, 1971"), ("sch1:12", "Pakistan Western Railway (Budgetary Arrangements and Investments) Order, 1971"), ("sch1:13", "Distribution of Revenues Order, 1971"), ("sch1:14", "Islamabad Capital Territory (Administration) Order, 1971"), ("sch1:15", "(Special Court) Order, 1971"), ("sch1:16", "West Pakistan Rangers (Reconstitution) Order, 1971"), ("sch1:17", "Sitting of the Supreme Court Order, 1971"), ("sch1:1", "Improper Acquisition of Property (Special Committees) Ordinance, 1969"), ("sch1:2", "International Monetary Fund and Bank (Amendment) Ordinance, 1969"), ("sch1:3", "State Bank of Pakistan (Amendment) Ordinance, 1969"), ("sch1:4", "Improper Acquisition of Property (Special Committees) (Amendment) Ordinance, 1969"), ("sch1:5", "British Statutes (Application to Pakistan) Repeal Ordinance, 1969"), ("sch1:6", "Income-tax (Amendment) Ordinance, 1969"), ("sch1:7", "Sales Tax (Amendment) Ordinance, 1969"), ("sch1:8", "Finance Ordinance, 1969"), ("sch1:9", "Securities and Exchange Ordinance, 1969"), ("sch1:10", "Improper Acquisition of Property (Special Committees) (Second Amendment) Ordinance, 1969"), ("sch1:12", "Code of Criminal Procedure (Amendment) Ordinance, 1969"), ("sch1:14", "Industrial Relations Ordinance, 1969"), ("sch1:15", "Equity Participation Fund Ordinance, 1970"), ("sch1:16", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1970"), ("sch1:17", "State Bank of Pakistan (Amendment) Ordinance, 1970"), ("sch1:18", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("sch1:19", "Code of Civil Procedure (Amendment) Ordinance, 1970"), ("sch1:21", "Imports and Exports (Control) (Amendment) Ordinance, 1970"), ("sch1:22", "Chartered Accountants (Amendment) Ordinance, 1970"), ("sch1:23", "Wireless Telegraphy (Amendment) Ordinance, 1970"), ("sch1:24", "Finance Ordinance, 1970"), ("sch1:25", "Companies Profits (Workers Participation) (Amendment) Ordinance, 1970"), ("sch1:26", "National and Provincial Assemblies (Elections) Ordinance, 1970"), ("sch1:27", "National Bank of Pakistan (Amendment) Ordinance, 1970")]
theorem instr_892_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_0, []⟩ = instr_892_external_expected_0 := by decide +kernel
def instr_892_external_expected_1 : List (String × String) :=
  [("sch1:28", "Sales Tax (Amendment) Ordinance, 1970"), ("sch1:29", "Census (Amendment) Ordinance, 1970"), ("sch1:30", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1970"), ("sch1:31", "National and Provincial Assemblies (Elections) (Second Amendment) Ordinance, 1970"), ("sch1:32", "Industrial Relations (Amendment) Ordinance, 1970"), ("sch1:34", "National and Provincial Assemblies (Elections) (Third Amendment) Ordinance, 1970"), ("sch1:36", "National and Provincial Assemblies (Elections) (Fourth Amendment) Ordinance, 1970"), ("sch1:37", "Cotton (Amendment) Ordinance, 1970"), ("sch1:38", "Insurance (Amendment) Ordinance, 1970"), ("sch1:39", "National and Provincial Assemblies (Elections) (Fifth Amendment) Ordinance, 1970"), ("sch1:40", "Tax Laws (Amendment) Ordinance, 1971"), ("sch1:42", "Oil and Gas Development Corporation (Amendment) Ordinance, 1971"), ("sch1:43", "Trade Marks (Amendment) Ordinance, 1971"), ("sch1:44", "Pakistan Tobacco Board (Amendment) Ordinance, 1971"), ("sch1:45", "Commander-in-Chief (Delegation of Powers) Ordinance, 1971"), ("sch1:46", "Banking Companies (Amendment) Ordinance, 1971"), ("sch1:47", "Regulation of Mines and Oil-fields and Mineral Development (Government Control) (Amendment) Ordinance, 1971"), ("sch1:49", "Price Equalization Surcharge (Validation) Ordinance, 1971"), ("sch1:51", "Investment Corporation of Pakistan (Amendment) Ordinance, 1971"), ("sch1:52", "Pakistan Army Act (Amendment) Ordinance, 1971"), ("sch1:53", "Finance Ordinance, 1971"), ("sch1:54", "Railway Surcharge (Pakistan Western Railway) Ordinance, 1971"), ("sch1:55", "Equity Participation Fund (Amendment) Ordinance, 1971"), ("sch1:56", "Finance (Supplementary Provisions) Ordinance, 1971"), ("sch1:57", "Decorations (Amendment) Ordinance, 1971"), ("sch1:58", "Soldiers (Litigation) (Amendment) Ordinance, 1971"), ("sch1:59", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1971"), ("sch1:61", "State Bank of Pakistan (Amendment) Ordinance, 1971"), ("sch1:62", "Agricultural Development Bank (Amendment) Ordinance, 1971"), ("sch1:63", "Provincial Industrial Development Corporation (West Pakistan) (Amendment) Ordinance, 1971"), ("sch1:64", "Quaid-i-Azam's Mazar (Protection and Maintenance) Ordinance, 1971"), ("sch1:65", "Malaria Eradication Board (Amendment) Ordinance, 1971"), ("sch1:66", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1971"), ("sch1:67", "Defence of Pakistan Ordinance, 1971"), ("sch1:70", "Civil Aviation (Amendment) Ordinance, 1971"), ("sch1:71", "Control of Employment (Amendment) Ordinance, 1971"), ("sch1:1", "Income-tax (Correction of Returns and False Declarations) Regulation, 1969")]
theorem instr_892_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_1, []⟩ = instr_892_external_expected_1 := by decide +kernel
def instr_892_external_expected_2 : List (String × String) :=
  [("sch1:2", "Improper Acquisition of Property Regulation, 1969"), ("sch1:5", "Improper Acquisition of Property Regulation, 1969"), ("sch1:6", "Government Agricultural Land (Recovery of Illegal Possession) Regulation, 1969"), ("sch1:7", "Enemy Property (Payment of Money Due to Enemy) Regulation, 1970"), ("sch1:8", "Withdrawal of Currency Notes (High Denominations) Regulation, 1971"), ("sch1:9", "Peshawar District and Tribal Areas (Settlement of Disputes) Regulation, 1971"), ("sch1:10", "Convention Muslim League and Awami League (Scrutiny of Funds) Regulation, 1971"), ("sch1:1", "National Assembly (Elections) (Centrally Administered Tribal Areas) Regulation, 1970"), ("sch1:2", "Centrally Administered Tribal Areas Development Corporation Regulation, 1970"), ("sch1:3", "National Assembly (Elections) (Centrally Administered Tribal Areas) (Amendment) Regulation, 1970"), ("sch1:1", "West Pakistan Tribunals of Inquiry Ordinance, 1969"), ("sch1:2", "West Pakistan Railway Servants Benevolent Fund Ordinance, 1969"), ("sch1:3", "Whipping (West Pakistan Amendment) Ordinance, 1969"), ("sch1:4", "West Pakistan Finance Ordinance, 1969"), ("sch1:6", "West Pakistan Railway Servants' Welfare Fund Ordinance, 1969"), ("sch1:7", "West Pakistan Publication of Books (Regulation and Control) Ordinance, 1969"), ("sch1:8", "West Pakistan Duty on Excessive Wastage of Spirits in Distilleries (Validation) Ordinance, 1969"), ("sch1:11", "West Pakistan Board of Intermediate and Secondary Education (Quetta) Ordinance, 1969"), ("sch1:12", "West Pakistan Civil Services (Appellate Tribunals) Ordinance, 1969"), ("sch1:13", "North-West Frontier Province Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969"), ("sch1:14", "Punjab Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969"), ("sch1:15", "Criminal Law (West Pakistan Amendment) Ordinance, 1969"), ("sch1:16", "West Pakistan Urban Immovable Property (Validation of Valuation List and Tax) Ordinance, 1969"), ("sch1:17", "Colonization of Government Lands (Punjab) (West Pakistan Amendment) Ordinance, 1969"), ("sch1:18", "West Pakistan Privy Purses (Charged Expenditure) Ordinance, 1969"), ("sch1:19", "(Extension to III Lora Canal of Bannu District) Ordinance, 1969"), ("sch1:20", "Notaries (West Pakistan Amendment) Ordinance, 1969"), ("sch1:21", "Land Acquisition (West Pakistan Amendment) Ordinance, 1969"), ("sch1:22", "Canal and Drainage (West Pakistan Amendment) Ordinance, 1970"), ("sch1:23", "Prevention of Corruption (West Pakistan Amendment) Ordinance, 1970"), ("sch1:24", "West Pakistan Anti-Corruption Establishment (Amendment) Ordinance, 1970"), ("sch1:25", "Canal and Drainage Act (West Pakistan Second Amendment) Ordinance, 1970"), ("sch1:26", "Railways (Transport of Goods) (West Pakistan Amendment) Ordinance, 1970"), ("sch1:27", "West Pakistan Urban Rent Restriction (Amendment) Ordinance, 1970"), ("sch1:28", "Pakistan Criminal Law (West Pakistan Amendment) Ordinance, 1970"), ("sch1:30", "West Pakistan Motor Vehicles (Amendment) Ordinance, 1970"), ("sch1:31", "West Pakistan Land Revenue (Amendment) Ordinance, 1970"), ("sch1:32", "Minimum Wages (West Pakistan Amendment) Ordinance, 1970"), ("sch1:33", "Agricultural Produce Markets (West Pakistan Amendment) Ordinance, 1970"), ("sch1:34", "West Pakistan Requisition of Stage Carriages (Temporary Powers) Ordinance, 1970")]
theorem instr_892_external_2 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_2, []⟩ = instr_892_external_expected_2 := by decide +kernel
def instr_892_external_expected_3 : List (String × String) :=
  [("sch1:35", "West Pakistan Jamia Islamia (Bahawalpur) (Amendment) Ordinance, 1970"), ("sch1:36", "West Pakistan Local Councils High Schools (Taking Over) Ordinance, 1970"), ("sch1:37", "West Pakistan Motor Vehicles (Amendment) Amending Ordinance, 1970"), ("sch1:38", "West Pakistan Repealing Ordinance, 1970"), ("sch1:41", "West Pakistan (Punjab) Finance Ordinance, 1970"), ("sch1:42", "West Pakistan (Sind) Finance Ordinance, 1970"), ("sch1:43", "West Pakistan (North-West Frontier Province) Finance Ordinance, 1970"), ("sch1:44", "West Pakistan (Baluchistan) Finance Ordinance, 1970"), ("sch1:45", "West Pakistan Motor Vehicles (Second Amendment) Ordinance, 1970"), ("sch1:46", "West Pakistan Land Reforms Regulation (Amendment) Ordinance, 1970"), ("sch1:47", "West Pakistan Publication of Textbooks (Regulation and Control) Ordinance, 1970"), ("sch1:1", "Chitral and Swat (Administration) Regulation, 1969"), ("sch1:2", "Amb (Administration) Regulation, 1969"), ("sch1:3", "Co-operative Societies Act, 1925"), ("sch1:3", "(Application to Tribal Areas of Peshawar, Dera Ismail Khan and Malakand Divisions) Regulation, 1970"), ("sch1:1", "West Pakistan Urban Immovable Property Tax (Punjab Amendment) Ordinance, 1970"), ("sch1:2", "Punjab Social Services Board Ordinance, 1970"), ("sch1:3", "West Pakistan Nursing Services (Punjab Amendment) Ordinance, 1970"), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Punjab Amendment) Ordinance, 1970"), ("sch1:5", "Soil Reclamation (Punjab Amendment) Ordinance, 1970"), ("sch1:6", "Medical Colleges (Governing Bodies) (Punjab Repeal) Ordinance, 1970"), ("sch1:7", "West Pakistan Animals Slaughter Control (Punjab Amendment) Ordinance, 1970"), ("sch1:8", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1970"), ("sch1:9", "West Pakistan Private Colleges (Management and Control) (Punjab Amendment) Ordinance, 1970"), ("sch1:10", "West Pakistan Co-operative Board (Dissolution) (Punjab Amendment) Ordinance, 1971"), ("sch1:11", "Thal (Increase in Value) (Validation of Levy of Tax) Ordinance, 1971"), ("sch1:12", "West Pakistan Board of Technical Education (Punjab Amendment) Ordinance, 1971"), ("sch1:13", "West Pakistan Consolidation of Holdings (Punjab Amendment) Ordinance, 1971"), ("sch1:14", "West Pakistan Text Book Board (Punjab Amendment) Ordinance, 1971"), ("sch1:15", "West Pakistan Publication of Textbooks (Regulation and Control) (Punjab Amendment) Ordinance, 1971"), ("sch1:16", "West Pakistan Criminal Law (Amendment) Act (Transfer of Pending Cases) Ordinance, 1971"), ("sch1:17", "Punjab Taunsa Barrage Betterment Tax Ordinance, 1971"), ("sch1:18", "Code of Criminal Procedure (Punjab Amendment) Ordinance, 1971"), ("sch1:19", "West Pakistan Employees' Social Security (Punjab Amendment) Ordinance, 1971"), ("sch1:20", "Punjab Finance Ordinance, 1971"), ("sch1:21", "West Pakistan Entertainments Duty (Punjab Second Amendment) Ordinance, 1971"), ("sch1:22", "Punjab Fair Price Shops (Factories) Ordinance, 1971"), ("sch1:23", "Sewerage and Drainage (Amendment) Ordinance, 1971"), ("sch1:24", "Thal Development (Validating) Ordinance, 1971"), ("sch1:25", "West Pakistan Waqf Properties (Punjab Amendment) Ordinance, 1971")]
theorem instr_892_external_3 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_3, []⟩ = instr_892_external_expected_3 := by decide +kernel
def instr_892_external_expected_4 : List (String × String) :=
  [("sch1:26", "West Pakistan Agricultural University (Punjab Amendment) Ordinance, 1971"), ("sch1:27", "Canal and Drainage (Punjab Amendment) Ordinance, 1971"), ("sch1:28", "Punjab Cotton Control (Validation of Levy of Fees) Ordinance, 1971"), ("sch1:29", "West Pakistan (Board of Intermediate and Secondary Education, Lahore) (Punjab Amendment) Ordinance, 1971"), ("sch1:30", "West Pakistan Board of Technical Education (Punjab Second Amendment) Ordinance, 1971"), ("sch1:31", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1971"), ("sch1:32", "Child Marriage Restraint (Punjab Amendment) Ordinance, 1971"), ("sch1:33", "West Pakistan Family Courts (Punjab Amendment) Ordinance, 1971"), ("sch1:34", "Punjab Local Government Institution (Dissolution) (Extension of Limitation) Ordinance, 1971"), ("sch1:35", "West Pakistan Employees' Social Security (Punjab Second Amendment) Ordinance, 1971"), ("sch1:37", "West Pakistan Finance (Punjab Amendment) Ordinance, 1971"), ("sch1:1", "West Pakistan Board of Revenue (Sind Amendment) Ordinance, 1970"), ("sch1:2", "West Pakistan Requisitioning of Immovable Property (Temporary Powers) (Sind Amendment) Ordinance, 1970"), ("sch1:3", "West Pakistan Horse-race Betting Tax (Sind Amendment) Ordinance, 1970"), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Sind Amendment) Ordinance, 1970"), ("sch1:5", "Sind Abkari Act (Amendment) Ordinance, 1970"), ("sch1:6", "West Pakistan Tobacco Vend Act (Sind Amendment) Ordinance, 1970"), ("sch1:7", "Sind Private Colleges (Management and Control) Ordinance, 1970"), ("sch1:8", "Sind Consumption of Intoxicants Restriction Act (Amendment) Ordinance, 1970"), ("sch1:9", "Sind Textbook Board Ordinance, 1970"), ("sch1:10", "Civil Courts (Sind Amendment) Ordinance, 1970"), ("sch1:11", "West Pakistan Finance Act (Sind Amendment) Ordinance, 1970"), ("sch1:12", "Sind Board of Technical Education Ordinance, 1970"), ("sch1:13", "West Pakistan Criminal Law (Amendment) Act (Repeal) (Sind Amendment) Ordinance, 1971"), ("sch1:14", "West Pakistan Urban Immovable Property Tax Act (Sind Amendment) Ordinance, 1971"), ("sch1:15", "Factories Act (Sind Amendment) Ordinance, 1971"), ("sch1:16", "Land Acquisition (West Pakistan Amendment) (Repeal) Ordinance, 1971"), ("sch1:17", "Sind Finance Ordinance, 1971"), ("sch1:18", "Boilers Act (Sind Amendment) Ordinance, 1971"), ("sch1:19", "West Pakistan Historical Mosques and Shrines Fund Cess (Sind Amendment) Ordinance, 1971"), ("sch1:20", "West Pakistan Motor Vehicles (Sind Amendment) Ordinance, 1971"), ("sch1:21", "Sugar Factories Control Act (Sind Amendment) Ordinance, 1971"), ("sch1:22", "Sind (Town Committee, Bhirya Road) Validation of Octroi Tax Ordinance, 1971"), ("sch1:23", "West Pakistan Civil Courts (Sind Amendment) Ordinance, 1971"), ("sch1:23", "Cooperative Societies Act, 1925"), ("sch1:1", "West Pakistan Board of Revenue (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:2", "West Pakistan Employees' Social Security (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:3", "West Pakistan Motor Vehicles (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:4", "North-West Frontier Province Text Book Board Ordinance, 1971"), ("sch1:5", "North-West Frontier Province Government Educational and Training Institutions Ordinance, 1971"), ("sch1:6", "North-West Frontier Province Finance Ordinance, 1971")]
theorem instr_892_external_4 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_4, []⟩ = instr_892_external_expected_4 := by decide +kernel
def instr_892_external_expected_5 : List (String × String) :=
  [("sch1:7", "North West Frontier Province Cheshma Right Bank Canal Project (Control and Prevention of Speculation in Land) Ordinance, 1971"), ("sch1:8", "Factories Act (North-West Frontier Province Amendment) Ordinance, 1971"), ("sch1:8", "REGULATION The Tribal Areas (Application of Laws) Regulation, 1970"), ("sch1:1", "University of Baluchistan Ordinance, 1970"), ("sch1:2", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1970"), ("sch1:3", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) Ordinance, 1970"), ("sch1:4", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Amendment) Ordinance, 1971"), ("sch1:5", "West Pakistan Publication of Books (Regulation and Control) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:6", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1971"), ("sch1:7", "Criminal Law (Special Provisions) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:8", "Criminal Law (Special Provisions) (Baluchistan Second Amendment) Ordinance, 1971"), ("sch1:9", "Civil Procedure (Special Provisions) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:10", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Second Amendment) Ordinance, 1971"), ("sch1:11", "Baluchistan Finance Ordinance, 1971"), ("sch1:12", "Baluchistan Sea Fisheries Ordinance, 1971"), ("sch1:13", "West Pakistan Motor Vehicles (Baluchistan Amendment) Ordinance, 1971"), ("sch1:14", "University of Baluchistan (Amendment) Ordinance, 1971"), ("sch1:15", "West Pakistan Motor Vehicles (Baluchistan Second Amendment) Ordinance, 1971"), ("sch1:16", "Baluchistan Ministerial (English) Service Joint Cadre (Dissolution) Ordinance, 1971"), ("sch1:16", "REGULATION The West Pakistan Foodstuffs (Control) Act (Application to Tribal Areas) Regulation, 1971")]
theorem instr_892_external_5 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_892_externalRefs_5, []⟩ = instr_892_external_expected_5 := by decide +kernel
theorem instr_892_external : externalFaults statuteIndex instr_892 = instr_892_external_expected_0 ++ (instr_892_external_expected_1 ++ (instr_892_external_expected_2 ++ (instr_892_external_expected_3 ++ (instr_892_external_expected_4 ++ (instr_892_external_expected_5))))) :=
  ((splitExternal statuteIndex instr_892 instr_892_externalRefs_0 (instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))))) rfl).trans
    (appEq instr_892_external_0 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))), []⟩) instr_892_externalRefs_1 (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))) rfl).trans
    (appEq instr_892_external_1 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))), []⟩) instr_892_externalRefs_2 (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))) rfl).trans
    (appEq instr_892_external_2 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)), []⟩) instr_892_externalRefs_3 (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)) rfl).trans
    (appEq instr_892_external_3 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_892_externalRefs_4 ++ (instr_892_externalRefs_5), []⟩) instr_892_externalRefs_4 (instr_892_externalRefs_5) rfl).trans
    (appEq instr_892_external_4 instr_892_external_5))))))))))
theorem instr_892_defrefs : defRefFaults instr_892 = [] := by decide +kernel

-- ACT-XIII-2026: Virtual Assets Act, 2026
def instr_893_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "expl", "cl:(xiv)", "cl:(xv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "ss:(2)", "def:Asset-Referenced Token", "def:PVARA", "def:DLT", "def:Chairperson", "def:Controller", "def:Customer", "def:Customer Assets", "def:Division concerned", "def:Fiat-Referenced Token", "def:HQLA", "def:Inside information", "def:Insiders", "def:Issuer", "def:Initial Virtual Asset Offering", "def:Key Individual", "def:Licensee", "def:Managing Director", "def:Virtual Asset Mining", "def:NFT", "def:Official or Fiat Currency", "def:Person", "def:Prescribed", "def:Regulations", "def:Rules", "def:Segregated Reserve", "def:Shariah Advisory Committee", "def:Special Court", "def:Sponsor", "def:Tribunal", "def:Virtual Asset", "def:Virtual Asset services", "def:Virtual Asset Service Provider"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] }]
def instr_893_defs : List String :=
  ["Asset-Referenced Token", "PVARA", "DLT", "Chairperson", "Controller", "Customer", "Customer Assets", "Division concerned", "Fiat-Referenced Token", "HQLA", "Inside information", "Insiders", "Issuer", "Initial Virtual Asset Offering", "Key Individual", "Licensee", "Managing Director", "Virtual Asset Mining", "NFT", "Official or Fiat Currency", "Person", "Prescribed", "Regulations", "Rules", "Segregated Reserve", "Shariah Advisory Committee", "Special Court", "Sponsor", "Tribunal", "Virtual Asset", "Virtual Asset services", "Virtual Asset Service Provider"]
def instr_893_internalRefs : List (String × String × Nat) :=
  [("body:3", "18", 17), ("body:8", "7", 6), ("body:27", "24", 23), ("body:37", "18", 17), ("body:54", "52", 51)]
def instr_893_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XIX-2017", 113), ("body:3", "ACT-VII-2010", 27), ("body:3", "ACT-XXXIII-1956", 833), ("body:3", "ACT-III-2015", 800), ("body:3", "ACT-VII-2010", 27), ("body:3", "ACT-XIX-2017", 113), ("body:5", "ACT-VII-1947", 276), ("body:9", "ACT-VII-2010", 27), ("body:14", "ACT-V-2019-2", 743), ("body:19", "ACT-XIX-2017", 113), ("body:23", "ACT-XIX-2017", 113), ("body:38", "ACT-XIX-2017", 113), ("body:46", "ACT-VII-2010", 27), ("body:46", "ACT-VII-2010", 27), ("body:46", "ACT-VII-2010", 27), ("body:46", "ACT-VII-2010", 27), ("body:47", "ACT-VII-2010", 27), ("body:50", "ACT-XIX-2017", 113), ("body:54", "ACT-V-1898", 109), ("body:54", "PO-X-1984", 755), ("body:57", "ACT-V-1898", 109), ("body:58", "ACT-V-1898", 109), ("body:64", "ACT-V-1908", 108), ("body:64", "ACT-V-1908", 108), ("body:66", "Income Tax Act, 2001", 962), ("body:69", "ACT-XLV-1860", 652), ("body:74", "Virtual Assets Ordinance, 2025", 962)]
def instr_893_defRefs : List (String × String × Nat) :=
  []
def instr_893 : Instr :=
  { code := "ACT-XIII-2026",
    title := "Virtual Assets Act, 2026",
    year := 2026,
    sections := instr_893_sections,
    defs := instr_893_defs,
    internalRefs := instr_893_internalRefs,
    externalRefs := instr_893_externalRefs,
    defRefs := instr_893_defRefs }
theorem instr_893_internal : internalFaults instr_893 = [] := by decide +kernel
theorem instr_893_omitted : omittedRefFaults instr_893 = [] := by decide +kernel
theorem instr_893_external : externalFaults statuteIndex instr_893 = [("body:66", "Income Tax Act, 2001"), ("body:74", "Virtual Assets Ordinance, 2025")] := by decide +kernel
theorem instr_893_defrefs : defRefFaults instr_893 = [] := by decide +kernel

-- ORD-LII-2002: Virtual University Ordinance, 2002
def instr_894_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "def:Academic Council", "def:affiliated colleges and institutes", "def:Authority", "def:Board", "def:Chairman", "def:Chancellor", "def:Commission", "def:Controller Examination", "def:Dean", "def:Director", "def:Educational Institution", "def:Executive Council", "def:Faculty", "def:Government", "def:Head", "def:prescribed", "def:Principal", "def:Rector", "def:Registered graduate", "def:Registrar", "def:teaching departments", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_894_defs : List String :=
  ["Academic Council", "affiliated colleges and institutes", "Authority", "Board", "Chairman", "Chancellor", "Commission", "Controller Examination", "Dean", "Director", "Educational Institution", "Executive Council", "Faculty", "Government", "Head", "prescribed", "Principal", "Rector", "Registered graduate", "Registrar", "teaching departments", "University", "University Teacher"]
def instr_894_internalRefs : List (String × String × Nat) :=
  [("body:31", "27", 25)]
def instr_894_externalRefs : List (String × String × Nat) :=
  [("body:15", "Chartered Accountants Act, 1961", 962)]
def instr_894_defRefs : List (String × String × Nat) :=
  []
def instr_894 : Instr :=
  { code := "ORD-LII-2002",
    title := "Virtual University Ordinance, 2002",
    year := 2002,
    sections := instr_894_sections,
    defs := instr_894_defs,
    internalRefs := instr_894_internalRefs,
    externalRefs := instr_894_externalRefs,
    defRefs := instr_894_defRefs }
theorem instr_894_internal : internalFaults instr_894 = [] := by decide +kernel
theorem instr_894_omitted : omittedRefFaults instr_894 = [] := by decide +kernel
theorem instr_894_external : externalFaults statuteIndex instr_894 = [("body:15", "Chartered Accountants Act, 1961")] := by decide +kernel
theorem instr_894_defrefs : defRefFaults instr_894 = [] := by decide +kernel

-- ACT-XXX-2018-2: Voluntary Declaration of Domestic Assets Act, 2018
def instr_895_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "scl:(vi)", "expl", "scl:(vii)", "cl:(e)", "ss:(2)", "def:declarant", "def:court of law", "def:domestic assets", "def:holder of public office", "def:Vice Chairman"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_895_defs : List String :=
  ["declarant", "court of law", "domestic assets", "holder of public office", "Vice Chairman"]
def instr_895_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:5", "6", 5), ("body:5", "10", 9), ("body:6", "5", 4), ("body:7", "10", 9), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "5", 4), ("body:9", "8", 7), ("body:9", "5", 4), ("body:10", "5", 4), ("body:17", "5", 4), ("body:17", "5", 4), ("body:17", "10", 9), ("body:18", "7", 6), ("body:19", "7", 6)]
def instr_895_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-2018", 271), ("body:2", "ORD-VII-1970", 80), ("body:2", "ORD-XLIX-2001", 333), ("body:8", "ORD-XLIX-2001", 333), ("body:9", "ORD-XLIX-2001", 333), ("body:17", "ORD-XLIX-2001", 333), ("body:17", "ACT-XXXIV-2017", 784), ("body:17", "ORD-XLIX-2001", 333)]
def instr_895_defRefs : List (String × String × Nat) :=
  []
def instr_895 : Instr :=
  { code := "ACT-XXX-2018-2",
    title := "Voluntary Declaration of Domestic Assets Act, 2018",
    year := 2018,
    sections := instr_895_sections,
    defs := instr_895_defs,
    internalRefs := instr_895_internalRefs,
    externalRefs := instr_895_externalRefs,
    defRefs := instr_895_defRefs }
theorem instr_895_internal : internalFaults instr_895 = [] := by decide +kernel
theorem instr_895_omitted : omittedRefFaults instr_895 = [] := by decide +kernel
theorem instr_895_external : externalFaults statuteIndex instr_895 = [] := by decide +kernel
theorem instr_895_defrefs : defRefFaults instr_895 = [] := by decide +kernel

-- ORD-XLVI-1961: Voluntary Social Welfare Agencies (Registration and Control) Ordinance, 1961
def instr_896_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:agency", "def:governing body", "def:prescribed", "def:register", "def:registered", "def:Registration Authority", "def:voluntary social welfare agency"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_896_defs : List String :=
  ["agency", "governing body", "prescribed", "register", "registered", "Registration Authority", "voluntary social welfare agency"]
def instr_896_internalRefs : List (String × String × Nat) :=
  [("body:2", "19", 18), ("body:2", "4", 3), ("body:5", "4", 3)]
def instr_896_externalRefs : List (String × String × Nat) :=
  []
def instr_896_defRefs : List (String × String × Nat) :=
  []
def instr_896 : Instr :=
  { code := "ORD-XLVI-1961",
    title := "Voluntary Social Welfare Agencies (Registration and Control) Ordinance, 1961",
    year := 1961,
    sections := instr_896_sections,
    defs := instr_896_defs,
    internalRefs := instr_896_internalRefs,
    externalRefs := instr_896_externalRefs,
    defRefs := instr_896_defRefs }
theorem instr_896_internal : internalFaults instr_896 = [] := by decide +kernel
theorem instr_896_omitted : omittedRefFaults instr_896 = [] := by decide +kernel
theorem instr_896_external : externalFaults statuteIndex instr_896 = [] := by decide +kernel
theorem instr_896_defrefs : defRefFaults instr_896 = [] := by decide +kernel

-- ACT-XXIII-1943: War Injuries (Compensation Insurance) Act, 1943
def instr_897_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "def:employer", "def:the Fund", "def:partial disablement", "def:prescribe", "def:termination of hostilities", "def:total disablement", "def:Scheme", "def:wages", "def:workman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "scl:(iii)", "cl:(d)", "ss:(2)", "ss:(1)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "cl:(g)"] }]
def instr_897_defs : List String :=
  ["employer", "the Fund", "partial disablement", "prescribe", "termination of hostilities", "total disablement", "Scheme", "wages", "workman"]
def instr_897_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "20", 19), ("body:2", "7", 6), ("body:2", "6", 5), ("body:3", "9", 8), ("body:3", "12", 11), ("body:7", "11", 10), ("body:11", "17", 16), ("body:12", "8", 7), ("body:14", "9", 8), ("body:15", "9", 8), ("body:17", "9", 8), ("body:18", "8", 7), ("body:20", "7", 6), ("body:20", "7", 6), ("body:20", "7", 6), ("body:20", "11", 10), ("body:20", "14", 13)]
def instr_897_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VIII-1923", 958), ("body:2", "ORD-VII-1941", 897), ("body:2", "ORD-VII-1941", 897), ("body:2", "ACT-VIII-1923", 958), ("body:2", "ACT-VIII-1923", 958), ("body:3", "ORD-VII-1941", 897), ("body:4", "ORD-VII-1941", 897), ("body:5", "ACT-VIII-1923", 958), ("body:5", "ACT-VIII-1923", 958), ("body:5", "ORD-VII-1941", 897), ("body:5", "ORD-VII-1941", 897), ("body:5", "ACT-VIII-1923", 958), ("body:5", "ORD-VII-1941", 897), ("body:5", "ACT-VIII-1923", 958), ("body:6", "ACT-LIII-1952", 608), ("body:6", "ACT-XXV-1934", 240), ("body:6", "ACT-IV-1923", 469), ("body:7", "ORD-VII-1941", 897), ("body:7", "ORD-VII-1941", 897), ("body:11", "ACT-V-1898", 109), ("body:20", "Omitted by the War Injuries (Compensation Insurance) (Amdt.) Ordinance, 1965", 962)]
def instr_897_defRefs : List (String × String × Nat) :=
  []
def instr_897 : Instr :=
  { code := "ACT-XXIII-1943",
    title := "War Injuries (Compensation Insurance) Act, 1943",
    year := 1943,
    sections := instr_897_sections,
    defs := instr_897_defs,
    internalRefs := instr_897_internalRefs,
    externalRefs := instr_897_externalRefs,
    defRefs := instr_897_defRefs }
theorem instr_897_internal : internalFaults instr_897 = [] := by decide +kernel
theorem instr_897_omitted : omittedRefFaults instr_897 = [] := by decide +kernel
theorem instr_897_external : externalFaults statuteIndex instr_897 = [("body:20", "Omitted by the War Injuries (Compensation Insurance) (Amdt.) Ordinance, 1965")] := by decide +kernel
theorem instr_897_defrefs : defRefFaults instr_897 = [] := by decide +kernel

-- ORD-VII-1941: War Injuries Ordinance, 1941
def instr_898_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "ss:(7)", "prov", "def:civil defence organization", "def:continuance of hostilities", "def:gainfully occupied person", "def:scheme", "def:war injury"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_898_defs : List String :=
  ["civil defence organization", "continuance of hostilities", "gainfully occupied person", "scheme", "war injury"]
def instr_898_internalRefs : List (String × String × Nat) :=
  [("body:5A", "3", 2)]
def instr_898_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VIII-1923", 958)]
def instr_898_defRefs : List (String × String × Nat) :=
  []
def instr_898 : Instr :=
  { code := "ORD-VII-1941",
    title := "War Injuries Ordinance, 1941",
    year := 1941,
    sections := instr_898_sections,
    defs := instr_898_defs,
    internalRefs := instr_898_internalRefs,
    externalRefs := instr_898_externalRefs,
    defRefs := instr_898_defRefs }
theorem instr_898_internal : internalFaults instr_898 = [] := by decide +kernel
theorem instr_898_omitted : omittedRefFaults instr_898 = [] := by decide +kernel
theorem instr_898_external : externalFaults statuteIndex instr_898 = [] := by decide +kernel
theorem instr_898_defrefs : defRefFaults instr_898 = [] := by decide +kernel

-- ORD-XXXII-1971: War Risks Insurance Ordinance, 1971
def instr_899_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "scl:(iv)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(p)", "scl:(v)", "scl:(vi)", "scl:(vii)", "def:building", "def:company", "def:factory", "def:factory buildings", "def:Fund", "def:goods", "def:goods in transit", "def:goods vehicle", "def:prescribed", "def:Scheme", "def:war risks"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "16A", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_899_defs : List String :=
  ["building", "company", "factory", "factory buildings", "Fund", "goods", "goods in transit", "goods vehicle", "prescribed", "Scheme", "war risks"]
def instr_899_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "15", 14), ("body:2", "4", 3), ("body:8", "2", 1), ("body:12", "9", 8), ("body:12", "10", 9), ("body:12", "9", 8), ("body:12", "10", 9), ("body:13", "8", 7), ("body:13", "9", 8), ("body:13", "10", 9), ("body:13", "8", 7), ("body:13", "9", 8), ("body:13", "10", 9), ("body:13", "8", 7), ("body:13", "9", 8), ("body:13", "10", 9), ("body:15", "17", 17), ("body:20", "13", 12)]
def instr_899_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-IV-1923", 469), ("body:11", "War Risks Insurance (Amendment) Act, 1972", 962), ("body:16", "ACT-IV-1923", 469), ("body:16", "ACT-IV-1923", 469)]
def instr_899_defRefs : List (String × String × Nat) :=
  []
def instr_899 : Instr :=
  { code := "ORD-XXXII-1971",
    title := "War Risks Insurance Ordinance, 1971",
    year := 1971,
    sections := instr_899_sections,
    defs := instr_899_defs,
    internalRefs := instr_899_internalRefs,
    externalRefs := instr_899_externalRefs,
    defRefs := instr_899_defRefs }
theorem instr_899_internal : internalFaults instr_899 = [] := by decide +kernel
theorem instr_899_omitted : omittedRefFaults instr_899 = [] := by decide +kernel
theorem instr_899_external : externalFaults statuteIndex instr_899 = [("body:2", "Companies Act, 1913"), ("body:11", "War Risks Insurance (Amendment) Act, 1972")] := by decide +kernel
theorem instr_899_defrefs : defRefFaults instr_899 = [] := by decide +kernel

-- ACT-XXIII-1863: Waste Lands (Claims) Act, 1863
def instr_900_sections : List Section :=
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
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] }]
def instr_900_defs : List String :=
  []
def instr_900_internalRefs : List (String × String × Nat) :=
  [("body:4", "6", 5), ("body:10", "5", 4), ("body:10", "5", 4), ("body:10", "6", 5), ("body:10", "6", 5), ("body:18", "1", 0), ("body:22", "19", 18), ("body:23A", "6", 5), ("body:23A", "10", 9), ("body:23A", "22", 21), ("body:23A", "23", 22)]
def instr_900_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1908", 108)]
def instr_900_defRefs : List (String × String × Nat) :=
  []
def instr_900 : Instr :=
  { code := "ACT-XXIII-1863",
    title := "Waste Lands (Claims) Act, 1863",
    year := 1863,
    sections := instr_900_sections,
    defs := instr_900_defs,
    internalRefs := instr_900_internalRefs,
    externalRefs := instr_900_externalRefs,
    defRefs := instr_900_defRefs }
theorem instr_900_internal : internalFaults instr_900 = [] := by decide +kernel
theorem instr_900_omitted : omittedRefFaults instr_900 = [] := by decide +kernel
theorem instr_900_external : externalFaults statuteIndex instr_900 = [] := by decide +kernel
theorem instr_900_defrefs : defRefFaults instr_900 = [] := by decide +kernel

-- ACT-V-1967: Weights and Measures (International System) Act, 1967
def instr_901_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(13a)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(25A)", "ss:(26)", "def:ampere", "def:Assistant Controller", "def:candela", "def:commercial weight or measure", "def:Controller", "def:Deputy Controller", "def:First General Conference of Weights and Measures", "def:Inspector", "def:International Bureau of Weights and Measures", "def:kilogram", "def:measuring instrument", "def:metre", "def:mole", "def:normal atmospheric pressure", "def:prescribed", "def:reference standards", "def:rules", "def:second", "def:secondary standard", "def:stamping", "def:standard instrument", "def:standard measure", "def:standard weight", "def:weighing instrument", "def:working instrument", "def:working standard"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := true, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := true, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := true, subs := [] },
   { ctx := "body", label := "27", omitted := true, subs := [] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := true, subs := [] },
   { ctx := "body", label := "30", omitted := true, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "35", omitted := true, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := true, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(t)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "partI", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/6", omitted := false, subs := [] }]
def instr_901_defs : List String :=
  ["ampere", "Assistant Controller", "candela", "commercial weight or measure", "Controller", "Deputy Controller", "First General Conference of Weights and Measures", "Inspector", "International Bureau of Weights and Measures", "kilogram", "measuring instrument", "metre", "mole", "normal atmospheric pressure", "prescribed", "reference standards", "rules", "second", "secondary standard", "stamping", "standard instrument", "standard measure", "standard weight", "weighing instrument", "working instrument", "working standard"]
def instr_901_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 14), ("body:2", "14", 14), ("body:2", "14", 14), ("body:2", "14", 14), ("body:2", "10", 9), ("body:2", "11", 10), ("body:2", "13", 12), ("body:2", "8", 7), ("body:2", "8", 7), ("body:2", "13A", 13), ("body:2", "12", 11), ("body:8", "5", 4), ("body:8", "7", 6), ("body:8", "5", 4), ("body:10", "8", 7), ("body:34", "11", 10), ("body:34", "12", 11)]
def instr_901_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-IX-1939", 831), ("body:14", "ACT-XLV-1860", 652), ("sch2:partI/1", "ACT-II-1889", 452), ("sch2:partI/2", "ACT-IX-1939", 831), ("sch2:partII/1", "Weights and Measures of Capacity Act, 1871", 962), ("sch2:partII/2", "Sind Weights and Measures Act, 1932", 962), ("sch2:partII/3", "Bombay Weights and Measures Act, 1932", 962), ("sch2:partII/4", "Punjab Weights and Measures Act, 1941", 962), ("sch2:partII/5", "Bahawalpur State Weights and Measures Act, 1946", 962), ("sch2:partII/6", "NorthWest Frontier Weights and Measures Act, 1947", 962)]
def instr_901_defRefs : List (String × String × Nat) :=
  []
def instr_901 : Instr :=
  { code := "ACT-V-1967",
    title := "Weights and Measures (International System) Act, 1967",
    year := 1967,
    sections := instr_901_sections,
    defs := instr_901_defs,
    internalRefs := instr_901_internalRefs,
    externalRefs := instr_901_externalRefs,
    defRefs := instr_901_defRefs }
theorem instr_901_internal : internalFaults instr_901 = [] := by decide +kernel
theorem instr_901_omitted : omittedRefFaults instr_901 = [] := by decide +kernel
theorem instr_901_external : externalFaults statuteIndex instr_901 = [("sch2:partII/1", "Weights and Measures of Capacity Act, 1871"), ("sch2:partII/2", "Sind Weights and Measures Act, 1932"), ("sch2:partII/3", "Bombay Weights and Measures Act, 1932"), ("sch2:partII/4", "Punjab Weights and Measures Act, 1941"), ("sch2:partII/5", "Bahawalpur State Weights and Measures Act, 1946"), ("sch2:partII/6", "NorthWest Frontier Weights and Measures Act, 1947")] := by decide +kernel
theorem instr_901_defrefs : defRefFaults instr_901 = [] := by decide +kernel

-- ORD-VII-1959: West Pakistan Agricultural Bank (Recovery of Dues) Ordinance, 1959
def instr_902_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_902_defs : List String :=
  []
def instr_902_internalRefs : List (String × String × Nat) :=
  []
def instr_902_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Bank Act, 1957", 962)]
def instr_902_defRefs : List (String × String × Nat) :=
  []
def instr_902 : Instr :=
  { code := "ORD-VII-1959",
    title := "West Pakistan Agricultural Bank (Recovery of Dues) Ordinance, 1959",
    year := 1959,
    sections := instr_902_sections,
    defs := instr_902_defs,
    internalRefs := instr_902_internalRefs,
    externalRefs := instr_902_externalRefs,
    defRefs := instr_902_defRefs }
theorem instr_902_internal : internalFaults instr_902 = [] := by decide +kernel
theorem instr_902_omitted : omittedRefFaults instr_902 = [] := by decide +kernel
theorem instr_902_external : externalFaults statuteIndex instr_902 = [("body:2", "Agricultural Bank Act, 1957")] := by decide +kernel
theorem instr_902_defrefs : defRefFaults instr_902 = [] := by decide +kernel

-- ACT-XVIII-1958: West Pakistan Agricultural Development Finance Corporation (Recovery of Arrears) Act, 1958
def instr_903_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_903_defs : List String :=
  []
def instr_903_internalRefs : List (String × String × Nat) :=
  []
def instr_903_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Development Finance Corporation Act, 1952", 962)]
def instr_903_defRefs : List (String × String × Nat) :=
  []
def instr_903 : Instr :=
  { code := "ACT-XVIII-1958",
    title := "West Pakistan Agricultural Development Finance Corporation (Recovery of Arrears) Act, 1958",
    year := 1958,
    sections := instr_903_sections,
    defs := instr_903_defs,
    internalRefs := instr_903_internalRefs,
    externalRefs := instr_903_externalRefs,
    defRefs := instr_903_defRefs }
theorem instr_903_internal : internalFaults instr_903 = [] := by decide +kernel
theorem instr_903_omitted : omittedRefFaults instr_903 = [] := by decide +kernel
theorem instr_903_external : externalFaults statuteIndex instr_903 = [("body:2", "Agricultural Development Finance Corporation Act, 1952")] := by decide +kernel
theorem instr_903_defrefs : defRefFaults instr_903 = [] := by decide +kernel

-- ORD-XXVIII-1959: West Pakistan Agricultural Pests Ordinance, 1959
def instr_904_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:affected area", "def:agricultural pest", "def:crops", "def:Government", "def:infested crop", "def:Inspector", "def:occupier", "def:preventive measures", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_904_defs : List String :=
  ["affected area", "agricultural pest", "crops", "Government", "infested crop", "Inspector", "occupier", "preventive measures", "prescribed"]
def instr_904_internalRefs : List (String × String × Nat) :=
  [("body:8", "7", 6), ("body:10", "3", 2), ("body:10", "4", 3), ("body:10", "3", 2), ("body:10", "4", 3), ("body:15", "6", 5)]
def instr_904_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XLV-1860", 652), ("body:16", "North-West Frontier Province Sugarcane (Protection against Pyrilla Pest) Act, 1950", 962), ("body:16", "Sind Boll Worm Act, 1947", 962), ("body:16", "North-West Frontier Province Fruit-Fly (Preventive Measures) Act, 1950", 962)]
def instr_904_defRefs : List (String × String × Nat) :=
  []
def instr_904 : Instr :=
  { code := "ORD-XXVIII-1959",
    title := "West Pakistan Agricultural Pests Ordinance, 1959",
    year := 1959,
    sections := instr_904_sections,
    defs := instr_904_defs,
    internalRefs := instr_904_internalRefs,
    externalRefs := instr_904_externalRefs,
    defRefs := instr_904_defRefs }
theorem instr_904_internal : internalFaults instr_904 = [] := by decide +kernel
theorem instr_904_omitted : omittedRefFaults instr_904 = [] := by decide +kernel
theorem instr_904_external : externalFaults statuteIndex instr_904 = [("body:16", "North-West Frontier Province Sugarcane (Protection against Pyrilla Pest) Act, 1950"), ("body:16", "Sind Boll Worm Act, 1947"), ("body:16", "North-West Frontier Province Fruit-Fly (Preventive Measures) Act, 1950")] := by decide +kernel
theorem instr_904_defrefs : defRefFaults instr_904 = [] := by decide +kernel

-- ACT-XVII-1958: West Pakistan Agriculturists� Loans Act, 1958
def instr_905_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] }]
def instr_905_defs : List String :=
  []
def instr_905_internalRefs : List (String × String × Nat) :=
  []
def instr_905_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XII-1884", 13), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1951", 962), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1955", 962), ("body:5", "Agriculturists' Loans (Sind Amendment) Act, 1941", 962), ("body:5", "Khairpur State Agriculturists' Loans Act, 1952", 962), ("body:5", "West Pakistan Agriculturists' Loans Ordinance, 1958", 962)]
def instr_905_defRefs : List (String × String × Nat) :=
  []
def instr_905 : Instr :=
  { code := "ACT-XVII-1958",
    title := "West Pakistan Agriculturists� Loans Act, 1958",
    year := 1958,
    sections := instr_905_sections,
    defs := instr_905_defs,
    internalRefs := instr_905_internalRefs,
    externalRefs := instr_905_externalRefs,
    defRefs := instr_905_defRefs }
theorem instr_905_internal : internalFaults instr_905 = [] := by decide +kernel
theorem instr_905_omitted : omittedRefFaults instr_905 = [] := by decide +kernel
theorem instr_905_external : externalFaults statuteIndex instr_905 = [("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1951"), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1955"), ("body:5", "Agriculturists' Loans (Sind Amendment) Act, 1941"), ("body:5", "Khairpur State Agriculturists' Loans Act, 1952"), ("body:5", "West Pakistan Agriculturists' Loans Ordinance, 1958")] := by decide +kernel
theorem instr_905_defrefs : defRefFaults instr_905 = [] := by decide +kernel

-- PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965: West Pakistan and Control of Loudspeakers sound Amplifiers, 1965
def instr_906_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "cl:(d)", "ss:(2)", "expl"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_906_defs : List String :=
  []
def instr_906_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_906_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 109)]
def instr_906_defRefs : List (String × String × Nat) :=
  []
def instr_906 : Instr :=
  { code := "PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965",
    title := "West Pakistan and Control of Loudspeakers sound Amplifiers, 1965",
    year := 1965,
    sections := instr_906_sections,
    defs := instr_906_defs,
    internalRefs := instr_906_internalRefs,
    externalRefs := instr_906_externalRefs,
    defRefs := instr_906_defRefs }
theorem instr_906_internal : internalFaults instr_906 = [] := by decide +kernel
theorem instr_906_omitted : omittedRefFaults instr_906 = [] := by decide +kernel
theorem instr_906_external : externalFaults statuteIndex instr_906 = [] := by decide +kernel
theorem instr_906_defrefs : defRefFaults instr_906 = [] := by decide +kernel

-- ACT-III-1963: West Pakistan Animals Slaughter Control Act, 1963
def instr_907_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(l)", "def:animal", "def:carcass", "def:cull", "def:Government", "def:local authority", "def:prescribed", "def:slaughter", "def:slaughter-house", "def:stock yard", "def:area", "def:useful animal", "def:Veterinary Officer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_907_defs : List String :=
  ["animal", "carcass", "cull", "Government", "local authority", "prescribed", "slaughter", "slaughter-house", "stock yard", "area", "useful animal", "Veterinary Officer"]
def instr_907_internalRefs : List (String × String × Nat) :=
  [("body:8", "3", 2), ("body:8", "3", 2)]
def instr_907_externalRefs : List (String × String × Nat) :=
  [("body:2", "Electoral College Act, 1964", 962), ("body:2", "ACT-II-1924", 65), ("body:10", "ACT-V-1898", 109), ("body:12", "Karachi Cattle Slaughter Control Act, 1950", 962)]
def instr_907_defRefs : List (String × String × Nat) :=
  []
def instr_907 : Instr :=
  { code := "ACT-III-1963",
    title := "West Pakistan Animals Slaughter Control Act, 1963",
    year := 1963,
    sections := instr_907_sections,
    defs := instr_907_defs,
    internalRefs := instr_907_internalRefs,
    externalRefs := instr_907_externalRefs,
    defRefs := instr_907_defRefs }
theorem instr_907_internal : internalFaults instr_907 = [] := by decide +kernel
theorem instr_907_omitted : omittedRefFaults instr_907 = [] := by decide +kernel
theorem instr_907_external : externalFaults statuteIndex instr_907 = [("body:2", "Electoral College Act, 1964"), ("body:12", "Karachi Cattle Slaughter Control Act, 1950")] := by decide +kernel
theorem instr_907_defrefs : defRefFaults instr_907 = [] := by decide +kernel

-- ORD-XX-1961: West Pakistan Anti-Corruption Establishment Ordinance, 1961
def instr_908_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "def:Establishment", "def:Director", "def:Government", "def:Public servant", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_908_defs : List String :=
  ["Establishment", "Director", "Government", "Public servant", "Schedule"]
def instr_908_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "4", 3)]
def instr_908_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:3", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("body:7", "Sind Prevention of Bribery and Corruption Act, 1950", 962)]
def instr_908_defRefs : List (String × String × Nat) :=
  []
def instr_908 : Instr :=
  { code := "ORD-XX-1961",
    title := "West Pakistan Anti-Corruption Establishment Ordinance, 1961",
    year := 1961,
    sections := instr_908_sections,
    defs := instr_908_defs,
    internalRefs := instr_908_internalRefs,
    externalRefs := instr_908_externalRefs,
    defRefs := instr_908_defRefs }
theorem instr_908_internal : internalFaults instr_908 = [] := by decide +kernel
theorem instr_908_omitted : omittedRefFaults instr_908 = [] := by decide +kernel
theorem instr_908_external : externalFaults statuteIndex instr_908 = [("body:3", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:7", "Sind Prevention of Bribery and Corruption Act, 1950")] := by decide +kernel
theorem instr_908_defrefs : defRefFaults instr_908 = [] := by decide +kernel

-- ORD-II-1962: West Pakistan Civil Courts Ordinance, 1962
def instr_909_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Government", "def:High Court", "def:land", "def:land suit", "def:prescribed", "def:small cause", "def:unclassed suit"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(ii)", "scl:(iii)", "ss:(5)"] }]
def instr_909_defs : List String :=
  ["Government", "High Court", "land", "land suit", "prescribed", "small cause", "unclassed suit"]
def instr_909_internalRefs : List (String × String × Nat) :=
  [("body:16", "14", 13), ("body:16", "15", 14), ("body:22", "21", 20)]
def instr_909_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provincial Small Cause Courts Act, 1887", 962), ("body:3", "Provincial Small Cause Courts Act, 1887", 962), ("body:11", "Provincial Small Cause Courts Act, 1887", 962), ("body:12", "ACT-XXXIX-1925", 838), ("body:15", "ACT-V-1908", 108), ("body:16", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:24", "West Pakistan Civil Courts (Amendment) Act, 1963", 962), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-XXXIX-1925", 838), ("body:24", "Lunacy Act, 1912", 962), ("body:24", "ACT-VIII-1890", 301)]
def instr_909_defRefs : List (String × String × Nat) :=
  []
def instr_909 : Instr :=
  { code := "ORD-II-1962",
    title := "West Pakistan Civil Courts Ordinance, 1962",
    year := 1962,
    sections := instr_909_sections,
    defs := instr_909_defs,
    internalRefs := instr_909_internalRefs,
    externalRefs := instr_909_externalRefs,
    defRefs := instr_909_defRefs }
theorem instr_909_internal : internalFaults instr_909 = [] := by decide +kernel
theorem instr_909_omitted : omittedRefFaults instr_909 = [] := by decide +kernel
theorem instr_909_external : externalFaults statuteIndex instr_909 = [("body:2", "Provincial Small Cause Courts Act, 1887"), ("body:3", "Provincial Small Cause Courts Act, 1887"), ("body:11", "Provincial Small Cause Courts Act, 1887"), ("body:24", "West Pakistan Civil Courts (Amendment) Act, 1963"), ("body:24", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_909_defrefs : defRefFaults instr_909 = [] := by decide +kernel

-- ORD-VI-1960: West Pakistan Consolidation of Holdings Ordinance, 1960
def instr_910_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:arrears of land-revenue", "def:Board of Revenue", "def:Collector", "def:Commissioner", "def:Consolidation Officer", "def:consolidation of holdings", "def:estate", "def:Government", "def:holding", "def:land-revenue", "def:prescribed", "def:Registrar", "def:Revenue Officer", "def:sub-division"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "18A", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "cl:(j)"] }]
def instr_910_defs : List String :=
  ["arrears of land-revenue", "Board of Revenue", "Collector", "Commissioner", "Consolidation Officer", "consolidation of holdings", "estate", "Government", "holding", "land-revenue", "prescribed", "Registrar", "Revenue Officer", "sub-division"]
def instr_910_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "7", 6), ("body:9", "3", 2), ("body:9", "29", 29), ("body:11", "10", 9), ("body:17", "29", 29), ("body:18A", "18", 17), ("body:19", "15", 14), ("body:21", "12", 11), ("body:21", "20", 20), ("body:29", "3", 2), ("body:29", "3", 2)]
def instr_910_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:4", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:4", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:11", "ACT-IX-1908", 431), ("body:29", "Punjab Consolidation of Holdings Act, 1936", 962), ("body:29", "North- West Frontier Province Consolidation of Holdings Act, 1946", 962)]
def instr_910_defRefs : List (String × String × Nat) :=
  []
def instr_910 : Instr :=
  { code := "ORD-VI-1960",
    title := "West Pakistan Consolidation of Holdings Ordinance, 1960",
    year := 1960,
    sections := instr_910_sections,
    defs := instr_910_defs,
    internalRefs := instr_910_internalRefs,
    externalRefs := instr_910_externalRefs,
    defRefs := instr_910_defRefs }
theorem instr_910_internal : internalFaults instr_910 = [] := by decide +kernel
theorem instr_910_omitted : omittedRefFaults instr_910 = [] := by decide +kernel
theorem instr_910_external : externalFaults statuteIndex instr_910 = [("body:2", "West Pakistan Board of Revenue Act, 1957"), ("body:4", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:4", "Displaced Persons (Land Settlement) Act, 1958"), ("body:29", "Punjab Consolidation of Holdings Act, 1936"), ("body:29", "North- West Frontier Province Consolidation of Holdings Act, 1946")] := by decide +kernel
theorem instr_910_defrefs : defRefFaults instr_910 = [] := by decide +kernel

-- ORD-XXXV-1959: West Pakistan Control of Goondas Ordinance, 1959
def instr_911_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "1A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Government", "def:prescribed", "def:Tribunal"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(ii)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(e)", "scl:(v)", "scl:(vi)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "22A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22B", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27A", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] }]
def instr_911_defs : List String :=
  ["Government", "prescribed", "Tribunal"]
def instr_911_internalRefs : List (String × String × Nat) :=
  [("body:1A", "2", 2), ("body:5", "13", 13), ("body:6", "5", 5), ("body:7", "6", 6), ("body:14", "13", 13), ("body:15", "13", 13), ("body:15", "14", 14), ("body:16", "14", 14), ("body:16", "14", 14), ("body:17", "10", 10), ("body:17", "13", 13), ("body:18", "4", 4), ("body:18", "8", 8), ("body:18", "13", 13), ("body:18", "14", 14), ("body:18", "16", 16), ("body:19", "4", 4), ("body:19", "13", 13), ("body:19", "16", 16), ("body:20", "13", 13), ("body:21", "14", 14), ("body:22A", "14", 14), ("body:22A", "13", 13), ("body:22B", "22A", 24), ("body:22B", "14", 14), ("body:22B", "13", 13), ("body:28", "14", 14)]
def instr_911_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 109), ("body:4", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109), ("body:13", "West Pakistan Suppression of Prostitution Ordinance, 1961", 962), ("body:13", "ACT-XLV-1860", 652), ("body:13", "ACT-XLV-1860", 652), ("body:13", "ACT-XLV-1860", 652), ("body:16", "ACT-V-1898", 109), ("body:16", "ACT-V-1898", 109), ("body:18", "ACT-IX-1908", 431), ("body:21A", "ACT-XLV-1860", 652), ("body:21A", "Whipping Act, 1909", 962), ("body:22A", "ORD-XLV-1960", 723), ("sch1:4", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:2", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:2", "ACT-XLV-1860", 652), ("sch1:4", "ACT-XLV-1860", 652), ("sch1:6", "ACT-XLV-1860", 652), ("sch1:6", "ACT-XLV-1860", 652), ("sch1:6", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:3", "ACT-XLV-1860", 652), ("sch1:partII/1", "Opium Act, 1878", 962)]
def instr_911_defRefs : List (String × String × Nat) :=
  [("body:16", "Tribunal", 2)]
def instr_911 : Instr :=
  { code := "ORD-XXXV-1959",
    title := "West Pakistan Control of Goondas Ordinance, 1959",
    year := 1959,
    sections := instr_911_sections,
    defs := instr_911_defs,
    internalRefs := instr_911_internalRefs,
    externalRefs := instr_911_externalRefs,
    defRefs := instr_911_defRefs }
theorem instr_911_internal : internalFaults instr_911 = [] := by decide +kernel
theorem instr_911_omitted : omittedRefFaults instr_911 = [] := by decide +kernel
theorem instr_911_external : externalFaults statuteIndex instr_911 = [("body:13", "West Pakistan Suppression of Prostitution Ordinance, 1961"), ("body:21A", "Whipping Act, 1909"), ("sch1:partII/1", "Opium Act, 1878")] := by decide +kernel
theorem instr_911_defrefs : defRefFaults instr_911 = [] := by decide +kernel

-- ACT-XLV-1958: West Pakistan Departmental Inquiries (Powers) Act, 1958
def instr_912_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_912_defs : List String :=
  []
def instr_912_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_912_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:4", "West Pakistan Departmental Inquiries (Powers) Ordinance, 1958", 962)]
def instr_912_defRefs : List (String × String × Nat) :=
  []
def instr_912 : Instr :=
  { code := "ACT-XLV-1958",
    title := "West Pakistan Departmental Inquiries (Powers) Act, 1958",
    year := 1958,
    sections := instr_912_sections,
    defs := instr_912_defs,
    internalRefs := instr_912_internalRefs,
    externalRefs := instr_912_externalRefs,
    defRefs := instr_912_defRefs }
theorem instr_912_internal : internalFaults instr_912 = [] := by decide +kernel
theorem instr_912_omitted : omittedRefFaults instr_912 = [] := by decide +kernel
theorem instr_912_external : externalFaults statuteIndex instr_912 = [("body:4", "West Pakistan Departmental Inquiries (Powers) Ordinance, 1958")] := by decide +kernel
theorem instr_912_defrefs : defRefFaults instr_912 = [] := by decide +kernel

-- ACT-XXXVI-1958: West Pakistan Epidemic Diseases Act, 1958
def instr_913_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_913_defs : List String :=
  []
def instr_913_internalRefs : List (String × String × Nat) :=
  []
def instr_913_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652), ("body:5", "Epidemic Diseases Act, 1897", 962), ("body:5", "Khairpur State Epidemic Diseases Act, 1941", 962), ("body:5", "Epidemic Diseases (Punjab Amendment) Act, 1944", 962)]
def instr_913_defRefs : List (String × String × Nat) :=
  []
def instr_913 : Instr :=
  { code := "ACT-XXXVI-1958",
    title := "West Pakistan Epidemic Diseases Act, 1958",
    year := 1958,
    sections := instr_913_sections,
    defs := instr_913_defs,
    internalRefs := instr_913_internalRefs,
    externalRefs := instr_913_externalRefs,
    defRefs := instr_913_defRefs }
theorem instr_913_internal : internalFaults instr_913 = [] := by decide +kernel
theorem instr_913_omitted : omittedRefFaults instr_913 = [] := by decide +kernel
theorem instr_913_external : externalFaults statuteIndex instr_913 = [("body:5", "Epidemic Diseases Act, 1897"), ("body:5", "Khairpur State Epidemic Diseases Act, 1941"), ("body:5", "Epidemic Diseases (Punjab Amendment) Act, 1944")] := by decide +kernel
theorem instr_913_defrefs : defRefFaults instr_913 = [] := by decide +kernel

-- ACT-XXXIV-1958: West Pakistan Essential Services (Maintenance) Act, 1958
def instr_914_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "def:employment", "def:essential service", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_914_defs : List String :=
  ["employment", "essential service", "Government"]
def instr_914_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3)]
def instr_914_externalRefs : List (String × String × Nat) :=
  [("body:10", "North-West Frontier Province Essential Services (Maintenance) Act, 1946", 962), ("body:10", "West Pakistan Essential Services (Maintenance) Ordinance, 1957", 962)]
def instr_914_defRefs : List (String × String × Nat) :=
  []
def instr_914 : Instr :=
  { code := "ACT-XXXIV-1958",
    title := "West Pakistan Essential Services (Maintenance) Act, 1958",
    year := 1958,
    sections := instr_914_sections,
    defs := instr_914_defs,
    internalRefs := instr_914_internalRefs,
    externalRefs := instr_914_externalRefs,
    defRefs := instr_914_defRefs }
theorem instr_914_internal : internalFaults instr_914 = [] := by decide +kernel
theorem instr_914_omitted : omittedRefFaults instr_914 = [] := by decide +kernel
theorem instr_914_external : externalFaults statuteIndex instr_914 = [("body:10", "North-West Frontier Province Essential Services (Maintenance) Act, 1946"), ("body:10", "West Pakistan Essential Services (Maintenance) Ordinance, 1957")] := by decide +kernel
theorem instr_914_defrefs : defRefFaults instr_914 = [] := by decide +kernel

-- ORD-XXX-1961: West Pakistan Fisheries Ordinance, 1961
def instr_915_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl", "cl:(h)", "def:Director of Fisheries", "def:fish", "def:fixed engine", "def:Government", "def:special permit", "def:prescribed", "def:private water", "def:water"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] }]
def instr_915_defs : List String :=
  ["Director of Fisheries", "fish", "fixed engine", "Government", "special permit", "prescribed", "private water", "water"]
def instr_915_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:15", "6", 5), ("body:15", "7", 6), ("body:15", "8", 7), ("body:15", "9", 8), ("body:15", "11", 10), ("body:17", "6", 5), ("body:17", "7", 6), ("body:17", "11", 10), ("body:17", "8", 7), ("body:17", "9", 8), ("body:17", "10", 9), ("body:17", "12", 11)]
def instr_915_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652), ("body:27", "Punjab Fisheries Act, 1941", 962), ("body:27", "Bahawalpur State Fisheries Act, 1951", 962)]
def instr_915_defRefs : List (String × String × Nat) :=
  []
def instr_915 : Instr :=
  { code := "ORD-XXX-1961",
    title := "West Pakistan Fisheries Ordinance, 1961",
    year := 1961,
    sections := instr_915_sections,
    defs := instr_915_defs,
    internalRefs := instr_915_internalRefs,
    externalRefs := instr_915_externalRefs,
    defRefs := instr_915_defRefs }
theorem instr_915_internal : internalFaults instr_915 = [] := by decide +kernel
theorem instr_915_omitted : omittedRefFaults instr_915 = [] := by decide +kernel
theorem instr_915_external : externalFaults statuteIndex instr_915 = [("body:27", "Punjab Fisheries Act, 1941"), ("body:27", "Bahawalpur State Fisheries Act, 1951")] := by decide +kernel
theorem instr_915_defrefs : defRefFaults instr_915 = [] := by decide +kernel

-- ACT-XX-1958: West Pakistan Foodstuffs (Control) Act, 1958
def instr_916_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "def:foodstuff", "def:Government", "def:notified order"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_916_defs : List String :=
  ["foodstuff", "Government", "notified order"]
def instr_916_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:6", "3", 2), ("body:6", "3", 2), ("body:6", "3", 2), ("body:7", "3", 2), ("body:8", "3", 2), ("body:9", "3", 2), ("body:12", "3", 2), ("body:13", "3", 2), ("body:13", "3", 2)]
def instr_916_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-XLV-1860", 652), ("body:11", "Evidence Act, 1872", 962), ("body:14", "Bahawalpur Foodgrains Control Act, 1947", 962), ("body:14", "Bahawalpur Control of Essential Supplies Commodities Act, 1948", 962), ("body:14", "West Pakistan Foodstuffs (Control) Ordinance, 1957", 962)]
def instr_916_defRefs : List (String × String × Nat) :=
  []
def instr_916 : Instr :=
  { code := "ACT-XX-1958",
    title := "West Pakistan Foodstuffs (Control) Act, 1958",
    year := 1958,
    sections := instr_916_sections,
    defs := instr_916_defs,
    internalRefs := instr_916_internalRefs,
    externalRefs := instr_916_externalRefs,
    defRefs := instr_916_defRefs }
theorem instr_916_internal : internalFaults instr_916 = [] := by decide +kernel
theorem instr_916_omitted : omittedRefFaults instr_916 = [] := by decide +kernel
theorem instr_916_external : externalFaults statuteIndex instr_916 = [("body:11", "Evidence Act, 1872"), ("body:14", "Bahawalpur Foodgrains Control Act, 1947"), ("body:14", "Bahawalpur Control of Essential Supplies Commodities Act, 1948"), ("body:14", "West Pakistan Foodstuffs (Control) Ordinance, 1957")] := by decide +kernel
theorem instr_916_defrefs : defRefFaults instr_916 = [] := by decide +kernel

-- ORD-XLII-1959: West Pakistan Goats (Restriction) Ordinance, 1959
def instr_917_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "def:Government", "def:prescribed", "def:slaughter-house"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_917_defs : List String :=
  ["Government", "prescribed", "slaughter-house"]
def instr_917_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4), ("body:9", "8", 7)]
def instr_917_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109)]
def instr_917_defRefs : List (String × String × Nat) :=
  []
def instr_917 : Instr :=
  { code := "ORD-XLII-1959",
    title := "West Pakistan Goats (Restriction) Ordinance, 1959",
    year := 1959,
    sections := instr_917_sections,
    defs := instr_917_defs,
    internalRefs := instr_917_internalRefs,
    externalRefs := instr_917_externalRefs,
    defRefs := instr_917_defRefs }
theorem instr_917_internal : internalFaults instr_917 = [] := by decide +kernel
theorem instr_917_omitted : omittedRefFaults instr_917 = [] := by decide +kernel
theorem instr_917_external : externalFaults statuteIndex instr_917 = [] := by decide +kernel
theorem instr_917_defrefs : defRefFaults instr_917 = [] := by decide +kernel

-- ORD-XXII-1962-2: West Pakistan Government Dues Recovery Ordinance, 1962
def instr_918_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_918_defs : List String :=
  []
def instr_918_internalRefs : List (String × String × Nat) :=
  []
def instr_918_externalRefs : List (String × String × Nat) :=
  [("body:3", "Revenue Recoveries Act, 1890", 962)]
def instr_918_defRefs : List (String × String × Nat) :=
  []
def instr_918 : Instr :=
  { code := "ORD-XXII-1962-2",
    title := "West Pakistan Government Dues Recovery Ordinance, 1962",
    year := 1962,
    sections := instr_918_sections,
    defs := instr_918_defs,
    internalRefs := instr_918_internalRefs,
    externalRefs := instr_918_externalRefs,
    defRefs := instr_918_defRefs }
theorem instr_918_internal : internalFaults instr_918 = [] := by decide +kernel
theorem instr_918_omitted : omittedRefFaults instr_918 = [] := by decide +kernel
theorem instr_918_external : externalFaults statuteIndex instr_918 = [("body:3", "Revenue Recoveries Act, 1890")] := by decide +kernel
theorem instr_918_defrefs : defRefFaults instr_918 = [] := by decide +kernel

-- ORD-XI-1960: West Pakistan Government Educational and Training Institutions Ordinance, 1960
def instr_919_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Board", "def:Chairman", "def:institution", "def:Government", "def:Member", "def:prescribed", "def:Principal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] }]
def instr_919_defs : List String :=
  ["Board", "Chairman", "institution", "Government", "Member", "prescribed", "Principal"]
def instr_919_internalRefs : List (String × String × Nat) :=
  [("body:2", "1", 0), ("body:9", "1", 0), ("body:10", "1", 0)]
def instr_919_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 652)]
def instr_919_defRefs : List (String × String × Nat) :=
  []
def instr_919 : Instr :=
  { code := "ORD-XI-1960",
    title := "West Pakistan Government Educational and Training Institutions Ordinance, 1960",
    year := 1960,
    sections := instr_919_sections,
    defs := instr_919_defs,
    internalRefs := instr_919_internalRefs,
    externalRefs := instr_919_externalRefs,
    defRefs := instr_919_defRefs }
theorem instr_919_internal : internalFaults instr_919 = [] := by decide +kernel
theorem instr_919_omitted : omittedRefFaults instr_919 = [] := by decide +kernel
theorem instr_919_external : externalFaults statuteIndex instr_919 = [] := by decide +kernel
theorem instr_919_defrefs : defRefFaults instr_919 = [] := by decide +kernel

-- ORD-XIV-1960: West Pakistan Government Servants Benevolent Fund Ordinance, 1960
def instr_920_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Fund", "def:gazetted Government servant", "def:Government", "def:Government Servant", "def:non-gazetted Government servant", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "6B", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_920_defs : List String :=
  ["Fund", "gazetted Government servant", "Government", "Government Servant", "non-gazetted Government servant", "prescribed"]
def instr_920_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6A", "6", 5), ("body:6B", "6", 5)]
def instr_920_externalRefs : List (String × String × Nat) :=
  []
def instr_920_defRefs : List (String × String × Nat) :=
  []
def instr_920 : Instr :=
  { code := "ORD-XIV-1960",
    title := "West Pakistan Government Servants Benevolent Fund Ordinance, 1960",
    year := 1960,
    sections := instr_920_sections,
    defs := instr_920_defs,
    internalRefs := instr_920_internalRefs,
    externalRefs := instr_920_externalRefs,
    defRefs := instr_920_defRefs }
theorem instr_920_internal : internalFaults instr_920 = [] := by decide +kernel
theorem instr_920_omitted : omittedRefFaults instr_920 = [] := by decide +kernel
theorem instr_920_external : externalFaults statuteIndex instr_920 = [] := by decide +kernel
theorem instr_920_defrefs : defRefFaults instr_920 = [] := by decide +kernel

-- ACT-XXV-1958: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958
def instr_921_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "def:building", "def:Committee", "def:Government", "def:graveyard", "def:High Court", "def:land", "def:prescribed", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_921_defs : List String :=
  ["building", "Committee", "Government", "graveyard", "High Court", "land", "prescribed", "Tribunal"]
def instr_921_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "7", 6), ("body:5", "4", 3), ("body:6", "5", 4), ("body:7", "6", 5), ("body:7", "8", 7), ("body:7", "9", 8), ("body:8", "6", 5), ("body:8", "5", 4), ("body:9", "6", 5), ("body:9", "5", 4), ("body:10", "9", 8), ("body:10", "9", 8), ("body:11", "8", 7), ("body:11", "9", 8), ("body:11", "10", 9), ("body:12", "6", 5), ("body:13", "12", 11), ("body:17", "8", 7), ("body:19", "15", 14)]
def instr_921_externalRefs : List (String × String × Nat) :=
  [("body:2", "City of Lahore Corporation Act, 1941", 962), ("body:2", "Punjab Municipal Act, 1911", 962), ("body:2", "ACT-I-1894", 409), ("body:8", "ACT-I-1894", 409), ("body:16", "ACT-V-1908", 108), ("body:16", "ACT-V-1908", 108), ("body:16", "ACT-V-1898", 109), ("body:16", "Evidence Act, 1872", 962)]
def instr_921_defRefs : List (String × String × Nat) :=
  []
def instr_921 : Instr :=
  { code := "ACT-XXV-1958",
    title := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958",
    year := 1958,
    sections := instr_921_sections,
    defs := instr_921_defs,
    internalRefs := instr_921_internalRefs,
    externalRefs := instr_921_externalRefs,
    defRefs := instr_921_defRefs }
theorem instr_921_internal : internalFaults instr_921 = [] := by decide +kernel
theorem instr_921_omitted : omittedRefFaults instr_921 = [] := by decide +kernel
theorem instr_921_external : externalFaults statuteIndex instr_921 = [("body:2", "City of Lahore Corporation Act, 1941"), ("body:2", "Punjab Municipal Act, 1911"), ("body:16", "Evidence Act, 1872")] := by decide +kernel
theorem instr_921_defrefs : defRefFaults instr_921 = [] := by decide +kernel

-- ORD-XI-1959: West Pakistan Hindu Women�s Rights to Agricultural Land Ordinance, 1959
def instr_922_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] }]
def instr_922_defs : List String :=
  []
def instr_922_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_922_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1925", 838), ("body:4", "Hindu Women's Rights to Property Act, 1937", 962), ("body:4", "North-West Frontier Province Hindu Women's Rights to Property (Extension to Agricultural Land) Act, 1942", 962), ("body:4", "Hindu Women's Rights to Property (Sind Extension to Agricultural Land) Act, 1943", 962)]
def instr_922_defRefs : List (String × String × Nat) :=
  []
def instr_922 : Instr :=
  { code := "ORD-XI-1959",
    title := "West Pakistan Hindu Women�s Rights to Agricultural Land Ordinance, 1959",
    year := 1959,
    sections := instr_922_sections,
    defs := instr_922_defs,
    internalRefs := instr_922_internalRefs,
    externalRefs := instr_922_externalRefs,
    defRefs := instr_922_defRefs }
theorem instr_922_internal : internalFaults instr_922 = [] := by decide +kernel
theorem instr_922_omitted : omittedRefFaults instr_922 = [] := by decide +kernel
theorem instr_922_external : externalFaults statuteIndex instr_922 = [("body:4", "Hindu Women's Rights to Property Act, 1937"), ("body:4", "North-West Frontier Province Hindu Women's Rights to Property (Extension to Agricultural Land) Act, 1942"), ("body:4", "Hindu Women's Rights to Property (Sind Extension to Agricultural Land) Act, 1943")] := by decide +kernel
theorem instr_922_defrefs : defRefFaults instr_922 = [] := by decide +kernel

-- ORD-V-1960: West Pakistan Historical Mosques and Shrines Fund Cess Ordinance, 1960
def instr_923_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "def:cess", "def:Government", "def:historical mosque", "def:historical shrine", "def:land revenue", "def:prescribed", "def:urban immovable property tax"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_923_defs : List String :=
  ["cess", "Government", "historical mosque", "historical shrine", "land revenue", "prescribed", "urban immovable property tax"]
def instr_923_internalRefs : List (String × String × Nat) :=
  []
def instr_923_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1958", 947)]
def instr_923_defRefs : List (String × String × Nat) :=
  []
def instr_923 : Instr :=
  { code := "ORD-V-1960",
    title := "West Pakistan Historical Mosques and Shrines Fund Cess Ordinance, 1960",
    year := 1960,
    sections := instr_923_sections,
    defs := instr_923_defs,
    internalRefs := instr_923_internalRefs,
    externalRefs := instr_923_externalRefs,
    defRefs := instr_923_defRefs }
theorem instr_923_internal : internalFaults instr_923 = [] := by decide +kernel
theorem instr_923_omitted : omittedRefFaults instr_923 = [] := by decide +kernel
theorem instr_923_external : externalFaults statuteIndex instr_923 = [] := by decide +kernel
theorem instr_923_defrefs : defRefFaults instr_923 = [] := by decide +kernel

-- ACT-IV-1958: West Pakistan Horse-race Betting Tax Act, 1958
def instr_924_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:backer", "def:betting", "def:book-maker", "def:Government", "def:manager", "def:prescribed", "def:race-meeting", "def:totalizator"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4B", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] }]
def instr_924_defs : List String :=
  ["backer", "betting", "book-maker", "Government", "manager", "prescribed", "race-meeting", "totalizator"]
def instr_924_internalRefs : List (String × String × Nat) :=
  [("body:7", "3", 2), ("body:7", "4", 3), ("body:7", "3", 2), ("body:7", "4", 3), ("body:9", "3", 2), ("body:9", "4", 3), ("body:9", "7", 8)]
def instr_924_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XLV-1860", 652), ("body:12", "Sind Betting Tax Act, 1938", 962), ("body:12", "Punjab Horse-Race Betting Tax Act, 1950", 962), ("body:12", "Sind Betting Tax Act, 1938", 962)]
def instr_924_defRefs : List (String × String × Nat) :=
  []
def instr_924 : Instr :=
  { code := "ACT-IV-1958",
    title := "West Pakistan Horse-race Betting Tax Act, 1958",
    year := 1958,
    sections := instr_924_sections,
    defs := instr_924_defs,
    internalRefs := instr_924_internalRefs,
    externalRefs := instr_924_externalRefs,
    defRefs := instr_924_defRefs }
theorem instr_924_internal : internalFaults instr_924 = [] := by decide +kernel
theorem instr_924_omitted : omittedRefFaults instr_924 = [] := by decide +kernel
theorem instr_924_external : externalFaults statuteIndex instr_924 = [("body:12", "Sind Betting Tax Act, 1938"), ("body:12", "Punjab Horse-Race Betting Tax Act, 1950"), ("body:12", "Sind Betting Tax Act, 1938")] := by decide +kernel
theorem instr_924_defrefs : defRefFaults instr_924 = [] := by decide +kernel

-- ORD-IV-1963: West Pakistan Industries (Control on Establishment and Enlargement) Ordinance, 1963
def instr_925_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Director", "def:Government", "def:industrial undertaking", "def:local area", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_925_defs : List String :=
  ["Director", "Government", "industrial undertaking", "local area", "rules"]
def instr_925_internalRefs : List (String × String × Nat) :=
  [("body:1", "2", 1), ("body:2", "3", 2), ("body:2", "12", 11), ("body:2", "3", 2), ("body:2", "12", 11), ("body:2", "1", 0), ("body:7", "3", 2), ("body:7", "4", 3), ("body:7", "3", 2), ("body:7", "4", 3)]
def instr_925_externalRefs : List (String × String × Nat) :=
  []
def instr_925_defRefs : List (String × String × Nat) :=
  []
def instr_925 : Instr :=
  { code := "ORD-IV-1963",
    title := "West Pakistan Industries (Control on Establishment and Enlargement) Ordinance, 1963",
    year := 1963,
    sections := instr_925_sections,
    defs := instr_925_defs,
    internalRefs := instr_925_internalRefs,
    externalRefs := instr_925_externalRefs,
    defRefs := instr_925_defRefs }
theorem instr_925_internal : internalFaults instr_925 = [] := by decide +kernel
theorem instr_925_omitted : omittedRefFaults instr_925 = [] := by decide +kernel
theorem instr_925_external : externalFaults statuteIndex instr_925 = [] := by decide +kernel
theorem instr_925_defrefs : defRefFaults instr_925 = [] := by decide +kernel

-- ACT-XXXIX-2018: West Pakistan Juvenile Smoking (Repeal) Act, 2018
def instr_926_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_926_defs : List String :=
  []
def instr_926_internalRefs : List (String × String × Nat) :=
  []
def instr_926_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Juvenile Smoking Ordinance, 1959", 962)]
def instr_926_defRefs : List (String × String × Nat) :=
  []
def instr_926 : Instr :=
  { code := "ACT-XXXIX-2018",
    title := "West Pakistan Juvenile Smoking (Repeal) Act, 2018",
    year := 2018,
    sections := instr_926_sections,
    defs := instr_926_defs,
    internalRefs := instr_926_internalRefs,
    externalRefs := instr_926_externalRefs,
    defRefs := instr_926_defRefs }
theorem instr_926_internal : internalFaults instr_926 = [] := by decide +kernel
theorem instr_926_omitted : omittedRefFaults instr_926 = [] := by decide +kernel
theorem instr_926_external : externalFaults statuteIndex instr_926 = [("body:2", "West Pakistan Juvenile Smoking Ordinance, 1959")] := by decide +kernel
theorem instr_926_defrefs : defRefFaults instr_926 = [] := by decide +kernel

-- ACT-XVII-1967: West Pakistan Land-Revenue Act, 1967
def instr_927_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "def:agricultural year", "def:arrears of land-revenue", "def:assessment circle", "def:Board of Revenue", "def:boundary mark", "def:commencement", "def:defaulter", "def:encumbrance", "def:estate", "def:holding", "def:land-lord", "def:land-owner", "def:land-revenue", "def:legal practitioner", "def:prescribed", "def:rates and cesses", "def:rent", "def:Revenue Court", "def:Revenue Officer", "def:survey mark", "def:Khasra number", "def:tenant", "def:tenancy", "def:Village Officer"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["cl:(l)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(b)", "ss:(8)", "cl:(a)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "115A", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := [] },
   { ctx := "body", label := "140", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "152", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "156", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "157", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "expl", "ss:(2)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "163", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "165", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "166", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "170", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)"] },
   { ctx := "body", label := "173", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "174", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "175", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "expl", "ss:(2)"] },
   { ctx := "body", label := "176", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "177", omitted := false, subs := [] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "ss:(4)", "cl:(b)", "scl:(i)", "scl:(ii)", "expl", "ss:(5)"] },
   { ctx := "sch1", label := "partONE", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partONE/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partTWO/7", omitted := false, subs := [] }]
def instr_927_defs : List String :=
  ["agricultural year", "arrears of land-revenue", "assessment circle", "Board of Revenue", "boundary mark", "commencement", "defaulter", "encumbrance", "estate", "holding", "land-lord", "land-owner", "land-revenue", "legal practitioner", "prescribed", "rates and cesses", "rent", "Revenue Court", "Revenue Officer", "survey mark", "Khasra number", "tenant", "tenancy", "Village Officer"]
def instr_927_internalRefs : List (String × String × Nat) :=
  [("body:10", "16", 15), ("body:25", "24", 23), ("body:38", "37", 36), ("body:41", "39", 38), ("body:43", "42", 41), ("body:44", "45", 44), ("body:45", "43", 42), ("body:48", "42", 41), ("body:48", "47", 46), ("body:51", "49", 48), ("body:51", "50", 49), ("body:56", "59", 58), ("body:61", "60", 59), ("body:61", "59", 58), ("body:63", "59", 58), ("body:63", "26", 25), ("body:64", "63", 62), ("body:64", "61", 60), ("body:67", "61", 60), ("body:67", "61", 60), ("body:69", "62", 61), ("body:69", "68", 67), ("body:69", "62", 61), ("body:70", "64", 63), ("body:70", "65", 64), ("body:70", "49", 48), ("body:70", "50", 49), ("body:70", "73", 72), ("body:71", "72", 71), ("body:71", "61", 60), ("body:72", "71", 70), ("body:80", "81", 80), ("body:80", "82", 81), ("body:80", "83", 82), ("body:80", "88", 87), ("body:80", "90", 89), ("body:82", "81", 80), ("body:82", "24", 23), ("body:84", "80", 79), ("body:85", "84", 83), ("body:86", "85", 84), ("body:87", "85", 84), ("body:87", "86", 85), ("body:88", "85", 84), ("body:88", "86", 85), ("body:89", "88", 87), ("body:91", "79", 78), ("body:92", "89", 88), ("body:93", "92", 91), ("body:94", "26", 25), ("body:97", "76", 75), ("body:99", "98", 97), ("body:101", "100", 99), ("body:101", "98", 97), ("body:104", "103", 102), ("body:106", "96", 95), ("body:106", "101", 100), ("body:106", "104", 103), ("body:106", "94", 93), ("body:107", "89", 88), ("body:108", "92", 91), ("body:108", "93", 92), ("body:108", "94", 93), ("body:108", "95", 94), ("body:108", "96", 95), ("body:108", "97", 96), ("body:108", "103", 102), ("body:108", "104", 103), ("body:108", "105", 104), ("body:108", "103", 102), ("body:108", "104", 103), ("body:108", "95", 94), ("body:112", "27", 26), ("body:112", "111", 110), ("body:113", "36", 35), ("body:114", "49", 48), ("body:114", "50", 49), ("body:115", "90", 89), ("body:118", "55", 54), ("body:118", "116", 116), ("body:120", "30", 29), ("body:123", "121", 121), ("body:123", "124", 124), ("body:123", "125", 125), ("body:123", "126", 126), ("body:124", "123", 123), ("body:124", "125", 125), ("body:124", "126", 126), ("body:124", "127", 127), ("body:125", "124", 124), ("body:126", "125", 125), ("body:126", "124", 124), ("body:126", "124", 124), ("body:127", "124", 124), ("body:127", "125", 125), ("body:127", "126", 126), ("body:127", "124", 124), ("body:128", "124", 124), ("body:128", "125", 125), ("body:128", "126", 126), ("body:128", "127", 127), ("body:130", "129", 129), ("body:136", "135", 135), ("body:137", "135", 135), ("body:140", "139", 139), ("body:143", "136", 136), ("body:144", "67", 66), ("body:146", "145", 145), ("body:147", "143", 143), ("body:147", "144", 144), ("body:147", "145", 145), ("body:147", "146", 146), ("body:151", "67", 66), ("body:155", "153", 153), ("body:155", "153", 153), ("body:155", "154", 154), ("body:162", "161", 161), ("body:173", "40", 39), ("body:173", "59", 58), ("body:175", "26", 25), ("body:179", "164", 164)]
def instr_927_externalRefs_0 : List (String × String × Nat) :=
  [("body:4", "West Pakistan Board of Revenue Act, 1957", 962), ("body:4", "Legal Practitioners Act, 1879", 962), ("body:22", "ACT-V-1908", 108), ("body:27", "ACT-XLV-1860", 652), ("body:50", "Punjab Land Revenue Act, 1887", 962), ("body:50", "Bombay Land Revenue Code, 1879", 962), ("body:50", "Sind Land Revenue Code, 1879", 962), ("body:51", "ACT-I-1894", 409), ("body:53", "ACT-I-1877", 826), ("body:56", "ACT-V-1958", 947), ("body:72", "West Pakistan General Clauses Act, 1956", 962), ("body:117", "ACT-XVI-1927", 280), ("body:126", "ACT-I-1894", 409), ("body:134", "ACT-XLV-1860", 652), ("body:137", "West Pakistan Land Reforms Regulation, 1959", 962), ("body:141", "ACT-V-1908", 108), ("body:160", "ACT-X-1940", 33), ("body:173", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("body:173", "ORD-II-1962", 908), ("body:174", "ORD-II-1962", 908), ("body:175", "Punjab Land Revenue Act, 1887", 962), ("body:178", "Companies Act, 1913", 962), ("body:184", "Bombay Land Revenue Code, 1879", 962), ("body:184", "Sind Land Revenue Code, 1879", 962), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("sch1:partONE/1", "Punjab Riverain Boundaries Act, 1899", 962), ("sch1:partONE/2", "Punjab Lands Revenue (Amendment) Act, 1912", 962), ("sch1:partONE/3", "Punjab Land-Revenue (Amendment) Act, 1928", 962), ("sch1:partONE/4", "Punjab Land-Revenue (Amendment) Act, 1929", 962), ("sch1:partONE/5", "Punjab Land-Revenue (Amendment) Act, 1934", 962), ("sch1:partONE/6", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1935", 962), ("sch1:partONE/7", "Punjab Land-Revenue (Amendment) Act, 1950", 962), ("sch1:partONE/8", "Punjab Land-Revenue (Second Amendment) Act, 1950", 962), ("sch1:partONE/9", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1954", 962), ("sch1:partONE/10", "Punjab Land-Revenue (Amendment) Act, 1955", 962), ("sch1:partONE/11", "Punjab Land-Revenue (Amendment) Act 1955", 962), ("sch1:partONE/12", "West Pakistan (Punjab Land-Revenue Act) (Amendment) Act, 1956", 962), ("sch1:partONE/13", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1959", 962), ("sch1:partONE/14", "West Pakistan Determination of Land-Revenue and Water-Rate Ordinance, 1959", 962), ("sch1:partONE/15", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962", 962), ("sch1:partONE/16", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962", 962), ("sch1:partONE/17", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1963", 962), ("sch1:partTWO/1", "Sind Revenue Jurisdiction Act, 1876", 962), ("sch1:partTWO/2", "Bombay Land-Revenue Code, 1879", 962), ("sch1:partTWO/3", "Sind Land Revenue Code, 1879", 962), ("sch1:partTWO/4", "Sind Village Officers Act, 1881", 962)]
def instr_927_externalRefs_1 : List (String × String × Nat) :=
  [("sch1:partTWO/5", "Punjab Land-Revenue Act, 1887", 962), ("sch1:partTWO/6", "Punjab Land-Revenue Act, 1887", 962), ("sch1:partTWO/7", "Punjab Land-Revenue Act, 1887", 962)]
def instr_927_externalRefs : List (String × String × Nat) :=
  instr_927_externalRefs_0 ++ (instr_927_externalRefs_1)
def instr_927_defRefs : List (String × String × Nat) :=
  []
def instr_927 : Instr :=
  { code := "ACT-XVII-1967",
    title := "West Pakistan Land-Revenue Act, 1967",
    year := 1967,
    sections := instr_927_sections,
    defs := instr_927_defs,
    internalRefs := instr_927_internalRefs,
    externalRefs := instr_927_externalRefs,
    defRefs := instr_927_defRefs }
theorem instr_927_internal : internalFaults instr_927 = [] := by decide +kernel
theorem instr_927_omitted : omittedRefFaults instr_927 = [] := by decide +kernel
def instr_927_external_expected_0 : List (String × String) :=
  [("body:4", "West Pakistan Board of Revenue Act, 1957"), ("body:4", "Legal Practitioners Act, 1879"), ("body:50", "Punjab Land Revenue Act, 1887"), ("body:50", "Bombay Land Revenue Code, 1879"), ("body:50", "Sind Land Revenue Code, 1879"), ("body:72", "West Pakistan General Clauses Act, 1956"), ("body:137", "West Pakistan Land Reforms Regulation, 1959"), ("body:173", "Colonization of Government Lands (Punjab) Act, 1912"), ("body:175", "Punjab Land Revenue Act, 1887"), ("body:178", "Companies Act, 1913"), ("body:184", "Bombay Land Revenue Code, 1879"), ("body:184", "Sind Land Revenue Code, 1879"), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912"), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912"), ("sch1:partONE/1", "Punjab Riverain Boundaries Act, 1899"), ("sch1:partONE/2", "Punjab Lands Revenue (Amendment) Act, 1912"), ("sch1:partONE/3", "Punjab Land-Revenue (Amendment) Act, 1928"), ("sch1:partONE/4", "Punjab Land-Revenue (Amendment) Act, 1929"), ("sch1:partONE/5", "Punjab Land-Revenue (Amendment) Act, 1934"), ("sch1:partONE/6", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1935"), ("sch1:partONE/7", "Punjab Land-Revenue (Amendment) Act, 1950"), ("sch1:partONE/8", "Punjab Land-Revenue (Second Amendment) Act, 1950"), ("sch1:partONE/9", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1954"), ("sch1:partONE/10", "Punjab Land-Revenue (Amendment) Act, 1955"), ("sch1:partONE/11", "Punjab Land-Revenue (Amendment) Act 1955"), ("sch1:partONE/12", "West Pakistan (Punjab Land-Revenue Act) (Amendment) Act, 1956"), ("sch1:partONE/13", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1959"), ("sch1:partONE/14", "West Pakistan Determination of Land-Revenue and Water-Rate Ordinance, 1959"), ("sch1:partONE/15", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962"), ("sch1:partONE/16", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962"), ("sch1:partONE/17", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1963"), ("sch1:partTWO/1", "Sind Revenue Jurisdiction Act, 1876"), ("sch1:partTWO/2", "Bombay Land-Revenue Code, 1879"), ("sch1:partTWO/3", "Sind Land Revenue Code, 1879"), ("sch1:partTWO/4", "Sind Village Officers Act, 1881")]
theorem instr_927_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_927_externalRefs_0, []⟩ = instr_927_external_expected_0 := by decide +kernel
def instr_927_external_expected_1 : List (String × String) :=
  [("sch1:partTWO/5", "Punjab Land-Revenue Act, 1887"), ("sch1:partTWO/6", "Punjab Land-Revenue Act, 1887"), ("sch1:partTWO/7", "Punjab Land-Revenue Act, 1887")]
theorem instr_927_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_927_externalRefs_1, []⟩ = instr_927_external_expected_1 := by decide +kernel
theorem instr_927_external : externalFaults statuteIndex instr_927 = instr_927_external_expected_0 ++ (instr_927_external_expected_1) :=
  ((splitExternal statuteIndex instr_927 instr_927_externalRefs_0 (instr_927_externalRefs_1) rfl).trans
    (appEq instr_927_external_0 instr_927_external_1))
theorem instr_927_defrefs : defRefFaults instr_927 = [] := by decide +kernel

-- ORD-XXXI-1960: West Pakistan Maintenance of Public Order Ordinance, 1960
def instr_928_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Code", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "cl:(b)", "ss:(4)", "cl:(a)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)"] }]
def instr_928_defs : List String :=
  ["Code", "Government"]
def instr_928_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:17", "7", 6), ("body:20A", "5", 4), ("body:20A", "5", 4), ("body:20A", "3", 2), ("body:20A", "6", 5), ("body:20A", "7", 6), ("body:20A", "3", 2), ("body:26", "3", 2)]
def instr_928_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:3", "Hoarding and Black-market Act, 1948", 962), ("body:3", "Sea Customs Act, 1878", 962), ("body:3", "Land Customs Act, 1924", 962), ("body:17", "Sea Customs Act, 1878", 962), ("body:20", "ACT-IX-1890", 762), ("body:20", "ACT-XIII-1885", 856), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Bahawalpur State Public Security Act, 1944", 962), ("body:28", "North-West Frontier Province Public Safety Act, 1948", 962), ("body:28", "Punjab Public Safety Act, 1949", 962), ("body:28", "Khairpur Pubic Order and Detention Khairpur Act, 1954", 962), ("body:28", "Sind State Prisoners Regulation, 1827", 962)]
def instr_928_defRefs : List (String × String × Nat) :=
  []
def instr_928 : Instr :=
  { code := "ORD-XXXI-1960",
    title := "West Pakistan Maintenance of Public Order Ordinance, 1960",
    year := 1960,
    sections := instr_928_sections,
    defs := instr_928_defs,
    internalRefs := instr_928_internalRefs,
    externalRefs := instr_928_externalRefs,
    defRefs := instr_928_defRefs }
theorem instr_928_internal : internalFaults instr_928 = [] := by decide +kernel
theorem instr_928_omitted : omittedRefFaults instr_928 = [] := by decide +kernel
theorem instr_928_external : externalFaults statuteIndex instr_928 = [("body:3", "Hoarding and Black-market Act, 1948"), ("body:3", "Sea Customs Act, 1878"), ("body:3", "Land Customs Act, 1924"), ("body:17", "Sea Customs Act, 1878"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Bahawalpur State Public Security Act, 1944"), ("body:28", "North-West Frontier Province Public Safety Act, 1948"), ("body:28", "Punjab Public Safety Act, 1949"), ("body:28", "Khairpur Pubic Order and Detention Khairpur Act, 1954"), ("body:28", "Sind State Prisoners Regulation, 1827")] := by decide +kernel
theorem instr_928_defrefs : defRefFaults instr_928 = [] := by decide +kernel

-- ORD-XXXII-1958: West Pakistan Maternity Benefit Ordinance, 1958
def instr_929_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "def:child", "def:Director of Labour Welfare", "def:employer", "def:Establishment", "def:Government", "def:Inspector of Factories", "def:maternity benefit", "def:medical practitioner", "def:still-born child"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "ss:(2)"] }]
def instr_929_defs : List String :=
  ["child", "Director of Labour Welfare", "employer", "Establishment", "Government", "Inspector of Factories", "maternity benefit", "medical practitioner", "still-born child"]
def instr_929_internalRefs : List (String × String × Nat) :=
  [("body:5", "6", 5), ("body:6", "4", 3), ("body:6", "5", 4), ("body:8", "5", 4), ("body:13", "5", 4), ("body:13", "7", 6), ("body:13", "10", 9), ("body:13", "11", 10)]
def instr_929_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-IV-1936", 678), ("body:2", "ACT-XXV-1934", 240), ("body:13", "ACT-XXV-1934", 240), ("body:15", "Sind Maternity Benefit Act, 1929", 962), ("body:15", "Bombay Maternity Benefit Act, 1929", 962), ("body:15", "Punjab Maternity Benefit Act, 1943", 962)]
def instr_929_defRefs : List (String × String × Nat) :=
  []
def instr_929 : Instr :=
  { code := "ORD-XXXII-1958",
    title := "West Pakistan Maternity Benefit Ordinance, 1958",
    year := 1958,
    sections := instr_929_sections,
    defs := instr_929_defs,
    internalRefs := instr_929_internalRefs,
    externalRefs := instr_929_externalRefs,
    defRefs := instr_929_defRefs }
theorem instr_929_internal : internalFaults instr_929 = [] := by decide +kernel
theorem instr_929_omitted : omittedRefFaults instr_929 = [] := by decide +kernel
theorem instr_929_external : externalFaults statuteIndex instr_929 = [("body:15", "Sind Maternity Benefit Act, 1929"), ("body:15", "Bombay Maternity Benefit Act, 1929"), ("body:15", "Punjab Maternity Benefit Act, 1943")] := by decide +kernel
theorem instr_929_defrefs : defRefFaults instr_929 = [] := by decide +kernel

-- ACT-XXXII-1958: West Pakistan Motor Vehicles Taxation Act, 1958
def instr_930_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Government", "def:Licensing officer", "def:motor vehicle", "def:prescribed", "def:tax", "def:token", "def:Director", "def:Deputy Director"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["prov", "ss:(1)"] }]
def instr_930_defs : List String :=
  ["Government", "Licensing officer", "motor vehicle", "prescribed", "tax", "token", "Director", "Deputy Director"]
def instr_930_internalRefs : List (String × String × Nat) :=
  [("body:4", "17", 16), ("body:8", "4", 3), ("body:10", "8", 7), ("body:10", "9", 8), ("body:10", "8", 7), ("body:10", "9", 8), ("body:10", "11", 10), ("body:15", "3", 2), ("sch1:3", "3", 19)]
def instr_930_externalRefs : List (String × String × Nat) :=
  [("body:17", "Punjab Motor Vehicles Taxation Act, 1924", 962), ("body:17", "North-West Frontier Province Motor Vehicles Taxation Act, 1936", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962), ("body:17", "Punjab Motor Vehicles Taxation Act, 1924", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962)]
def instr_930_defRefs : List (String × String × Nat) :=
  []
def instr_930 : Instr :=
  { code := "ACT-XXXII-1958",
    title := "West Pakistan Motor Vehicles Taxation Act, 1958",
    year := 1958,
    sections := instr_930_sections,
    defs := instr_930_defs,
    internalRefs := instr_930_internalRefs,
    externalRefs := instr_930_externalRefs,
    defRefs := instr_930_defRefs }
theorem instr_930_internal : internalFaults instr_930 = [] := by decide +kernel
theorem instr_930_omitted : omittedRefFaults instr_930 = [] := by decide +kernel
theorem instr_930_external : externalFaults statuteIndex instr_930 = [("body:17", "Punjab Motor Vehicles Taxation Act, 1924"), ("body:17", "North-West Frontier Province Motor Vehicles Taxation Act, 1936"), ("body:17", "Sind Motor Vehicles Tax Act, 1939"), ("body:17", "Punjab Motor Vehicles Taxation Act, 1924"), ("body:17", "Sind Motor Vehicles Tax Act, 1939"), ("body:17", "Sind Motor Vehicles Tax Act, 1939")] := by decide +kernel
theorem instr_930_defrefs : defRefFaults instr_930 = [] := by decide +kernel

-- ACT-V-1962: West Pakistan Muslim Personal Law (Shariat) Application Act, 1962
def instr_931_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] }]
def instr_931_defs : List String :=
  []
def instr_931_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:5", "4", 3), ("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4), ("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4)]
def instr_931_externalRefs : List (String × String × Nat) :=
  [("body:7", "Punjab Limitation (Custom) Act, 1920", 962), ("body:7", "Punjab Custom (Power to Contest) Act, 1920", 962), ("body:7", "Muslim Personal Law (Shariat) Application Act, 1937", 962), ("body:7", "North-West Frontier Province Muslim Personal Law (Shariat) Application Act, 1935", 962), ("body:7", "Punjab Muslim Personal Law (Shariat) Application Act, 1948", 962), ("body:7", "Muslim Personal Law (Shariat) Application (Sind Amendment) Act, 1950", 962), ("body:7", "Bahawalpur State Shariat (Muslim Personal Law) Application Act, 1951", 962), ("body:7", "Khairpur State Muslim Female Inheritance (Removal of Customs) Act, 1952", 962)]
def instr_931_defRefs : List (String × String × Nat) :=
  []
def instr_931 : Instr :=
  { code := "ACT-V-1962",
    title := "West Pakistan Muslim Personal Law (Shariat) Application Act, 1962",
    year := 1962,
    sections := instr_931_sections,
    defs := instr_931_defs,
    internalRefs := instr_931_internalRefs,
    externalRefs := instr_931_externalRefs,
    defRefs := instr_931_defRefs }
theorem instr_931_internal : internalFaults instr_931 = [] := by decide +kernel
theorem instr_931_omitted : omittedRefFaults instr_931 = [] := by decide +kernel
theorem instr_931_external : externalFaults statuteIndex instr_931 = [("body:7", "Punjab Limitation (Custom) Act, 1920"), ("body:7", "Punjab Custom (Power to Contest) Act, 1920"), ("body:7", "Muslim Personal Law (Shariat) Application Act, 1937"), ("body:7", "North-West Frontier Province Muslim Personal Law (Shariat) Application Act, 1935"), ("body:7", "Punjab Muslim Personal Law (Shariat) Application Act, 1948"), ("body:7", "Muslim Personal Law (Shariat) Application (Sind Amendment) Act, 1950"), ("body:7", "Bahawalpur State Shariat (Muslim Personal Law) Application Act, 1951"), ("body:7", "Khairpur State Muslim Female Inheritance (Removal of Customs) Act, 1952")] := by decide +kernel
theorem instr_931_defrefs : defRefFaults instr_931 = [] := by decide +kernel

-- ACT-XXXIII-1958: West Pakistan National Calamities (Prevention and Relief) Act, 1958
def instr_932_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Relief Commissioner", "def:Government", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_932_defs : List String :=
  ["Relief Commissioner", "Government", "Prescribed"]
def instr_932_internalRefs : List (String × String × Nat) :=
  [("body:2", "3A", 3), ("body:4", "3", 2), ("body:7", "3", 2)]
def instr_932_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-V-1898", 109), ("body:6", "ACT-XLV-1860", 652), ("body:6", "ACT-V-1898", 109), ("body:7", "ACT-XLV-1860", 652), ("body:12", "Punjab National Calamities (Prevention and Relief) Act, 1951", 962), ("body:12", "Khairpur National Calamities (Prevention and Relief) Act, 1954", 962), ("body:12", "West Pakistan National Calamities (Prevention and Relief) Ordinance, 1956", 962)]
def instr_932_defRefs : List (String × String × Nat) :=
  []
def instr_932 : Instr :=
  { code := "ACT-XXXIII-1958",
    title := "West Pakistan National Calamities (Prevention and Relief) Act, 1958",
    year := 1958,
    sections := instr_932_sections,
    defs := instr_932_defs,
    internalRefs := instr_932_internalRefs,
    externalRefs := instr_932_externalRefs,
    defRefs := instr_932_defRefs }
theorem instr_932_internal : internalFaults instr_932 = [] := by decide +kernel
theorem instr_932_omitted : omittedRefFaults instr_932 = [] := by decide +kernel
theorem instr_932_external : externalFaults statuteIndex instr_932 = [("body:12", "Punjab National Calamities (Prevention and Relief) Act, 1951"), ("body:12", "Khairpur National Calamities (Prevention and Relief) Act, 1954"), ("body:12", "West Pakistan National Calamities (Prevention and Relief) Ordinance, 1956")] := by decide +kernel
theorem instr_932_defrefs : defRefFaults instr_932 = [] := by decide +kernel

-- ORD-XX-1970-2: West Pakistan Private Colleges (Management and Control) Ordinance, 1970
def instr_933_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:affiliated to a University", "def:Board", "def:Chairman", "def:competent authority", "def:Governing Body", "def:Government", "def:Private college or college", "def:Member", "def:prescribed", "def:Parent Body", "def:Principal", "def:registered benefactor", "def:Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_933_defs : List String :=
  ["affiliated to a University", "Board", "Chairman", "competent authority", "Governing Body", "Government", "Private college or college", "Member", "prescribed", "Parent Body", "Principal", "registered benefactor", "Teacher"]
def instr_933_internalRefs : List (String × String × Nat) :=
  [("body:4", "10", 9), ("body:6", "4", 3), ("body:14", "9", 8), ("body:18", "4", 3), ("body:18", "8", 7), ("body:18", "9", 8), ("body:18", "19", 18), ("body:19", "18", 17)]
def instr_933_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Educational and Training Institutions Ordinance, 1960", 962), ("body:17", "ORD-XI-1960", 918)]
def instr_933_defRefs : List (String × String × Nat) :=
  []
def instr_933 : Instr :=
  { code := "ORD-XX-1970-2",
    title := "West Pakistan Private Colleges (Management and Control) Ordinance, 1970",
    year := 1970,
    sections := instr_933_sections,
    defs := instr_933_defs,
    internalRefs := instr_933_internalRefs,
    externalRefs := instr_933_externalRefs,
    defRefs := instr_933_defRefs }
theorem instr_933_internal : internalFaults instr_933 = [] := by decide +kernel
theorem instr_933_omitted : omittedRefFaults instr_933 = [] := by decide +kernel
theorem instr_933_external : externalFaults statuteIndex instr_933 = [("body:2", "West Pakistan Educational and Training Institutions Ordinance, 1960")] := by decide +kernel
theorem instr_933_defrefs : defRefFaults instr_933 = [] := by decide +kernel

-- ORD-II-1960: West Pakistan Prohibition of Opium Smoking Ordinance, 1960
def instr_934_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Collector", "def:excise officer", "def:Government", "def:opium", "def:place"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_934_defs : List String :=
  ["Collector", "excise officer", "Government", "opium", "place"]
def instr_934_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:9", "4", 3), ("body:9", "5", 4), ("body:9", "6", 5), ("body:10", "4", 3), ("body:10", "5", 4), ("body:10", "6", 5), ("body:10", "9", 8), ("body:10", "9", 8)]
def instr_934_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1898", 109), ("body:12", "ACT-V-1898", 109)]
def instr_934_defRefs : List (String × String × Nat) :=
  []
def instr_934 : Instr :=
  { code := "ORD-II-1960",
    title := "West Pakistan Prohibition of Opium Smoking Ordinance, 1960",
    year := 1960,
    sections := instr_934_sections,
    defs := instr_934_defs,
    internalRefs := instr_934_internalRefs,
    externalRefs := instr_934_externalRefs,
    defRefs := instr_934_defRefs }
theorem instr_934_internal : internalFaults instr_934 = [] := by decide +kernel
theorem instr_934_omitted : omittedRefFaults instr_934 = [] := by decide +kernel
theorem instr_934_external : externalFaults statuteIndex instr_934 = [] := by decide +kernel
theorem instr_934_defrefs : defRefFaults instr_934 = [] := by decide +kernel

-- ACT-I-2019: West Pakistan Prohibition of Smoking in Cinema Houses (Repeal)Act, 2019
def instr_935_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_935_defs : List String :=
  []
def instr_935_internalRefs : List (String × String × Nat) :=
  []
def instr_935_externalRefs : List (String × String × Nat) :=
  []
def instr_935_defRefs : List (String × String × Nat) :=
  []
def instr_935 : Instr :=
  { code := "ACT-I-2019",
    title := "West Pakistan Prohibition of Smoking in Cinema Houses (Repeal)Act, 2019",
    year := 2019,
    sections := instr_935_sections,
    defs := instr_935_defs,
    internalRefs := instr_935_internalRefs,
    externalRefs := instr_935_externalRefs,
    defRefs := instr_935_defRefs }
theorem instr_935_internal : internalFaults instr_935 = [] := by decide +kernel
theorem instr_935_omitted : omittedRefFaults instr_935 = [] := by decide +kernel
theorem instr_935_external : externalFaults statuteIndex instr_935 = [] := by decide +kernel
theorem instr_935_defrefs : defRefFaults instr_935 = [] := by decide +kernel

-- ACT-XIX-1964: West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964
def instr_936_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "cl:(g)", "def:Board of Revenue", "def:Collector", "def:Commissioner", "def:Government", "def:land", "def:mortgagee", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] }]
def instr_936_defs : List String :=
  ["Board of Revenue", "Collector", "Commissioner", "Government", "land", "mortgagee", "prescribed"]
def instr_936_internalRefs : List (String × String × Nat) :=
  [("body:7", "5", 4), ("body:7", "6", 5), ("body:13", "12", 11), ("body:16", "14", 13)]
def instr_936_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:16", "ACT-IX-1908", 431), ("body:18", "ACT-V-1908", 108), ("body:19", "ACT-V-1908", 108), ("body:20", "ACT-V-1908", 108), ("body:20", "ACT-V-1908", 108), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913", 962), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913", 962), ("body:24", "North-West Frontier Province Redemption of Mortgages Act, 1935", 962), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938", 962), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938", 962), ("body:24", "North-West Frontier Province Restitution of Mortgaged Lands Act, 1950", 962)]
def instr_936_defRefs : List (String × String × Nat) :=
  []
def instr_936 : Instr :=
  { code := "ACT-XIX-1964",
    title := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964",
    year := 1964,
    sections := instr_936_sections,
    defs := instr_936_defs,
    internalRefs := instr_936_internalRefs,
    externalRefs := instr_936_externalRefs,
    defRefs := instr_936_defRefs }
theorem instr_936_internal : internalFaults instr_936 = [] := by decide +kernel
theorem instr_936_omitted : omittedRefFaults instr_936 = [] := by decide +kernel
theorem instr_936_external : externalFaults statuteIndex instr_936 = [("body:2", "West Pakistan Board of Revenue Act, 1957"), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913"), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913"), ("body:24", "North-West Frontier Province Redemption of Mortgages Act, 1935"), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938"), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938"), ("body:24", "North-West Frontier Province Restitution of Mortgaged Lands Act, 1950")] := by decide +kernel
theorem instr_936_defrefs : defRefFaults instr_936 = [] := by decide +kernel

-- ORD-XI-1962: West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962
def instr_937_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "def:Department", "def:Director", "def:Government", "def:prescribed", "def:Registering Authority", "def:unrecognized private educational institution"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partA/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch1", label := "partB", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partB/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)"] }]
def instr_937_defs : List String :=
  ["Department", "Director", "Government", "prescribed", "Registering Authority", "unrecognized private educational institution"]
def instr_937_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "7", 6), ("body:6", "4", 3), ("body:6", "5", 4)]
def instr_937_externalRefs : List (String × String × Nat) :=
  [("body:11", "Punjab Education (Control of Unrecognized Private Institution) Act, 1953", 962), ("body:11", "Registration of Private Schools (Federal Capital) Ordinance, 1958", 962)]
def instr_937_defRefs : List (String × String × Nat) :=
  []
def instr_937 : Instr :=
  { code := "ORD-XI-1962",
    title := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962",
    year := 1962,
    sections := instr_937_sections,
    defs := instr_937_defs,
    internalRefs := instr_937_internalRefs,
    externalRefs := instr_937_externalRefs,
    defRefs := instr_937_defRefs }
theorem instr_937_internal : internalFaults instr_937 = [] := by decide +kernel
theorem instr_937_omitted : omittedRefFaults instr_937 = [] := by decide +kernel
theorem instr_937_external : externalFaults statuteIndex instr_937 = [("body:11", "Punjab Education (Control of Unrecognized Private Institution) Act, 1953"), ("body:11", "Registration of Private Schools (Federal Capital) Ordinance, 1958")] := by decide +kernel
theorem instr_937_defrefs : defRefFaults instr_937 = [] := by decide +kernel

-- ORD-XV-1960: West Pakistan Relief of Indebtedness Ordinance, 1960
def instr_938_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "cl:(d)", "def:Civil Court", "def:debt", "def:debtor", "def:interest"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_938_defs : List String :=
  ["Civil Court", "debt", "debtor", "interest"]
def instr_938_internalRefs : List (String × String × Nat) :=
  [("body:9", "7", 6), ("body:9", "8", 7), ("body:13", "4", 3)]
def instr_938_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1920", 737), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:6", "ACT-V-1908", 108), ("body:6", "ACT-V-1908", 108), ("body:7", "ACT-V-1908", 108), ("body:8", "ACT-V-1908", 108)]
def instr_938_defRefs : List (String × String × Nat) :=
  []
def instr_938 : Instr :=
  { code := "ORD-XV-1960",
    title := "West Pakistan Relief of Indebtedness Ordinance, 1960",
    year := 1960,
    sections := instr_938_sections,
    defs := instr_938_defs,
    internalRefs := instr_938_internalRefs,
    externalRefs := instr_938_externalRefs,
    defRefs := instr_938_defRefs }
theorem instr_938_internal : internalFaults instr_938 = [] := by decide +kernel
theorem instr_938_omitted : omittedRefFaults instr_938 = [] := by decide +kernel
theorem instr_938_external : externalFaults statuteIndex instr_938 = [("body:2", "Companies Act, 1913")] := by decide +kernel
theorem instr_938_defrefs : defRefFaults instr_938 = [] := by decide +kernel

-- ORD-XIII-1970: West Pakistan Requisitioning of Stage Carriages (Temporary) Ordinance, 1970
def instr_939_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_939_defs : List String :=
  []
def instr_939_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "3", 2), ("body:9", "3", 2), ("body:9", "8", 7), ("body:10", "3", 2), ("body:12", "3", 2)]
def instr_939_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 738), ("body:7", "ORD-XIX-1965", 738)]
def instr_939_defRefs : List (String × String × Nat) :=
  []
def instr_939 : Instr :=
  { code := "ORD-XIII-1970",
    title := "West Pakistan Requisitioning of Stage Carriages (Temporary) Ordinance, 1970",
    year := 1970,
    sections := instr_939_sections,
    defs := instr_939_defs,
    internalRefs := instr_939_internalRefs,
    externalRefs := instr_939_externalRefs,
    defRefs := instr_939_defRefs }
theorem instr_939_internal : internalFaults instr_939 = [] := by decide +kernel
theorem instr_939_omitted : omittedRefFaults instr_939 = [] := by decide +kernel
theorem instr_939_external : externalFaults statuteIndex instr_939 = [] := by decide +kernel
theorem instr_939_defrefs : defRefFaults instr_939 = [] := by decide +kernel

-- ACT-XXX-1958: West Pakistan Requistioned Land (Continuance) Act, 1958
def instr_940_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "def:Government", "def:Requisitioned land", "def:State"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "expl", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_940_defs : List String :=
  ["Government", "Requisitioned land", "State"]
def instr_940_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:7", "3", 2), ("body:7", "6", 5)]
def instr_940_externalRefs : List (String × String × Nat) :=
  [("body:2", "Defence of India Act, 1939", 962), ("body:3", "Defence of India Act, 1939", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1946", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Act, 1947", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1955", 962), ("body:3", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957", 962), ("body:6", "Defence of India Act, 1939", 962), ("body:6", "ACT-I-1894", 409), ("body:7", "ACT-XLV-1860", 652), ("body:10", "West Pakistan Requisitioned Land (Continuance) Ordinance, 1958", 962), ("body:10", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957", 962)]
def instr_940_defRefs : List (String × String × Nat) :=
  []
def instr_940 : Instr :=
  { code := "ACT-XXX-1958",
    title := "West Pakistan Requistioned Land (Continuance) Act, 1958",
    year := 1958,
    sections := instr_940_sections,
    defs := instr_940_defs,
    internalRefs := instr_940_internalRefs,
    externalRefs := instr_940_externalRefs,
    defRefs := instr_940_defRefs }
theorem instr_940_internal : internalFaults instr_940 = [] := by decide +kernel
theorem instr_940_omitted : omittedRefFaults instr_940 = [] := by decide +kernel
theorem instr_940_external : externalFaults statuteIndex instr_940 = [("body:2", "Defence of India Act, 1939"), ("body:3", "Defence of India Act, 1939"), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1946"), ("body:3", "Requisitioned Land (Continuance of Powers) Act, 1947"), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1955"), ("body:3", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957"), ("body:6", "Defence of India Act, 1939"), ("body:10", "West Pakistan Requisitioned Land (Continuance) Ordinance, 1958"), ("body:10", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957")] := by decide +kernel
theorem instr_940_defrefs : defRefFaults instr_940 = [] := by decide +kernel

-- ORD-LVIII-1959: West Pakistan Rice (Restrictions on Cultivation) Ordinance, 1959
def instr_941_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "def:Board of Revenue", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_941_defs : List String :=
  ["Board of Revenue", "Government"]
def instr_941_internalRefs : List (String × String × Nat) :=
  []
def instr_941_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:3", "ACT-XVII-1967", 926)]
def instr_941_defRefs : List (String × String × Nat) :=
  []
def instr_941 : Instr :=
  { code := "ORD-LVIII-1959",
    title := "West Pakistan Rice (Restrictions on Cultivation) Ordinance, 1959",
    year := 1959,
    sections := instr_941_sections,
    defs := instr_941_defs,
    internalRefs := instr_941_internalRefs,
    externalRefs := instr_941_externalRefs,
    defRefs := instr_941_defRefs }
theorem instr_941_internal : internalFaults instr_941 = [] := by decide +kernel
theorem instr_941_omitted : omittedRefFaults instr_941 = [] := by decide +kernel
theorem instr_941_external : externalFaults statuteIndex instr_941 = [("body:2", "West Pakistan Board of Revenue Act, 1957")] := by decide +kernel
theorem instr_941_defrefs : defRefFaults instr_941 = [] := by decide +kernel

-- PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969: West Pakistan Shops and Establishments Ordinance, 1969
def instr_942_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "def:adult", "def:apprentice", "def:child", "def:closed", "def:commercial establishment", "def:day", "def:employee", "def:employer", "def:employer's family", "def:establishment", "def:factory", "def:form", "def:Government", "def:industrial establishment", "def:permanent employee", "def:prescribed", "def:residential hotel", "def:eating house", "def:retail trade", "def:shop", "def:temporary employee", "def:wages", "def:week", "def:young person"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/3", omitted := false, subs := [] }]
def instr_942_defs : List String :=
  ["adult", "apprentice", "child", "closed", "commercial establishment", "day", "employee", "employer", "employer's family", "establishment", "factory", "form", "Government", "industrial establishment", "permanent employee", "prescribed", "residential hotel", "eating house", "retail trade", "shop", "temporary employee", "wages", "week", "young person"]
def instr_942_internalRefs : List (String × String × Nat) :=
  [("body:5", "6", 5), ("body:5", "7", 6), ("body:6", "14", 13), ("body:6", "15", 14), ("body:6", "16", 15), ("body:9", "8", 7), ("body:10", "7", 6), ("body:12", "11", 10), ("body:13", "12", 11), ("body:13", "12", 11), ("body:13", "12", 11), ("body:13", "12", 11), ("body:14", "15", 14), ("body:14", "16", 15), ("body:17", "14", 13), ("body:17", "15", 14), ("body:17", "16", 15), ("body:17", "14", 13), ("body:18", "14", 13), ("body:18", "15", 14), ("body:18", "16", 15), ("body:18", "17", 16), ("body:18", "14", 13), ("body:18", "15", 14), ("body:18", "16", 15), ("body:18", "17", 16), ("body:26", "25", 24), ("body:27", "6", 5), ("body:27", "7", 6), ("body:27", "19", 18), ("body:27", "20", 19)]
def instr_942_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819), ("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-IV-1936", 678), ("body:12", "ACT-V-1908", 108), ("body:12", "ACT-V-1898", 109), ("body:18", "ORD-VI-1968", 336), ("body:25", "ACT-XLV-1860", 652), ("body:34", "Sindh Shops and Establishments Act, 1940", 962), ("body:34", "Punjab Trade Employees Act, 1940", 962), ("body:34", "North-West Frontier Trade Employees Act, 1947", 962), ("body:34", "Weekly Holidays Act, 1942", 962), ("sch1:8", "West Pakistan Shops and Establishment Ordinance, 1969", 962), ("sch1:partV", "West Pakistan Shops and Establishment Ordinance, 1969", 962)]
def instr_942_defRefs : List (String × String × Nat) :=
  []
def instr_942 : Instr :=
  { code := "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969",
    title := "West Pakistan Shops and Establishments Ordinance, 1969",
    year := 1969,
    sections := instr_942_sections,
    defs := instr_942_defs,
    internalRefs := instr_942_internalRefs,
    externalRefs := instr_942_externalRefs,
    defRefs := instr_942_defRefs }
theorem instr_942_internal : internalFaults instr_942 = [] := by decide +kernel
theorem instr_942_omitted : omittedRefFaults instr_942 = [] := by decide +kernel
theorem instr_942_external : externalFaults statuteIndex instr_942 = [("body:34", "Sindh Shops and Establishments Act, 1940"), ("body:34", "Punjab Trade Employees Act, 1940"), ("body:34", "North-West Frontier Trade Employees Act, 1947"), ("body:34", "Weekly Holidays Act, 1942"), ("sch1:8", "West Pakistan Shops and Establishment Ordinance, 1969"), ("sch1:partV", "West Pakistan Shops and Establishment Ordinance, 1969")] := by decide +kernel
theorem instr_942_defrefs : defRefFaults instr_942 = [] := by decide +kernel

-- ACT-III-1972: West Pakistan Small Industries Corporation (Dissolution) Act, 1972
def instr_943_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:appointed day", "def:Corporation", "def:Provinces"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_943_defs : List String :=
  ["appointed day", "Corporation", "Provinces"]
def instr_943_internalRefs : List (String × String × Nat) :=
  []
def instr_943_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Small Industries Corporation Ordinance, 1965", 962), ("body:2", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:3", "West Pakistan Small Industries Corporation Ordinance, 1965", 962), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:4", "Industries Corporation Ordinance, 1965", 962), ("body:4", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971", 962), ("body:7", "West Pakistan Small Industries Corporation (Dissolution) Ordinance, 1972", 962)]
def instr_943_defRefs : List (String × String × Nat) :=
  []
def instr_943 : Instr :=
  { code := "ACT-III-1972",
    title := "West Pakistan Small Industries Corporation (Dissolution) Act, 1972",
    year := 1972,
    sections := instr_943_sections,
    defs := instr_943_defs,
    internalRefs := instr_943_internalRefs,
    externalRefs := instr_943_externalRefs,
    defRefs := instr_943_defRefs }
theorem instr_943_internal : internalFaults instr_943 = [] := by decide +kernel
theorem instr_943_omitted : omittedRefFaults instr_943 = [] := by decide +kernel
theorem instr_943_external : externalFaults statuteIndex instr_943 = [("body:2", "West Pakistan Small Industries Corporation Ordinance, 1965"), ("body:2", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:3", "West Pakistan Small Industries Corporation Ordinance, 1965"), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:4", "Industries Corporation Ordinance, 1965"), ("body:4", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971"), ("body:7", "West Pakistan Small Industries Corporation (Dissolution) Ordinance, 1972")] := by decide +kernel
theorem instr_943_defrefs : defRefFaults instr_943 = [] := by decide +kernel

-- ORD-XXXIV-1959: West Pakistan Survey and Rectangulation of Lands Ordinance, 1959
def instr_944_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_944_defs : List String :=
  []
def instr_944_internalRefs : List (String × String × Nat) :=
  []
def instr_944_externalRefs : List (String × String × Nat) :=
  []
def instr_944_defRefs : List (String × String × Nat) :=
  []
def instr_944 : Instr :=
  { code := "ORD-XXXIV-1959",
    title := "West Pakistan Survey and Rectangulation of Lands Ordinance, 1959",
    year := 1959,
    sections := instr_944_sections,
    defs := instr_944_defs,
    internalRefs := instr_944_internalRefs,
    externalRefs := instr_944_externalRefs,
    defRefs := instr_944_defRefs }
theorem instr_944_internal : internalFaults instr_944 = [] := by decide +kernel
theorem instr_944_omitted : omittedRefFaults instr_944 = [] := by decide +kernel
theorem instr_944_external : externalFaults statuteIndex instr_944 = [] := by decide +kernel
theorem instr_944_defrefs : defRefFaults instr_944 = [] := by decide +kernel

-- ACT-XXXVIII-1958: West Pakistan Tobacco Vend Act, 1958
def instr_945_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Collector", "def:Commissioner", "def:dealer's licence", "def:Government", "def:manufactured tobacco", "def:prescribed", "def:tobacco", "def:urban area"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] }]
def instr_945_defs : List String :=
  ["Collector", "Commissioner", "dealer's licence", "Government", "manufactured tobacco", "prescribed", "tobacco", "urban area"]
def instr_945_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:5", "3", 2), ("body:6", "5", 4), ("body:12", "8", 7), ("body:12", "11", 10)]
def instr_945_externalRefs : List (String × String × Nat) :=
  [("body:13", "Bombay (District) Tobacco Act, 1933", 962), ("body:13", "Bombay (District) Tobacco Act, 1933", 962), ("body:13", "Punjab Tobacco Vend Fees Act, 1934", 962), ("body:13", "North-West Frontier Province Tobacco Vend Fees Act, 1938", 962), ("body:13", "Punjab Tobacco Vend Fees Act, 1934", 962), ("body:13", "Baluchistan Tobacco Vend Fees Regulation, 1942", 962), ("body:13", "PunjabTobacco Vend Fees Act, 1934", 962)]
def instr_945_defRefs : List (String × String × Nat) :=
  []
def instr_945 : Instr :=
  { code := "ACT-XXXVIII-1958",
    title := "West Pakistan Tobacco Vend Act, 1958",
    year := 1958,
    sections := instr_945_sections,
    defs := instr_945_defs,
    internalRefs := instr_945_internalRefs,
    externalRefs := instr_945_externalRefs,
    defRefs := instr_945_defRefs }
theorem instr_945_internal : internalFaults instr_945 = [] := by decide +kernel
theorem instr_945_omitted : omittedRefFaults instr_945 = [] := by decide +kernel
theorem instr_945_external : externalFaults statuteIndex instr_945 = [("body:13", "Bombay (District) Tobacco Act, 1933"), ("body:13", "Bombay (District) Tobacco Act, 1933"), ("body:13", "Punjab Tobacco Vend Fees Act, 1934"), ("body:13", "North-West Frontier Province Tobacco Vend Fees Act, 1938"), ("body:13", "Punjab Tobacco Vend Fees Act, 1934"), ("body:13", "Baluchistan Tobacco Vend Fees Regulation, 1942"), ("body:13", "PunjabTobacco Vend Fees Act, 1934")] := by decide +kernel
theorem instr_945_defrefs : defRefFaults instr_945 = [] := by decide +kernel

-- ORD-VIII-1962: West Pakistan Tolls on Roads and Bridges Ordinance, 1962
def instr_946_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Government", "def:toll"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_946_defs : List String :=
  ["Government", "toll"]
def instr_946_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:10", "7", 6), ("body:12", "7", 6), ("body:17", "8", 7), ("body:17", "9", 8)]
def instr_946_externalRefs : List (String × String × Nat) :=
  [("body:20", "Tolls on Roads and Bridges Act, 1875", 962)]
def instr_946_defRefs : List (String × String × Nat) :=
  []
def instr_946 : Instr :=
  { code := "ORD-VIII-1962",
    title := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962",
    year := 1962,
    sections := instr_946_sections,
    defs := instr_946_defs,
    internalRefs := instr_946_internalRefs,
    externalRefs := instr_946_externalRefs,
    defRefs := instr_946_defRefs }
theorem instr_946_internal : internalFaults instr_946 = [] := by decide +kernel
theorem instr_946_omitted : omittedRefFaults instr_946 = [] := by decide +kernel
theorem instr_946_external : externalFaults statuteIndex instr_946 = [("body:20", "Tolls on Roads and Bridges Act, 1875")] := by decide +kernel
theorem instr_946_defrefs : defRefFaults instr_946 = [] := by decide +kernel

-- ORD-XXII-1959: West Pakistan Undesirable Companies Ordinance, 1959
def instr_947_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "def:registrar", "def:specified purpose", "def:undesirable company"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_947_defs : List String :=
  ["registrar", "specified purpose", "undesirable company"]
def instr_947_internalRefs : List (String × String × Nat) :=
  [("body:5", "7", 6), ("body:7", "6", 5), ("body:9", "4", 3), ("body:9", "4", 3)]
def instr_947_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Insurance Act, 1938", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:7", "Companies Act, 1913", 962), ("body:8", "Companies Act, 1913", 962), ("body:10", "ACT-V-1898", 109)]
def instr_947_defRefs : List (String × String × Nat) :=
  []
def instr_947 : Instr :=
  { code := "ORD-XXII-1959",
    title := "West Pakistan Undesirable Companies Ordinance, 1959",
    year := 1959,
    sections := instr_947_sections,
    defs := instr_947_defs,
    internalRefs := instr_947_internalRefs,
    externalRefs := instr_947_externalRefs,
    defRefs := instr_947_defRefs }
theorem instr_947_internal : internalFaults instr_947 = [] := by decide +kernel
theorem instr_947_omitted : omittedRefFaults instr_947 = [] := by decide +kernel
theorem instr_947_external : externalFaults statuteIndex instr_947 = [("body:2", "Companies Act, 1913"), ("body:2", "Insurance Act, 1938"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:3", "Companies Act, 1913"), ("body:3", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:7", "Companies Act, 1913"), ("body:8", "Companies Act, 1913")] := by decide +kernel
theorem instr_947_defrefs : defRefFaults instr_947 = [] := by decide +kernel

-- ACT-V-1958: West Pakistan Urban Immovable Property Tax Act, 1958
def instr_948_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:assessing authority", "def:Collector", "def:Commissioner", "def:Government", "def:member of the family of the owner", "def:owner", "def:prescribed", "def:rating area", "def:tax", "def:urban area"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(1)", "ss:(2)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_948_defs : List String :=
  ["assessing authority", "Collector", "Commissioner", "Government", "member of the family of the owner", "owner", "prescribed", "rating area", "tax", "urban area"]
def instr_948_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:10", "8", 7), ("body:10", "9", 8), ("body:10", "7", 6), ("body:16", "3", 2), ("body:16", "3", 2)]
def instr_948_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Rehabilitation and Compensation) Act, 1958", 962), ("body:21", "ACT-XLV-1860", 652), ("body:24", "Punjab Urban Immovable Property Tax Act, 1940", 962), ("body:24", "Sind Urban Immovable Property Tax Act, 1948", 962), ("body:24", "Sind Urban Immovable Property Tax Act, 1948", 962), ("body:24", "North-West Frontier Province Urban Immovable Property Tax Act, 1948", 962)]
def instr_948_defRefs : List (String × String × Nat) :=
  []
def instr_948 : Instr :=
  { code := "ACT-V-1958",
    title := "West Pakistan Urban Immovable Property Tax Act, 1958",
    year := 1958,
    sections := instr_948_sections,
    defs := instr_948_defs,
    internalRefs := instr_948_internalRefs,
    externalRefs := instr_948_externalRefs,
    defRefs := instr_948_defRefs }
theorem instr_948_internal : internalFaults instr_948 = [] := by decide +kernel
theorem instr_948_omitted : omittedRefFaults instr_948 = [] := by decide +kernel
theorem instr_948_external : externalFaults statuteIndex instr_948 = [("body:2", "Displaced Persons (Rehabilitation and Compensation) Act, 1958"), ("body:24", "Punjab Urban Immovable Property Tax Act, 1940"), ("body:24", "Sind Urban Immovable Property Tax Act, 1948"), ("body:24", "Sind Urban Immovable Property Tax Act, 1948"), ("body:24", "North-West Frontier Province Urban Immovable Property Tax Act, 1948")] := by decide +kernel
theorem instr_948_defrefs : defRefFaults instr_948 = [] := by decide +kernel

-- ORD-XVIII-1959: West Pakistan Usurious Loans Ordinance, 1959
def instr_949_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "def:interest", "def:loan"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "expl", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_949_defs : List String :=
  ["interest", "loan"]
def instr_949_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2)]
def instr_949_externalRefs : List (String × String × Nat) :=
  [("body:4", "Usury Laws Repeal Act, 1855", 962), ("body:4", "ACT-XXXIII-1956", 833), ("body:4", "Companies Act, 1913", 962), ("body:4", "ACT-IV-1882", 875)]
def instr_949_defRefs : List (String × String × Nat) :=
  []
def instr_949 : Instr :=
  { code := "ORD-XVIII-1959",
    title := "West Pakistan Usurious Loans Ordinance, 1959",
    year := 1959,
    sections := instr_949_sections,
    defs := instr_949_defs,
    internalRefs := instr_949_internalRefs,
    externalRefs := instr_949_externalRefs,
    defRefs := instr_949_defRefs }
theorem instr_949_internal : internalFaults instr_949 = [] := by decide +kernel
theorem instr_949_omitted : omittedRefFaults instr_949 = [] := by decide +kernel
theorem instr_949_external : externalFaults statuteIndex instr_949 = [("body:4", "Usury Laws Repeal Act, 1855"), ("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_949_defrefs : defRefFaults instr_949 = [] := by decide +kernel

-- ORD-XXVII-1958: West Pakistan Vaccination Ordinance, 1958
def instr_950_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:child", "def:Government", "def:guardian", "def:parent", "def:prescribed", "def:Smallpox Eradication Officer", "def:Superintendent of Vaccination", "def:unprotected person", "def:vaccination", "def:vaccinator"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "9B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_950_defs : List String :=
  ["child", "Government", "guardian", "parent", "prescribed", "Smallpox Eradication Officer", "Superintendent of Vaccination", "unprotected person", "vaccination", "vaccinator"]
def instr_950_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:6", "5", 4), ("body:8", "4", 3), ("body:8", "4", 3), ("body:9B", "9", 8), ("body:13", "12", 13)]
def instr_950_externalRefs : List (String × String × Nat) :=
  [("body:9A", "West Pakistan Vaccination (Amendment) Ordinance, 1969", 962), ("body:16", "ACT-XIII-1880", 889), ("body:16", "Sind Vaccination Act, 1892", 962), ("body:16", "Bombay District Vaccination Act, 1892", 962), ("body:16", "North-West Frontier Province Vaccination Law (Amendment) Act, 1947", 962)]
def instr_950_defRefs : List (String × String × Nat) :=
  []
def instr_950 : Instr :=
  { code := "ORD-XXVII-1958",
    title := "West Pakistan Vaccination Ordinance, 1958",
    year := 1958,
    sections := instr_950_sections,
    defs := instr_950_defs,
    internalRefs := instr_950_internalRefs,
    externalRefs := instr_950_externalRefs,
    defRefs := instr_950_defRefs }
theorem instr_950_internal : internalFaults instr_950 = [] := by decide +kernel
theorem instr_950_omitted : omittedRefFaults instr_950 = [] := by decide +kernel
theorem instr_950_external : externalFaults statuteIndex instr_950 = [("body:9A", "West Pakistan Vaccination (Amendment) Ordinance, 1969"), ("body:16", "Sind Vaccination Act, 1892"), ("body:16", "Bombay District Vaccination Act, 1892"), ("body:16", "North-West Frontier Province Vaccination Law (Amendment) Act, 1947")] := by decide +kernel
theorem instr_950_defrefs : defRefFaults instr_950 = [] := by decide +kernel

-- ORD-XX-1958: West Pakistan Vagrancy Ordinance, 1958
def instr_951_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(h)", "def:child", "def:Controller", "def:Government", "def:prescribed", "def:public place", "def:vagrant", "def:welfare home"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "cl:(f)", "prov", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_951_defs : List String :=
  ["child", "Controller", "Government", "prescribed", "public place", "vagrant", "welfare home"]
def instr_951_internalRefs : List (String × String × Nat) :=
  [("body:12", "9", 8), ("body:16", "9", 8), ("body:25", "2", 1)]
def instr_951_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 109), ("body:22", "ACT-XLV-1860", 652), ("body:26", "Sind Vagrancy Act, 1947", 962)]
def instr_951_defRefs : List (String × String × Nat) :=
  []
def instr_951 : Instr :=
  { code := "ORD-XX-1958",
    title := "West Pakistan Vagrancy Ordinance, 1958",
    year := 1958,
    sections := instr_951_sections,
    defs := instr_951_defs,
    internalRefs := instr_951_internalRefs,
    externalRefs := instr_951_externalRefs,
    defRefs := instr_951_defRefs }
theorem instr_951_internal : internalFaults instr_951 = [] := by decide +kernel
theorem instr_951_omitted : omittedRefFaults instr_951 = [] := by decide +kernel
theorem instr_951_external : externalFaults statuteIndex instr_951 = [("body:26", "Sind Vagrancy Act, 1947")] := by decide +kernel
theorem instr_951_defrefs : defRefFaults instr_951 = [] := by decide +kernel

-- ACT-V-1913: White Phosphorous Matches Prohibition Act, 1913
def instr_952_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:white phosphorus"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_952_defs : List String :=
  ["white phosphorus"]
def instr_952_internalRefs : List (String × String × Nat) :=
  [("body:1", "6", 5)]
def instr_952_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XXV-1934", 240)]
def instr_952_defRefs : List (String × String × Nat) :=
  []
def instr_952 : Instr :=
  { code := "ACT-V-1913",
    title := "White Phosphorous Matches Prohibition Act, 1913",
    year := 1913,
    sections := instr_952_sections,
    defs := instr_952_defs,
    internalRefs := instr_952_internalRefs,
    externalRefs := instr_952_externalRefs,
    defRefs := instr_952_defRefs }
theorem instr_952_internal : internalFaults instr_952 = [] := by decide +kernel
theorem instr_952_omitted : omittedRefFaults instr_952 = [] := by decide +kernel
theorem instr_952_external : externalFaults statuteIndex instr_952 = [] := by decide +kernel
theorem instr_952_defrefs : defRefFaults instr_952 = [] := by decide +kernel

-- ACT-VIII-1912: Wild Birds and Animals Protection Act, 1912
def instr_953_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] }]
def instr_953_defs : List String :=
  []
def instr_953_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "4", 3), ("body:7", "3", 2)]
def instr_953_externalRefs : List (String × String × Nat) :=
  []
def instr_953_defRefs : List (String × String × Nat) :=
  []
def instr_953 : Instr :=
  { code := "ACT-VIII-1912",
    title := "Wild Birds and Animals Protection Act, 1912",
    year := 1912,
    sections := instr_953_sections,
    defs := instr_953_defs,
    internalRefs := instr_953_internalRefs,
    externalRefs := instr_953_externalRefs,
    defRefs := instr_953_defRefs }
theorem instr_953_internal : internalFaults instr_953 = [] := by decide +kernel
theorem instr_953_omitted : omittedRefFaults instr_953 = [] := by decide +kernel
theorem instr_953_external : externalFaults statuteIndex instr_953 = [] := by decide +kernel
theorem instr_953_defrefs : defRefFaults instr_953 = [] := by decide +kernel

end PkLaw.Gen
