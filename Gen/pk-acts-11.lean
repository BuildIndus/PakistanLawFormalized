-- shard-weight: 86701 heavy=false
-- Generated shard pk-acts-11 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VI-1886-2, ACT-VIII-1953, ACT-XII-1880, ACT-XXXIX-2025, ORD-XVI-1982, ACT-XXIV-1930, ACT-XVIII-1885, ACT-I-1894, ACT-XI-1952, ACT-XIX-1883, ACT-II-1977, ORD-XXIX-1978, ACT-VIII-1892, ORD-XIV-1979, ORD-XIV-1979-2, ORD-XII-1972, ACT-XVIII-1875, ACT-XV-1874, ACT-XII-2023, ACT-XVI-2020, ACT-XXI-1926, ACT-XXXV-1973, ACT-XII-1855, ORD-XXII-1977, ACT-III-1898, ACT-VI-2020, PO-10-1972, ACT-XVII-1927, ACT-XVIII-1965, ACT-IX-1908, ACT-XV-2017, ORD-CIII-2002, ORD-XXVII-1985, ACT-XLII-1973, ACT-IX-1914, ACT-I-1919, ACT-XVIII-1921, ACT-IX-1875, ACT-LXIV-1975, ORD-II-1979, ACT-V-1938, ACT-XXII-2018-2, ACT-X-1994, ORD-LXXXIX-2002, ORD-III-1999, ORD-II-2000, ACT-II-1892, ACT-III-1874, ACT-VI-1989, ACT-XXXI-2023, ACT-II-1889, ORD-XXVI-1982, ORD-XIII-1961, ACT-XVI-1992, ORD-IV-1960, ACT-XXXIV-2020, ACT-XX-2023, ACT-XXVII-1974, ACT-XIX-1976, ACT-XLII-2016, ORD-IX-1963, ORD-VIII-2001, ACT-IV-1889, ACT-XI-1855, ACT-I-1889, ORD-LV-2001, ORD-XVII-1962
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

-- ACT-VI-1886-2: Karachi Port Trust Act, 1886
def instr_403_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "def:Port", "def:high-water mark", "def:low-water mark", "def:land", "def:goods"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(1A)", "ss:(2)", "cl:(c)", "cl:(f)"] },
   { ctx := "body", label := "15A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "15B", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2A)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "28A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "prov"] },
   { ctx := "body", label := "29A", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "29B", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "37A", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(10)"] },
   { ctx := "body", label := "43B", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "50A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "53A", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "59A", omitted := false, subs := [] },
   { ctx := "body", label := "59B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "scl:(i)", "scl:(iii)"] },
   { ctx := "body", label := "59C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "59D", omitted := false, subs := [] },
   { ctx := "body", label := "59E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59G", omitted := false, subs := [] },
   { ctx := "body", label := "59H", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "59I", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "66A", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "69A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69B", omitted := false, subs := [] },
   { ctx := "body", label := "69C", omitted := false, subs := [] },
   { ctx := "body", label := "69D", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "77A", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "79A", omitted := false, subs := [] },
   { ctx := "body", label := "79B", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "84A", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "89", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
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
   { ctx := "sch3", label := "19", omitted := false, subs := [] }]
def instr_403_defs : List String :=
  ["Port", "high-water mark", "low-water mark", "land", "goods"]
def instr_403_internalRefs : List (String × String × Nat) :=
  [("body:12", "82", 107), ("body:12", "82", 107), ("body:14", "15", 14), ("body:15B", "15", 14), ("body:18", "67", 85), ("body:20", "22", 23), ("body:21", "22", 23), ("body:21", "23", 24), ("body:23", "18", 19), ("body:29A", "29", 31), ("body:29A", "29", 31), ("body:36", "33", 37), ("body:36", "34", 38), ("body:43A", "29", 31), ("body:43A", "29", 31), ("body:43A", "29", 31), ("body:50", "46", 53), ("body:50A", "50", 57), ("body:51", "46", 53), ("body:53A", "77", 99), ("body:55", "57", 66), ("body:59D", "61", 78), ("body:59E", "69", 87), ("body:60", "69", 87), ("body:61", "79", 102), ("body:61", "80", 105), ("body:70", "15", 14), ("body:72", "33", 37), ("body:72", "34", 38), ("body:72", "36", 40), ("body:72", "41", 46), ("body:72", "33", 37), ("body:72", "34", 38), ("body:72", "36", 40), ("body:72", "41", 46), ("body:73", "68", 86), ("body:76", "55", 64), ("body:77", "74", 96), ("body:77", "76", 98), ("body:77", "56", 65), ("body:77", "76", 98), ("body:81", "43", 48), ("body:81", "43", 48)]
def instr_403_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-I-1894", 409), ("body:28A", "City of Karachi Municipal Act, 1933", 962), ("body:28A", "City of Karachi Municipal Act, 1933", 962), ("body:29B", "Companies Ordinance, 1984", 962), ("body:54", "Indian Ports Act, 1889", 962), ("body:55", "Ports Act, 1889", 962), ("body:56", "Act and with the Indian Ports Act, 1889", 962), ("body:59I", "Local Authorities Loan Act, 1904", 962), ("body:61", "Indian Ports Act, 1889", 962), ("body:69", "Karachi Development Authority Order, 1957", 962), ("body:70", "ACT-XLV-1860", 652), ("body:71", "ACT-XLV-1860", 652), ("body:71", "ACT-XLV-1860", 652), ("body:75", "ACT-XLV-1860", 652), ("body:79B", "ACT-LXXI-1973", 102), ("body:79B", "ACT-LXXI-1973", 102), ("body:84", "ACT-V-1898", 109), ("body:84", "ACT-V-1898", 109), ("body:84A", "ACT-XLV-1860", 652), ("body:88", "ACT-XV-1908", 695), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 1997", 962), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 2000", 962)]
def instr_403_defRefs : List (String × String × Nat) :=
  []
def instr_403 : Instr :=
  { code := "ACT-VI-1886-2",
    title := "Karachi Port Trust Act, 1886",
    year := 1886,
    sections := instr_403_sections,
    defs := instr_403_defs,
    internalRefs := instr_403_internalRefs,
    externalRefs := instr_403_externalRefs,
    defRefs := instr_403_defRefs }
theorem instr_403_internal : internalFaults instr_403 = [] := by decide +kernel
theorem instr_403_omitted : omittedRefFaults instr_403 = [] := by decide +kernel
theorem instr_403_external : externalFaults statuteIndex instr_403 = [("body:28A", "City of Karachi Municipal Act, 1933"), ("body:28A", "City of Karachi Municipal Act, 1933"), ("body:29B", "Companies Ordinance, 1984"), ("body:54", "Indian Ports Act, 1889"), ("body:55", "Ports Act, 1889"), ("body:56", "Act and with the Indian Ports Act, 1889"), ("body:59I", "Local Authorities Loan Act, 1904"), ("body:61", "Indian Ports Act, 1889"), ("body:69", "Karachi Development Authority Order, 1957"), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 1997"), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 2000")] := by decide +kernel
theorem instr_403_defrefs : defRefFaults instr_403 = [] := by decide +kernel

-- ACT-VIII-1953: Karachi Rent Restriction Act, 1953
def instr_404_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "def:Controller", "def:fair rent", "def:landlord", "def:premises", "def:residential premises", "def:tenant"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_404_defs : List String :=
  ["Controller", "fair rent", "landlord", "premises", "residential premises", "tenant"]
def instr_404_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:6", "2", 1), ("body:13", "11", 10), ("body:13", "11", 10), ("body:18", "10", 9), ("body:18", "11", 10), ("body:18", "15", 14), ("body:20", "10", 9), ("body:25", "4", 3)]
def instr_404_externalRefs : List (String × String × Nat) :=
  [("body:10", "Chapter XI of the Bombay Land Revenue Code, 1879", 962), ("body:10", "City of Karachi Municipal Act, 1933", 962), ("body:10", "Bombay District Municipal Act, 1901", 962), ("body:10", "ACT-II-1924", 65), ("body:14", "ACT-V-1908", 108), ("body:15", "ACT-V-1908", 108), ("body:25", "Sind Rent Restriction Act, 1947", 962), ("body:25", "Sind Rent Restriction (Amendment) Act, 1952", 962), ("body:25", "Karachi Rent Restriction Ordinance, 1953", 962), ("body:29", "Sind Rent Restriction Act, 1947", 962), ("body:29", "Sind Rent Restriction (Amendment) Act, 1952", 962), ("body:29", "Karachi Rent Restriction Ordinance, 1953", 962)]
def instr_404_defRefs : List (String × String × Nat) :=
  []
def instr_404 : Instr :=
  { code := "ACT-VIII-1953",
    title := "Karachi Rent Restriction Act, 1953",
    year := 1953,
    sections := instr_404_sections,
    defs := instr_404_defs,
    internalRefs := instr_404_internalRefs,
    externalRefs := instr_404_externalRefs,
    defRefs := instr_404_defRefs }
theorem instr_404_internal : internalFaults instr_404 = [] := by decide +kernel
theorem instr_404_omitted : omittedRefFaults instr_404 = [] := by decide +kernel
theorem instr_404_external : externalFaults statuteIndex instr_404 = [("body:10", "Chapter XI of the Bombay Land Revenue Code, 1879"), ("body:10", "City of Karachi Municipal Act, 1933"), ("body:10", "Bombay District Municipal Act, 1901"), ("body:25", "Sind Rent Restriction Act, 1947"), ("body:25", "Sind Rent Restriction (Amendment) Act, 1952"), ("body:25", "Karachi Rent Restriction Ordinance, 1953"), ("body:29", "Sind Rent Restriction Act, 1947"), ("body:29", "Sind Rent Restriction (Amendment) Act, 1952"), ("body:29", "Karachi Rent Restriction Ordinance, 1953")] := by decide +kernel
theorem instr_404_defrefs : defRefFaults instr_404 = [] := by decide +kernel

-- ACT-XII-1880: Kazis Act, 1880
def instr_405_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_405_defs : List String :=
  []
def instr_405_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_405_externalRefs : List (String × String × Nat) :=
  []
def instr_405_defRefs : List (String × String × Nat) :=
  []
def instr_405 : Instr :=
  { code := "ACT-XII-1880",
    title := "Kazis Act, 1880",
    year := 1880,
    sections := instr_405_sections,
    defs := instr_405_defs,
    internalRefs := instr_405_internalRefs,
    externalRefs := instr_405_externalRefs,
    defRefs := instr_405_defRefs }
theorem instr_405_internal : internalFaults instr_405 = [] := by decide +kernel
theorem instr_405_omitted : omittedRefFaults instr_405 = [] := by decide +kernel
theorem instr_405_external : externalFaults statuteIndex instr_405 = [] := by decide +kernel
theorem instr_405_defrefs : defRefFaults instr_405 = [] := by decide +kernel

-- ACT-XXXIX-2025: King Hamad University of Nursing and Associated Medical Sciences Act, 2025
def instr_406_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "def:Academic Council", "def:affiliated unit", "def:Authority", "def:Chancellor", "def:college", "def:Commission", "def:constituent unit", "def:Dean", "def:Department", "def:Director", "def:Division concerned", "def:Faculty", "def:Government", "def:Institute", "def:prescribed", "def:Principal", "def:Treasurer", "def:Representation Committees", "def:Registered Graduate", "def:Search Committee", "def:Senate", "def:Rules", "def:Syndicate", "def:Teachers", "def:University", "def:University Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "prov", "cl:(s)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_406_defs : List String :=
  ["Academic Council", "affiliated unit", "Authority", "Chancellor", "college", "Commission", "constituent unit", "Dean", "Department", "Director", "Division concerned", "Faculty", "Government", "Institute", "prescribed", "Principal", "Treasurer", "Representation Committees", "Registered Graduate", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_406_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "25", 24), ("body:2", "14", 13), ("body:3", "18", 17), ("body:9", "20", 19), ("body:19", "25", 24), ("body:20", "28", 27), ("body:20", "29", 28), ("body:21", "25", 24), ("body:23", "25", 24), ("body:25", "19", 18), ("body:25", "22", 21), ("body:25", "24", 23), ("body:28", "7", 6), ("body:35", "32", 31), ("body:51", "27", 26), ("body:51", "28", 27)]
def instr_406_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882)]
def instr_406_defRefs : List (String × String × Nat) :=
  []
def instr_406 : Instr :=
  { code := "ACT-XXXIX-2025",
    title := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025",
    year := 2025,
    sections := instr_406_sections,
    defs := instr_406_defs,
    internalRefs := instr_406_internalRefs,
    externalRefs := instr_406_externalRefs,
    defRefs := instr_406_defRefs }
theorem instr_406_internal : internalFaults instr_406 = [] := by decide +kernel
theorem instr_406_omitted : omittedRefFaults instr_406 = [] := by decide +kernel
theorem instr_406_external : externalFaults statuteIndex instr_406 = [] := by decide +kernel
theorem instr_406_defrefs : defRefFaults instr_406 = [] := by decide +kernel

-- ORD-XVI-1982: Korangi Fisheries Harbour Authority Ordinance, 1982
def instr_407_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "def:agency", "def:Authority", "def:Board", "def:building", "def:Chairman", "def:fish", "def:Harbour area", "def:land", "def:local body", "def:member", "def:regulations", "def:rules", "def:vessel"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] }]
def instr_407_defs : List String :=
  ["agency", "Authority", "Board", "building", "Chairman", "fish", "Harbour area", "land", "local body", "member", "regulations", "rules", "vessel"]
def instr_407_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "6", 5)]
def instr_407_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XLV-1860", 652), ("body:18", "Chartered Accountants Ordinance, 1961", 962), ("body:21", "ACT-XLV-1860", 652), ("body:33", "Qasim Authority Act, 1973", 962)]
def instr_407_defRefs : List (String × String × Nat) :=
  []
def instr_407 : Instr :=
  { code := "ORD-XVI-1982",
    title := "Korangi Fisheries Harbour Authority Ordinance, 1982",
    year := 1982,
    sections := instr_407_sections,
    defs := instr_407_defs,
    internalRefs := instr_407_internalRefs,
    externalRefs := instr_407_externalRefs,
    defRefs := instr_407_defRefs }
theorem instr_407_internal : internalFaults instr_407 = [] := by decide +kernel
theorem instr_407_omitted : omittedRefFaults instr_407 = [] := by decide +kernel
theorem instr_407_external : externalFaults statuteIndex instr_407 = [("body:18", "Chartered Accountants Ordinance, 1961"), ("body:33", "Qasim Authority Act, 1973")] := by decide +kernel
theorem instr_407_defrefs : defRefFaults instr_407 = [] := by decide +kernel

-- ACT-XXIV-1930: Lac Cess Act, 1930
def instr_408_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(c)", "cl:(d)", "def:lac", "def:lac cess"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "5A", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_408_defs : List String :=
  ["lac", "lac cess"]
def instr_408_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:10", "8", 8)]
def instr_408_externalRefs : List (String × String × Nat) :=
  []
def instr_408_defRefs : List (String × String × Nat) :=
  []
def instr_408 : Instr :=
  { code := "ACT-XXIV-1930",
    title := "Lac Cess Act, 1930",
    year := 1930,
    sections := instr_408_sections,
    defs := instr_408_defs,
    internalRefs := instr_408_internalRefs,
    externalRefs := instr_408_externalRefs,
    defRefs := instr_408_defRefs }
theorem instr_408_internal : internalFaults instr_408 = [] := by decide +kernel
theorem instr_408_omitted : omittedRefFaults instr_408 = [] := by decide +kernel
theorem instr_408_external : externalFaults statuteIndex instr_408 = [] := by decide +kernel
theorem instr_408_defrefs : defRefFaults instr_408 = [] := by decide +kernel

-- ACT-XVIII-1885: Land Acquisition (Mines) Act, 1885
def instr_409_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(5)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:local authority", "def:Company"] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_409_defs : List String :=
  ["local authority", "Company"]
def instr_409_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:7", "5", 4), ("body:8", "5", 4), ("body:14", "3", 2), ("body:14", "4", 3), ("body:14", "13", 12), ("body:14", "5", 4), ("body:14", "8", 7)]
def instr_409_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-I-1894", 409), ("body:3", "ACT-I-1894", 409), ("body:6", "ACT-I-1894", 409), ("body:9", "ACT-I-1894", 409), ("body:17", "Land Acquisition Act, 1870", 962), ("body:17", "ACT-I-1894", 409)]
def instr_409_defRefs : List (String × String × Nat) :=
  []
def instr_409 : Instr :=
  { code := "ACT-XVIII-1885",
    title := "Land Acquisition (Mines) Act, 1885",
    year := 1885,
    sections := instr_409_sections,
    defs := instr_409_defs,
    internalRefs := instr_409_internalRefs,
    externalRefs := instr_409_externalRefs,
    defRefs := instr_409_defRefs }
theorem instr_409_internal : internalFaults instr_409 = [] := by decide +kernel
theorem instr_409_omitted : omittedRefFaults instr_409 = [] := by decide +kernel
theorem instr_409_external : externalFaults statuteIndex instr_409 = [("body:17", "Land Acquisition Act, 1870")] := by decide +kernel
theorem instr_409_defrefs : defRefFaults instr_409 = [] := by decide +kernel

-- ACT-I-1894: Land Acquisition Act, 1894
def instr_410_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "def:land", "def:person interested", "def:Collector", "def:Court", "def:Company", "def:public purpose"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12A", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "expl", "prov", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38A", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "43A", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_410_defs : List String :=
  ["land", "person interested", "Collector", "Court", "Company", "public purpose"]
def instr_410_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "4", 3), ("body:5A", "5", 4), ("body:6", "5A", 5), ("body:6", "4", 3), ("body:8", "4", 3), ("body:9", "8", 8), ("body:9", "11", 11), ("body:10", "9", 9), ("body:11", "9", 9), ("body:11", "8", 8), ("body:11", "4", 3), ("body:15", "23", 25), ("body:15", "24", 26), ("body:16", "11", 11), ("body:16", "30", 32), ("body:17", "9", 9), ("body:17", "23", 25), ("body:17", "24", 26), ("body:17", "24", 26), ("body:17", "5", 4), ("body:17", "5A", 5), ("body:17", "6", 6), ("body:17", "4", 3), ("body:18", "12", 12), ("body:18", "21", 22), ("body:19", "5", 4), ("body:19", "17", 18), ("body:19", "11", 11), ("body:23", "4", 3), ("body:23", "4", 3), ("body:23", "6", 6), ("body:24", "6", 6), ("body:24", "4", 3), ("body:25", "9", 9), ("body:26", "23", 25), ("body:30", "11", 11), ("body:31", "11", 11), ("body:31", "18", 19), ("body:31", "18", 19), ("body:31", "17", 18), ("body:31", "18", 19), ("body:31", "18", 19), ("body:36", "35", 37), ("body:38", "4", 3), ("body:38", "4", 3), ("body:38", "4", 3), ("body:38A", "5A", 5), ("body:38A", "6", 6), ("body:38A", "7", 7), ("body:38A", "17", 18), ("body:38A", "50", 54), ("body:39", "6", 6), ("body:39", "37", 39), ("body:40", "5A", 5), ("body:41", "5A", 5), ("body:41", "40", 43), ("body:41", "40", 43), ("body:41", "40", 43), ("body:43", "39", 42), ("body:43", "42", 45), ("body:43", "39", 42), ("body:43", "42", 45), ("body:44", "43", 46), ("body:45", "4", 3), ("body:46", "4", 3), ("body:46", "8", 8), ("body:46", "4", 3), ("body:48", "36", 38), ("body:49", "11", 11), ("body:49", "23", 25), ("body:49", "6", 6), ("body:49", "10", 10), ("body:49", "11", 11), ("body:50", "18", 19)]
def instr_410_externalRefs : List (String × String × Nat) :=
  [("body:2", "Repealing and Amending Act, 1914", 962), ("body:2", "Repealing Act, 1938", 962), ("body:3", "Indian Companies Act, 1882", 962), ("body:3", "(English) Companies Acts, 1862", 962), ("body:3", "ACT-XXI-1860", 819), ("body:3", "ACT-II-1912", 105), ("body:3", "ACT-V-1908", 108), ("body:9", "ACT-VI-1898", 696), ("body:10", "ACT-XLV-1860", 652), ("body:14", "ACT-V-1908", 108), ("body:26", "ACT-V-1908", 108), ("body:28", "Land Acquisition (West Pakistan Amendment) Act, 1969", 962), ("body:40", "ACT-V-1908", 108), ("body:45", "ACT-VI-1898", 696), ("body:53", "ACT-V-1908", 108), ("body:53", "ACT-V-1908", 108), ("body:54", "ACT-V-1908", 108), ("body:54", "the Constitution", 962)]
def instr_410_defRefs : List (String × String × Nat) :=
  []
def instr_410 : Instr :=
  { code := "ACT-I-1894",
    title := "Land Acquisition Act, 1894",
    year := 1894,
    sections := instr_410_sections,
    defs := instr_410_defs,
    internalRefs := instr_410_internalRefs,
    externalRefs := instr_410_externalRefs,
    defRefs := instr_410_defRefs }
theorem instr_410_internal : internalFaults instr_410 = [] := by decide +kernel
theorem instr_410_omitted : omittedRefFaults instr_410 = [] := by decide +kernel
theorem instr_410_external : externalFaults statuteIndex instr_410 = [("body:2", "Repealing and Amending Act, 1914"), ("body:2", "Repealing Act, 1938"), ("body:3", "Indian Companies Act, 1882"), ("body:3", "(English) Companies Acts, 1862"), ("body:28", "Land Acquisition (West Pakistan Amendment) Act, 1969"), ("body:54", "the Constitution")] := by decide +kernel
theorem instr_410_defrefs : defRefFaults instr_410 = [] := by decide +kernel

-- ACT-XI-1952: Land Control (Karachi Division) Act, 1952
def instr_411_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "cl:(iiia)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(ix)", "scl:(x)", "def:Authorised Officer", "def:building", "def:Commissioner", "def:controlled area", "def:prescribed", "def:unauthorised building"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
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
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_411_defs : List String :=
  ["Authorised Officer", "building", "Commissioner", "controlled area", "prescribed", "unauthorised building"]
def instr_411_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:9", "7", 6), ("body:9", "8", 7), ("body:10", "7", 6), ("body:10", "8", 7), ("body:12", "5", 4), ("body:13", "5", 4), ("body:13", "7", 6), ("body:13", "8", 7), ("body:13", "11", 10), ("body:16", "5", 4), ("body:16", "6", 5), ("body:16", "7", 6), ("body:16", "8", 7), ("body:16", "9", 8), ("body:16", "11", 10), ("body:16", "17", 16), ("body:17", "5", 4), ("body:17", "6", 5), ("body:17", "7", 6), ("body:17", "8", 7), ("body:17", "9", 8), ("body:17", "11", 10), ("body:23", "13", 12)]
def instr_411_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 109), ("body:18", "ACT-XLV-1860", 652), ("body:24", "Land Control (Capital of the Federation) Ordinance, 1952", 962)]
def instr_411_defRefs : List (String × String × Nat) :=
  []
def instr_411 : Instr :=
  { code := "ACT-XI-1952",
    title := "Land Control (Karachi Division) Act, 1952",
    year := 1952,
    sections := instr_411_sections,
    defs := instr_411_defs,
    internalRefs := instr_411_internalRefs,
    externalRefs := instr_411_externalRefs,
    defRefs := instr_411_defRefs }
theorem instr_411_internal : internalFaults instr_411 = [] := by decide +kernel
theorem instr_411_omitted : omittedRefFaults instr_411 = [] := by decide +kernel
theorem instr_411_external : externalFaults statuteIndex instr_411 = [("body:24", "Land Control (Capital of the Federation) Ordinance, 1952")] := by decide +kernel
theorem instr_411_defrefs : defRefFaults instr_411 = [] := by decide +kernel

-- ACT-XIX-1883: Land Improvement Loans Act, 1883
def instr_412_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_412_defs : List String :=
  []
def instr_412_internalRefs : List (String × String × Nat) :=
  [("body:4", "10", 9), ("body:7", "10", 9), ("body:7", "4", 3), ("body:12", "4", 3), ("body:12", "5", 4), ("body:12", "10", 9)]
def instr_412_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Improvement Act, 1871", 962), ("body:2", "Land Improvement Act, 1871", 962)]
def instr_412_defRefs : List (String × String × Nat) :=
  []
def instr_412 : Instr :=
  { code := "ACT-XIX-1883",
    title := "Land Improvement Loans Act, 1883",
    year := 1883,
    sections := instr_412_sections,
    defs := instr_412_defs,
    internalRefs := instr_412_internalRefs,
    externalRefs := instr_412_externalRefs,
    defRefs := instr_412_defRefs }
theorem instr_412_internal : internalFaults instr_412 = [] := by decide +kernel
theorem instr_412_omitted : omittedRefFaults instr_412 = [] := by decide +kernel
theorem instr_412_external : externalFaults statuteIndex instr_412 = [("body:2", "Land Improvement Act, 1871"), ("body:2", "Land Improvement Act, 1871")] := by decide +kernel
theorem instr_412_defrefs : defRefFaults instr_412 = [] := by decide +kernel

-- ACT-II-1977: Land Reforms Act, 1977
def instr_413_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(13)", "def:Commission", "def:Government", "def:irrigated land", "def:land", "def:orchard", "def:owner", "def:person", "def:public dues", "def:prescribed", "def:President", "def:produce index unit", "def:tenant", "def:unirrigated land"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := true, subs := [] }]
def instr_413_defs : List String :=
  ["Commission", "Government", "irrigated land", "land", "orchard", "owner", "person", "public dues", "prescribed", "President", "produce index unit", "tenant", "unirrigated land"]
def instr_413_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:9", "3", 2), ("body:9", "7", 6), ("body:9", "4", 3), ("body:9", "3", 2), ("body:10", "9", 8), ("body:11", "9", 8), ("body:13", "11", 10), ("body:13", "12", 11), ("body:15", "3", 2), ("body:15", "9", 8), ("body:16", "15", 14), ("body:17", "15", 14), ("body:17", "9", 8), ("body:18", "27", 26)]
def instr_413_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Reforms Regulation, 1972", 962), ("body:2", "Land Reforms Regulation, 1959", 962), ("body:2", "Land Reforms Regulation, 1972", 962), ("body:2", "ACT-XVII-1967", 926), ("body:23", "Land Reforms Regulation, 1972", 962), ("body:31", "Co-operative Farming Act, 1976", 962)]
def instr_413_defRefs : List (String × String × Nat) :=
  []
def instr_413 : Instr :=
  { code := "ACT-II-1977",
    title := "Land Reforms Act, 1977",
    year := 1977,
    sections := instr_413_sections,
    defs := instr_413_defs,
    internalRefs := instr_413_internalRefs,
    externalRefs := instr_413_externalRefs,
    defRefs := instr_413_defRefs }
theorem instr_413_internal : internalFaults instr_413 = [] := by decide +kernel
theorem instr_413_omitted : omittedRefFaults instr_413 = [] := by decide +kernel
theorem instr_413_external : externalFaults statuteIndex instr_413 = [("body:2", "Land Reforms Regulation, 1972"), ("body:2", "Land Reforms Regulation, 1959"), ("body:2", "Land Reforms Regulation, 1972"), ("body:23", "Land Reforms Regulation, 1972"), ("body:31", "Co-operative Farming Act, 1976")] := by decide +kernel
theorem instr_413_defrefs : defRefFaults instr_413 = [] := by decide +kernel

-- ORD-XXIX-1978: Land Reforms Regulation (Validation of Orders) Ordinance, 1978
def instr_414_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_414_defs : List String :=
  []
def instr_414_internalRefs : List (String × String × Nat) :=
  []
def instr_414_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Reforms Regulation 1972", 962)]
def instr_414_defRefs : List (String × String × Nat) :=
  []
def instr_414 : Instr :=
  { code := "ORD-XXIX-1978",
    title := "Land Reforms Regulation (Validation of Orders) Ordinance, 1978",
    year := 1978,
    sections := instr_414_sections,
    defs := instr_414_defs,
    internalRefs := instr_414_internalRefs,
    externalRefs := instr_414_externalRefs,
    defRefs := instr_414_defRefs }
theorem instr_414_internal : internalFaults instr_414 = [] := by decide +kernel
theorem instr_414_omitted : omittedRefFaults instr_414 = [] := by decide +kernel
theorem instr_414_external : externalFaults statuteIndex instr_414 = [("body:2", "Land Reforms Regulation 1972")] := by decide +kernel
theorem instr_414_defrefs : defRefFaults instr_414 = [] := by decide +kernel

-- ACT-VIII-1892: Lansdowne Bridge Act, 1892
def instr_415_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_415_defs : List String :=
  []
def instr_415_internalRefs : List (String × String × Nat) :=
  []
def instr_415_externalRefs : List (String × String × Nat) :=
  []
def instr_415_defRefs : List (String × String × Nat) :=
  []
def instr_415 : Instr :=
  { code := "ACT-VIII-1892",
    title := "Lansdowne Bridge Act, 1892",
    year := 1892,
    sections := instr_415_sections,
    defs := instr_415_defs,
    internalRefs := instr_415_internalRefs,
    externalRefs := instr_415_externalRefs,
    defRefs := instr_415_defRefs }
theorem instr_415_internal : internalFaults instr_415 = [] := by decide +kernel
theorem instr_415_omitted : omittedRefFaults instr_415 = [] := by decide +kernel
theorem instr_415_external : externalFaults statuteIndex instr_415 = [] := by decide +kernel
theorem instr_415_defrefs : defRefFaults instr_415 = [] := by decide +kernel

-- ORD-XIV-1979: Law and Justice Commission of Pakistan Ordinance, 1979
def instr_416_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Chairman", "def:Commission", "def:Fund", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)"] },
   { ctx := "body", label := "6C", omitted := false, subs := [] },
   { ctx := "body", label := "6D", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_416_defs : List String :=
  ["Chairman", "Commission", "Fund", "member"]
def instr_416_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6A", 6), ("body:6B", "6A", 6), ("body:6B", "6", 5)]
def instr_416_externalRefs : List (String × String × Nat) :=
  [("body:7", "Pakistan Commissions of Inquiry Act, 1956", 962)]
def instr_416_defRefs : List (String × String × Nat) :=
  []
def instr_416 : Instr :=
  { code := "ORD-XIV-1979",
    title := "Law and Justice Commission of Pakistan Ordinance, 1979",
    year := 1979,
    sections := instr_416_sections,
    defs := instr_416_defs,
    internalRefs := instr_416_internalRefs,
    externalRefs := instr_416_externalRefs,
    defRefs := instr_416_defRefs }
theorem instr_416_internal : internalFaults instr_416 = [] := by decide +kernel
theorem instr_416_omitted : omittedRefFaults instr_416 = [] := by decide +kernel
theorem instr_416_external : externalFaults statuteIndex instr_416 = [("body:7", "Pakistan Commissions of Inquiry Act, 1956")] := by decide +kernel
theorem instr_416_defrefs : defRefFaults instr_416 = [] := by decide +kernel

-- ORD-XIV-1979-2: Law Commission Ordinance, 1979
def instr_417_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(d)", "def:Chairman", "def:Commission", "def:Fund", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(1A)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)"] },
   { ctx := "body", label := "6C", omitted := false, subs := [] },
   { ctx := "body", label := "6D", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] }]
def instr_417_defs : List String :=
  ["Chairman", "Commission", "Fund", "member"]
def instr_417_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6A", 6), ("body:6B", "6A", 6), ("body:6B", "6A", 6)]
def instr_417_externalRefs : List (String × String × Nat) :=
  [("body:7", "Pakistan Commissions of Inquiry Act, 1956", 962)]
def instr_417_defRefs : List (String × String × Nat) :=
  []
def instr_417 : Instr :=
  { code := "ORD-XIV-1979-2",
    title := "Law Commission Ordinance, 1979",
    year := 1979,
    sections := instr_417_sections,
    defs := instr_417_defs,
    internalRefs := instr_417_internalRefs,
    externalRefs := instr_417_externalRefs,
    defRefs := instr_417_defRefs }
theorem instr_417_internal : internalFaults instr_417 = [] := by decide +kernel
theorem instr_417_omitted : omittedRefFaults instr_417 = [] := by decide +kernel
theorem instr_417_external : externalFaults statuteIndex instr_417 = [("body:7", "Pakistan Commissions of Inquiry Act, 1956")] := by decide +kernel
theorem instr_417_defrefs : defRefFaults instr_417 = [] := by decide +kernel

-- ORD-XII-1972: Law Reforms Ordinance, 1972
def instr_418_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "2A", omitted := false, subs := [] },
   { ctx := "sch1", label := "407", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["scl:(i)", "ss:(1)", "ss:(2)", "ss:(2A)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "22A", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "cl:(c)"] },
   { ctx := "sch1", label := "22B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "29B", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] },
   { ctx := "sch1", label := "26", omitted := false, subs := [] },
   { ctx := "sch1", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "28", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := [] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "32", omitted := false, subs := [] },
   { ctx := "sch1", label := "86A", omitted := false, subs := [] },
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "35", omitted := false, subs := [] },
   { ctx := "sch1", label := "36", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(ii)"] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "38", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "40", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "41", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "42", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "43", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "44", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "45", omitted := false, subs := [] },
   { ctx := "sch1", label := "46", omitted := false, subs := [] },
   { ctx := "sch1", label := "47", omitted := false, subs := [] },
   { ctx := "sch1", label := "48", omitted := false, subs := [] },
   { ctx := "sch1", label := "49", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "50", omitted := false, subs := [] },
   { ctx := "sch1", label := "51", omitted := false, subs := [] },
   { ctx := "sch1", label := "52", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "53", omitted := false, subs := [] },
   { ctx := "sch1", label := "54", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "55", omitted := false, subs := [] },
   { ctx := "sch1", label := "56", omitted := false, subs := [] },
   { ctx := "sch1", label := "57", omitted := false, subs := [] },
   { ctx := "sch1", label := "58", omitted := false, subs := [] },
   { ctx := "sch1", label := "58A", omitted := false, subs := [] },
   { ctx := "sch1", label := "59", omitted := false, subs := [] },
   { ctx := "sch1", label := "60", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "61", omitted := false, subs := [] },
   { ctx := "sch1", label := "62", omitted := false, subs := [] },
   { ctx := "sch1", label := "63", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "64", omitted := false, subs := [] },
   { ctx := "sch1", label := "65", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "66", omitted := false, subs := [] },
   { ctx := "sch1", label := "67", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "69", omitted := false, subs := [] },
   { ctx := "sch1", label := "70", omitted := false, subs := ["scl:(ii)", "prov", "scl:(iii)"] },
   { ctx := "sch1", label := "70A", omitted := false, subs := [] },
   { ctx := "sch1", label := "71", omitted := false, subs := [] },
   { ctx := "sch1", label := "191", omitted := false, subs := [] },
   { ctx := "sch1", label := "71A", omitted := false, subs := [] },
   { ctx := "sch1", label := "72", omitted := false, subs := ["scl:(i)", "scl:(ii)", "ss:(2)", "scl:(iii)"] },
   { ctx := "sch1", label := "73", omitted := false, subs := [] },
   { ctx := "sch1", label := "74", omitted := false, subs := [] },
   { ctx := "sch1", label := "75", omitted := false, subs := [] },
   { ctx := "sch1", label := "77", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "78", omitted := false, subs := [] },
   { ctx := "sch1", label := "192", omitted := false, subs := [] },
   { ctx := "sch1", label := "79", omitted := false, subs := [] },
   { ctx := "sch1", label := "202", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "79A", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "79B", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "80", omitted := false, subs := [] },
   { ctx := "sch1", label := "81", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "82", omitted := false, subs := [] },
   { ctx := "sch1", label := "83", omitted := false, subs := [] },
   { ctx := "sch1", label := "84", omitted := false, subs := [] },
   { ctx := "sch1", label := "85", omitted := false, subs := [] },
   { ctx := "sch1", label := "85A", omitted := false, subs := [] },
   { ctx := "sch1", label := "85B", omitted := false, subs := [] },
   { ctx := "sch1", label := "86", omitted := false, subs := [] },
   { ctx := "sch1", label := "87", omitted := false, subs := [] },
   { ctx := "sch1", label := "88", omitted := false, subs := [] },
   { ctx := "sch1", label := "241A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "89", omitted := false, subs := [] },
   { ctx := "sch1", label := "242", omitted := false, subs := [] },
   { ctx := "sch1", label := "90", omitted := false, subs := [] },
   { ctx := "sch1", label := "91", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "92", omitted := false, subs := [] },
   { ctx := "sch1", label := "244A", omitted := false, subs := [] },
   { ctx := "sch1", label := "93", omitted := false, subs := [] },
   { ctx := "sch1", label := "94", omitted := false, subs := [] },
   { ctx := "sch1", label := "245A", omitted := false, subs := [] },
   { ctx := "sch1", label := "95", omitted := false, subs := [] },
   { ctx := "sch1", label := "95A", omitted := false, subs := [] },
   { ctx := "sch1", label := "96", omitted := false, subs := [] },
   { ctx := "sch1", label := "97", omitted := false, subs := [] },
   { ctx := "sch1", label := "102", omitted := false, subs := [] },
   { ctx := "sch1", label := "103", omitted := false, subs := [] },
   { ctx := "sch1", label := "264", omitted := false, subs := [] },
   { ctx := "sch1", label := "104", omitted := false, subs := [] },
   { ctx := "sch1", label := "265A", omitted := false, subs := [] },
   { ctx := "sch1", label := "265B", omitted := false, subs := [] },
   { ctx := "sch1", label := "265C", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "265D", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "sch1", label := "265E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "265F", omitted := false, subs := [] },
   { ctx := "sch1", label := "265G", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch1", label := "265H", omitted := false, subs := [] },
   { ctx := "sch1", label := "265I", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "265L", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "265M", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "265N", omitted := false, subs := [] },
   { ctx := "sch1", label := "265O", omitted := false, subs := [] },
   { ctx := "sch1", label := "265P", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "105", omitted := false, subs := [] },
   { ctx := "sch1", label := "107", omitted := false, subs := [] },
   { ctx := "sch1", label := "338", omitted := false, subs := [] },
   { ctx := "sch1", label := "108", omitted := false, subs := [] },
   { ctx := "sch1", label := "339A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "109", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "110", omitted := false, subs := [] },
   { ctx := "sch1", label := "111", omitted := false, subs := [] },
   { ctx := "sch1", label := "112", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "113", omitted := false, subs := [] },
   { ctx := "sch1", label := "346", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "114", omitted := false, subs := [] },
   { ctx := "sch1", label := "347", omitted := false, subs := [] },
   { ctx := "sch1", label := "115", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "sch1", label := "116", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "117", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "118", omitted := false, subs := [] },
   { ctx := "sch1", label := "119", omitted := false, subs := [] },
   { ctx := "sch1", label := "120", omitted := false, subs := [] },
   { ctx := "sch1", label := "121", omitted := false, subs := [] },
   { ctx := "sch1", label := "122", omitted := false, subs := [] },
   { ctx := "sch1", label := "124", omitted := false, subs := ["scl:(i)", "prov", "scl:(ii)"] },
   { ctx := "sch1", label := "125", omitted := false, subs := [] },
   { ctx := "sch1", label := "126", omitted := false, subs := [] },
   { ctx := "sch1", label := "128", omitted := false, subs := [] },
   { ctx := "sch1", label := "382A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "382B", omitted := false, subs := [] },
   { ctx := "sch1", label := "382C", omitted := false, subs := [] },
   { ctx := "sch1", label := "129", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "130", omitted := false, subs := [] },
   { ctx := "sch1", label := "137", omitted := false, subs := [] },
   { ctx := "sch1", label := "139", omitted := false, subs := [] },
   { ctx := "sch1", label := "406A", omitted := false, subs := [] },
   { ctx := "sch1", label := "139A", omitted := false, subs := [] },
   { ctx := "sch1", label := "140", omitted := false, subs := [] },
   { ctx := "sch1", label := "141", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)"] },
   { ctx := "sch1", label := "142", omitted := false, subs := [] },
   { ctx := "sch1", label := "409", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "143", omitted := false, subs := [] },
   { ctx := "sch1", label := "144", omitted := false, subs := [] },
   { ctx := "sch1", label := "417", omitted := false, subs := ["ss:(1)", "ss:(4)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "145", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "146", omitted := false, subs := [] },
   { ctx := "sch1", label := "147", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "sch1", label := "148", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)"] },
   { ctx := "sch1", label := "149", omitted := false, subs := [] },
   { ctx := "sch1", label := "150", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "sch1", label := "150A", omitted := false, subs := [] },
   { ctx := "sch1", label := "151", omitted := false, subs := [] },
   { ctx := "sch1", label := "436", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "sch1", label := "152", omitted := false, subs := [] },
   { ctx := "sch1", label := "152A", omitted := false, subs := [] },
   { ctx := "sch1", label := "152B", omitted := false, subs := [] },
   { ctx := "sch1", label := "153", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "154", omitted := false, subs := [] },
   { ctx := "sch1", label := "439A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "155", omitted := false, subs := [] },
   { ctx := "sch1", label := "156", omitted := false, subs := [] },
   { ctx := "sch1", label := "469", omitted := false, subs := [] },
   { ctx := "sch1", label := "157", omitted := false, subs := [] },
   { ctx := "sch1", label := "476", omitted := false, subs := ["ss:(1)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "sch1", label := "476A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "158", omitted := false, subs := [] },
   { ctx := "sch1", label := "159", omitted := false, subs := [] },
   { ctx := "sch1", label := "160", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "161", omitted := false, subs := [] },
   { ctx := "sch1", label := "162", omitted := false, subs := [] },
   { ctx := "sch1", label := "164", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "165", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "165A", omitted := false, subs := [] },
   { ctx := "sch1", label := "166", omitted := false, subs := [] },
   { ctx := "sch1", label := "167", omitted := false, subs := [] },
   { ctx := "sch1", label := "510", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "168", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch1", label := "169", omitted := false, subs := [] },
   { ctx := "sch1", label := "170", omitted := false, subs := [] },
   { ctx := "sch1", label := "515", omitted := false, subs := [] },
   { ctx := "sch1", label := "171", omitted := false, subs := [] },
   { ctx := "sch1", label := "172", omitted := false, subs := ["scl:(i)", "cl:(e)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch1", label := "173", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch1", label := "174", omitted := false, subs := [] },
   { ctx := "sch1", label := "175", omitted := false, subs := [] },
   { ctx := "sch1", label := "537", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "sch1", label := "176", omitted := false, subs := [] },
   { ctx := "sch1", label := "177", omitted := false, subs := [] },
   { ctx := "sch1", label := "178", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "179", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch1", label := "544A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(ii)"] },
   { ctx := "sch1", label := "180", omitted := false, subs := [] },
   { ctx := "sch1", label := "181", omitted := false, subs := [] },
   { ctx := "sch1", label := "182", omitted := false, subs := [] },
   { ctx := "sch1", label := "183", omitted := false, subs := [] },
   { ctx := "sch1", label := "184", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "185", omitted := false, subs := [] },
   { ctx := "sch1", label := "187", omitted := false, subs := [] },
   { ctx := "sch1", label := "189", omitted := false, subs := [] },
   { ctx := "sch1", label := "190", omitted := false, subs := [] },
   { ctx := "sch1", label := "191", omitted := false, subs := [] },
   { ctx := "sch1", label := "192", omitted := false, subs := [] },
   { ctx := "sch1", label := "193", omitted := false, subs := [] },
   { ctx := "sch1", label := "194", omitted := false, subs := [] },
   { ctx := "sch1", label := "195", omitted := false, subs := [] },
   { ctx := "sch1", label := "196", omitted := false, subs := [] },
   { ctx := "sch1", label := "197", omitted := false, subs := [] },
   { ctx := "sch1", label := "197A", omitted := false, subs := [] },
   { ctx := "sch1", label := "198", omitted := false, subs := [] },
   { ctx := "sch1", label := "199", omitted := false, subs := [] },
   { ctx := "sch1", label := "200", omitted := false, subs := [] },
   { ctx := "sch1", label := "201", omitted := false, subs := [] },
   { ctx := "sch1", label := "201A", omitted := false, subs := [] },
   { ctx := "sch1", label := "202", omitted := false, subs := [] },
   { ctx := "sch1", label := "203", omitted := false, subs := [] },
   { ctx := "sch1", label := "205", omitted := false, subs := [] },
   { ctx := "sch1", label := "206", omitted := false, subs := [] },
   { ctx := "sch1", label := "207", omitted := false, subs := [] },
   { ctx := "sch1", label := "208", omitted := false, subs := [] },
   { ctx := "sch1", label := "209", omitted := false, subs := [] },
   { ctx := "sch1", label := "210", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iv)", "scl:(vi)", "cl:(d)", "scl:(vii)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(1)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)"] },
   { ctx := "sch1", label := "211", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "sch1", label := "212", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/213", omitted := false, subs := [] }]
def instr_418_defs : List String :=
  []
def instr_418_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_418_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-V-1898", 109), ("body:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "ACT-V-1908", 108), ("body:3", "Law Reforms (Amendment) Ordinance, 1972", 962), ("body:4", "Law Reforms (Amend- ment) Act, 1972", 962), ("body:5", "ACT-V-1898", 109), ("body:5", "Law Reforms (Amendment) Ordinance, 1976", 962), ("sch1:11", "ACT-XLV-1860", 652), ("sch1:22", "ACT-XLV-1860", 652), ("sch1:34", "ACT-V-1908", 108), ("sch1:34", "ACT-V-1908", 108), ("sch1:36", "Sea Customs Act, 1878", 962), ("sch1:36", "ACT-IV-1969", 150), ("sch1:37", "West Pakistan Press and Publications Ordinance, 1963", 962), ("sch1:43", "Press and Registration of Books Act, 1867", 962), ("sch1:43", "West Pakistan Press and Publications Ordinance, 1963", 962), ("sch1:49", "Indian Volunteers Act, 1869", 962), ("sch1:51", "Indian Volunteers Act, 1869", 962), ("sch1:58A", "ACT-V-1908", 108), ("sch1:58A", "ACT-V-1908", 108), ("sch1:61", "ACT-XLV-1860", 652), ("sch1:75", "Registration Act, 1877", 962), ("sch1:77", "ACT-XLV-1860", 652), ("sch1:265I", "Evidence Act, 1872", 962), ("sch1:124", "ACT-XLV-1860", 652), ("sch1:159", "Registration Act, 1877", 962), ("sch1:178", "ACT-V-1908", 108), ("sch1:178", "ACT-V-1908", 108), ("sch1:178", "ACT-V-1908", 108), ("sch1:178", "ACT-V-1908", 108), ("sch1:544A", "Code of Criminal Procedure (West Pakistan Amendment) Act, 1963", 962), ("sch1:partI/1", "ACT-XLV-1860", 652)]
def instr_418_defRefs : List (String × String × Nat) :=
  []
def instr_418 : Instr :=
  { code := "ORD-XII-1972",
    title := "Law Reforms Ordinance, 1972",
    year := 1972,
    sections := instr_418_sections,
    defs := instr_418_defs,
    internalRefs := instr_418_internalRefs,
    externalRefs := instr_418_externalRefs,
    defRefs := instr_418_defRefs }
theorem instr_418_internal : internalFaults instr_418 = [] := by decide +kernel
theorem instr_418_omitted : omittedRefFaults instr_418 = [] := by decide +kernel
theorem instr_418_external : externalFaults statuteIndex instr_418 = [("body:3", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "Law Reforms (Amendment) Ordinance, 1972"), ("body:4", "Law Reforms (Amend- ment) Act, 1972"), ("body:5", "Law Reforms (Amendment) Ordinance, 1976"), ("sch1:36", "Sea Customs Act, 1878"), ("sch1:37", "West Pakistan Press and Publications Ordinance, 1963"), ("sch1:43", "Press and Registration of Books Act, 1867"), ("sch1:43", "West Pakistan Press and Publications Ordinance, 1963"), ("sch1:49", "Indian Volunteers Act, 1869"), ("sch1:51", "Indian Volunteers Act, 1869"), ("sch1:75", "Registration Act, 1877"), ("sch1:265I", "Evidence Act, 1872"), ("sch1:159", "Registration Act, 1877"), ("sch1:544A", "Code of Criminal Procedure (West Pakistan Amendment) Act, 1963")] := by decide +kernel
theorem instr_418_defrefs : defRefFaults instr_418 = [] := by decide +kernel

-- ACT-XVIII-1875: Law Reports Act, 1875
def instr_419_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_419_defs : List String :=
  []
def instr_419_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:7", "6", 5)]
def instr_419_externalRefs : List (String × String × Nat) :=
  []
def instr_419_defRefs : List (String × String × Nat) :=
  []
def instr_419 : Instr :=
  { code := "ACT-XVIII-1875",
    title := "Law Reports Act, 1875",
    year := 1875,
    sections := instr_419_sections,
    defs := instr_419_defs,
    internalRefs := instr_419_internalRefs,
    externalRefs := instr_419_externalRefs,
    defRefs := instr_419_defRefs }
theorem instr_419_internal : internalFaults instr_419 = [] := by decide +kernel
theorem instr_419_omitted : omittedRefFaults instr_419 = [] := by decide +kernel
theorem instr_419_external : externalFaults statuteIndex instr_419 = [] := by decide +kernel
theorem instr_419_defrefs : defRefFaults instr_419 = [] := by decide +kernel

-- ACT-XV-1874: Laws Local Extent Act, 1874
def instr_420_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Scheduled Districts"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(k)"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "sch6", label := "partI", omitted := false, subs := [] },
   { ctx := "sch6", label := "partII", omitted := false, subs := [] },
   { ctx := "sch6", label := "partIII", omitted := false, subs := [] }]
def instr_420_defs : List String :=
  ["Scheduled Districts"]
def instr_420_internalRefs : List (String × String × Nat) :=
  []
def instr_420_externalRefs : List (String × String × Nat) :=
  []
def instr_420_defRefs : List (String × String × Nat) :=
  []
def instr_420 : Instr :=
  { code := "ACT-XV-1874",
    title := "Laws Local Extent Act, 1874",
    year := 1874,
    sections := instr_420_sections,
    defs := instr_420_defs,
    internalRefs := instr_420_internalRefs,
    externalRefs := instr_420_externalRefs,
    defRefs := instr_420_defRefs }
theorem instr_420_internal : internalFaults instr_420 = [] := by decide +kernel
theorem instr_420_omitted : omittedRefFaults instr_420 = [] := by decide +kernel
theorem instr_420_external : externalFaults statuteIndex instr_420 = [] := by decide +kernel
theorem instr_420_defrefs : defRefFaults instr_420 = [] := by decide +kernel

-- ACT-XII-2023: Lawyers Welfare and Protection Act, 2023
def instr_421_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "def:act of violence", "def:Code", "def:Court", "def:Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_421_defs : List String :=
  ["act of violence", "Code", "Court", "Government"]
def instr_421_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:3", "2", 1), ("body:9", "2", 1)]
def instr_421_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 423), ("body:2", "ACT-XXXV-1973", 423), ("body:2", "ACT-V-1898", 109), ("body:2", "PO-X-1984", 755), ("body:2", "ACT-XXXV-1973", 423), ("body:2", "ACT-XLV-1860", 652)]
def instr_421_defRefs : List (String × String × Nat) :=
  []
def instr_421 : Instr :=
  { code := "ACT-XII-2023",
    title := "Lawyers Welfare and Protection Act, 2023",
    year := 2023,
    sections := instr_421_sections,
    defs := instr_421_defs,
    internalRefs := instr_421_internalRefs,
    externalRefs := instr_421_externalRefs,
    defRefs := instr_421_defRefs }
theorem instr_421_internal : internalFaults instr_421 = [] := by decide +kernel
theorem instr_421_omitted : omittedRefFaults instr_421 = [] := by decide +kernel
theorem instr_421_external : externalFaults statuteIndex instr_421 = [] := by decide +kernel
theorem instr_421_defrefs : defRefFaults instr_421 = [] := by decide +kernel

-- ACT-XVI-2020: Legal Aid and Justice Authority Act, 2020
def instr_422_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "def:applicant", "def:Authority", "def:Board", "def:Chairperson", "def:Court", "def:Director-General", "def:Free Representation Unit", "def:Government", "def:legal aid", "def:member", "def:panel", "def:prescribed", "def:rules", "def:Secretary", "def:volunteer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_422_defs : List String :=
  ["applicant", "Authority", "Board", "Chairperson", "Court", "Director-General", "Free Representation Unit", "Government", "legal aid", "member", "panel", "prescribed", "rules", "Secretary", "volunteer"]
def instr_422_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "11", 10), ("body:8", "11", 10)]
def instr_422_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XXXV-1973", 423), ("body:15", "ACT-XLV-1860", 652), ("body:26", "Women in Distress and Detention Fund Act, 1996", 962)]
def instr_422_defRefs : List (String × String × Nat) :=
  []
def instr_422 : Instr :=
  { code := "ACT-XVI-2020",
    title := "Legal Aid and Justice Authority Act, 2020",
    year := 2020,
    sections := instr_422_sections,
    defs := instr_422_defs,
    internalRefs := instr_422_internalRefs,
    externalRefs := instr_422_externalRefs,
    defRefs := instr_422_defRefs }
theorem instr_422_internal : internalFaults instr_422 = [] := by decide +kernel
theorem instr_422_omitted : omittedRefFaults instr_422 = [] := by decide +kernel
theorem instr_422_external : externalFaults statuteIndex instr_422 = [("body:26", "Women in Distress and Detention Fund Act, 1996")] := by decide +kernel
theorem instr_422_defrefs : defRefFaults instr_422 = [] := by decide +kernel

-- ACT-XXI-1926: Legal Practitioners (Fees) Act, 1926
def instr_423_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Legal practitioner"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_423_defs : List String :=
  ["Legal practitioner"]
def instr_423_internalRefs : List (String × String × Nat) :=
  []
def instr_423_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 423)]
def instr_423_defRefs : List (String × String × Nat) :=
  []
def instr_423 : Instr :=
  { code := "ACT-XXI-1926",
    title := "Legal Practitioners (Fees) Act, 1926",
    year := 1926,
    sections := instr_423_sections,
    defs := instr_423_defs,
    internalRefs := instr_423_internalRefs,
    externalRefs := instr_423_externalRefs,
    defRefs := instr_423_defRefs }
theorem instr_423_internal : internalFaults instr_423 = [] := by decide +kernel
theorem instr_423_omitted : omittedRefFaults instr_423 = [] := by decide +kernel
theorem instr_423_external : externalFaults statuteIndex instr_423 = [] := by decide +kernel
theorem instr_423_defrefs : defRefFaults instr_423 = [] := by decide +kernel

-- ACT-XXXV-1973: Legal Practitioners and Bar Councils Act, 1973
def instr_424_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "1A", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(kk)", "cl:(l)", "cl:(m)", "scl:(ii)", "cl:(n)", "cl:(o)", "def:advocate", "def:Bar Council", "def:common roll", "def:Islamabad Bar Council", "def:legal practitioner", "def:Pakistan Bar Council", "def:prescribed", "def:Provincial Bar Council", "def:revenue office", "def:roll", "def:roll of group of districts", "def:subordinate court", "def:tout"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(la)", "cl:(lb)", "cl:(lc)", "cl:(ld)", "cl:(le)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2A)", "ss:(3)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(cc)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "28A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39A", omitted := false, subs := [] },
   { ctx := "body", label := "39B", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "39C", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "prov", "ss:(4A)", "ss:(5)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "46A", omitted := true, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(la)", "cl:(lb)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "prov"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(ma)", "cl:(n)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "59A", omitted := true, subs := [] },
   { ctx := "body", label := "59B", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "64", omitted := true, subs := [] },
   { ctx := "body", label := "65", omitted := true, subs := [] },
   { ctx := "body", label := "66", omitted := true, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := true, subs := [] }]
def instr_424_defs : List String :=
  ["advocate", "Bar Council", "common roll", "Islamabad Bar Council", "legal practitioner", "Pakistan Bar Council", "prescribed", "Provincial Bar Council", "revenue office", "roll", "roll of group of districts", "subordinate court", "tout"]
def instr_424_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 14), ("body:5B", "55", 66), ("body:5C", "5B", 7), ("body:11C", "11B", 16), ("body:14", "11", 14), ("body:16", "11", 14), ("body:25", "24", 30), ("body:34", "17", 23), ("body:34", "25", 31), ("body:34", "24", 30), ("body:34", "23", 29), ("body:35", "23", 29), ("body:35", "24", 30), ("body:35", "25", 31), ("body:37", "23", 29), ("body:37", "24", 30), ("body:37", "25", 31), ("body:39", "35", 42), ("body:39A", "28A", 35), ("body:39B", "39A", 47), ("body:39B", "58", 69), ("body:39C", "39A", 47), ("body:39C", "39B", 48), ("body:39C", "39A", 47), ("body:39C", "39B", 48), ("body:43", "41", 51), ("body:43", "41", 51), ("body:46", "43", 53), ("body:46", "43", 53), ("body:47", "43", 53), ("body:48", "46", 56), ("body:48", "47", 58), ("body:50", "47", 58), ("body:50", "48", 59), ("body:51", "45", 55), ("body:54", "41", 51), ("body:54", "41", 51), ("body:54", "41", 51), ("body:61", "34", 41), ("body:62", "34", 41)]
def instr_424_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-IX-1908", 431), ("body:18", "ORD-X-1961", 87), ("body:26", "Government of India Act, 1935", 962), ("body:26", "Government of India Act, 1935", 962), ("body:45", "ACT-V-1908", 108), ("body:45", "ACT-XLV-1860", 652), ("body:45", "ACT-V-1898", 109), ("body:49", "ACT-IX-1908", 431), ("body:49", "ACT-IX-1908", 431), ("body:63", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:63", "Legal Practitioners and Bar Councils Act, 1965", 962), ("body:68", "Legal Practitioners Act, 1879", 962)]
def instr_424_defRefs : List (String × String × Nat) :=
  []
def instr_424 : Instr :=
  { code := "ACT-XXXV-1973",
    title := "Legal Practitioners and Bar Councils Act, 1973",
    year := 1973,
    sections := instr_424_sections,
    defs := instr_424_defs,
    internalRefs := instr_424_internalRefs,
    externalRefs := instr_424_externalRefs,
    defRefs := instr_424_defRefs }
theorem instr_424_internal : internalFaults instr_424 = [] := by decide +kernel
theorem instr_424_omitted : omittedRefFaults instr_424 = [] := by decide +kernel
theorem instr_424_external : externalFaults statuteIndex instr_424 = [("body:26", "Government of India Act, 1935"), ("body:26", "Government of India Act, 1935"), ("body:63", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:63", "Legal Practitioners and Bar Councils Act, 1965"), ("body:68", "Legal Practitioners Act, 1879")] := by decide +kernel
theorem instr_424_defrefs : defRefFaults instr_424 = [] := by decide +kernel

-- ACT-XII-1855: Legal Representatives´ Suits Act, 1855
def instr_425_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov"] }]
def instr_425_defs : List String :=
  []
def instr_425_internalRefs : List (String × String × Nat) :=
  []
def instr_425_externalRefs : List (String × String × Nat) :=
  []
def instr_425_defRefs : List (String × String × Nat) :=
  []
def instr_425 : Instr :=
  { code := "ACT-XII-1855",
    title := "Legal Representatives´ Suits Act, 1855",
    year := 1855,
    sections := instr_425_sections,
    defs := instr_425_defs,
    internalRefs := instr_425_internalRefs,
    externalRefs := instr_425_externalRefs,
    defRefs := instr_425_defRefs }
theorem instr_425_internal : internalFaults instr_425 = [] := by decide +kernel
theorem instr_425_omitted : omittedRefFaults instr_425 = [] := by decide +kernel
theorem instr_425_external : externalFaults statuteIndex instr_425 = [] := by decide +kernel
theorem instr_425_defrefs : defRefFaults instr_425 = [] := by decide +kernel

-- ORD-XXII-1977: Legal Tender (Inscribed Notes) Ordinance, 1977
def instr_426_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] }]
def instr_426_defs : List String :=
  []
def instr_426_internalRefs : List (String × String × Nat) :=
  []
def instr_426_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 833), ("body:3", "ACT-XXXIII-1956", 833)]
def instr_426_defRefs : List (String × String × Nat) :=
  []
def instr_426 : Instr :=
  { code := "ORD-XXII-1977",
    title := "Legal Tender (Inscribed Notes) Ordinance, 1977",
    year := 1977,
    sections := instr_426_sections,
    defs := instr_426_defs,
    internalRefs := instr_426_internalRefs,
    externalRefs := instr_426_externalRefs,
    defRefs := instr_426_defRefs }
theorem instr_426_internal : internalFaults instr_426 = [] := by decide +kernel
theorem instr_426_omitted : omittedRefFaults instr_426 = [] := by decide +kernel
theorem instr_426_external : externalFaults statuteIndex instr_426 = [] := by decide +kernel
theorem instr_426_defrefs : defRefFaults instr_426 = [] := by decide +kernel

-- ACT-III-1898: Lepers Act, 1898
def instr_427_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "def:leper", "def:pauper leper", "def:leper asylum", "def:Board"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_427_defs : List String :=
  ["leper", "pauper leper", "leper asylum", "Board"]
def instr_427_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "5", 4), ("body:4", "16", 15), ("body:5", "3", 2), ("body:6", "3", 2), ("body:7", "2", 1), ("body:7", "2", 1), ("body:8", "3", 2), ("body:9", "3", 2), ("body:10", "3", 2), ("body:11", "3", 2), ("body:11", "9", 8)]
def instr_427_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 109)]
def instr_427_defRefs : List (String × String × Nat) :=
  []
def instr_427 : Instr :=
  { code := "ACT-III-1898",
    title := "Lepers Act, 1898",
    year := 1898,
    sections := instr_427_sections,
    defs := instr_427_defs,
    internalRefs := instr_427_internalRefs,
    externalRefs := instr_427_externalRefs,
    defRefs := instr_427_defRefs }
theorem instr_427_internal : internalFaults instr_427 = [] := by decide +kernel
theorem instr_427_omitted : omittedRefFaults instr_427 = [] := by decide +kernel
theorem instr_427_external : externalFaults statuteIndex instr_427 = [] := by decide +kernel
theorem instr_427_defrefs : defRefFaults instr_427 = [] := by decide +kernel

-- ACT-VI-2020: Letters of Administration and Succession Certificates Act, 2020
def instr_428_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Authority", "def:factual controversy", "def:Government", "def:legal heir", "def:Ordinance", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "expl", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_428_defs : List String :=
  ["Authority", "factual controversy", "Government", "legal heir", "Ordinance", "prescribed", "rules"]
def instr_428_internalRefs : List (String × String × Nat) :=
  []
def instr_428_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-2000", 502), ("body:5", "ACT-XXXIX-1925", 838), ("body:6", "ACT-XXXIX-1925", 838)]
def instr_428_defRefs : List (String × String × Nat) :=
  []
def instr_428 : Instr :=
  { code := "ACT-VI-2020",
    title := "Letters of Administration and Succession Certificates Act, 2020",
    year := 2020,
    sections := instr_428_sections,
    defs := instr_428_defs,
    internalRefs := instr_428_internalRefs,
    externalRefs := instr_428_externalRefs,
    defRefs := instr_428_defRefs }
theorem instr_428_internal : internalFaults instr_428 = [] := by decide +kernel
theorem instr_428_omitted : omittedRefFaults instr_428 = [] := by decide +kernel
theorem instr_428_external : externalFaults statuteIndex instr_428 = [] := by decide +kernel
theorem instr_428_defrefs : defRefFaults instr_428 = [] := by decide +kernel

-- PO-10-1972: Life Insurance (Nationalisation) Order, 1972
def instr_429_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Act", "def:assets", "def:composite insurer", "def:Corporation", "def:Director", "def:persons vested with the management", "def:specified date", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl", "ss:(5)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(7)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "prov"] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/i", omitted := false, subs := ["scl:(ii)", "prov"] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/7", omitted := false, subs := [] }]
def instr_429_defs : List String :=
  ["Act", "assets", "composite insurer", "Corporation", "Director", "persons vested with the management", "specified date", "Tribunal"]
def instr_429_internalRefs : List (String × String × Nat) :=
  []
def instr_429_externalRefs : List (String × String × Nat) :=
  [("body:2", "Insurance Act, 1938", 962), ("body:41", "Income-Tax Ordinance 1979", 962)]
def instr_429_defRefs : List (String × String × Nat) :=
  []
def instr_429 : Instr :=
  { code := "PO-10-1972",
    title := "Life Insurance (Nationalisation) Order, 1972",
    year := 1972,
    sections := instr_429_sections,
    defs := instr_429_defs,
    internalRefs := instr_429_internalRefs,
    externalRefs := instr_429_externalRefs,
    defRefs := instr_429_defRefs }
theorem instr_429_internal : internalFaults instr_429 = [] := by decide +kernel
theorem instr_429_omitted : omittedRefFaults instr_429 = [] := by decide +kernel
theorem instr_429_external : externalFaults statuteIndex instr_429 = [("body:2", "Insurance Act, 1938"), ("body:41", "Income-Tax Ordinance 1979")] := by decide +kernel
theorem instr_429_defrefs : defRefFaults instr_429 = [] := by decide +kernel

-- ACT-XVII-1927: Lighthouse Act, 1927
def instr_430_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:district", "def:general lighthouse", "def:lighthouse", "def:local lighthouse", "def:local lighthouse authority", "def:owner", "def:port"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := true, subs := [] }]
def instr_430_defs : List String :=
  ["district", "general lighthouse", "lighthouse", "local lighthouse", "local lighthouse authority", "owner", "port"]
def instr_430_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:7", "6", 5), ("body:16", "13", 12), ("body:16", "15", 14), ("body:17", "16", 15), ("body:21", "20", 19)]
def instr_430_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-XV-1908", 695), ("body:2", "Merchant Shipping Act, 1923", 962), ("body:12", "Merchant Shipping Act, 1894", 962), ("body:12", "Merchant Shipping Act, 1894", 962)]
def instr_430_defRefs : List (String × String × Nat) :=
  []
def instr_430 : Instr :=
  { code := "ACT-XVII-1927",
    title := "Lighthouse Act, 1927",
    year := 1927,
    sections := instr_430_sections,
    defs := instr_430_defs,
    internalRefs := instr_430_internalRefs,
    externalRefs := instr_430_externalRefs,
    defRefs := instr_430_defRefs }
theorem instr_430_internal : internalFaults instr_430 = [] := by decide +kernel
theorem instr_430_omitted : omittedRefFaults instr_430 = [] := by decide +kernel
theorem instr_430_external : externalFaults statuteIndex instr_430 = [("body:2", "Merchant Shipping Act, 1923"), ("body:12", "Merchant Shipping Act, 1894"), ("body:12", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_430_defrefs : defRefFaults instr_430 = [] := by decide +kernel

-- ACT-XVIII-1965: Limitation (Emergency and War Conditions) Act, 1965
def instr_431_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:affected area", "def:enemy subject", "def:enemy territory", "def:period of limitation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] }]
def instr_431_defs : List String :=
  ["affected area", "enemy subject", "enemy territory", "period of limitation"]
def instr_431_internalRefs : List (String × String × Nat) :=
  []
def instr_431_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1908", 431), ("body:3", "ACT-IX-1908", 431), ("body:4", "ACT-IX-1908", 431)]
def instr_431_defRefs : List (String × String × Nat) :=
  []
def instr_431 : Instr :=
  { code := "ACT-XVIII-1965",
    title := "Limitation (Emergency and War Conditions) Act, 1965",
    year := 1965,
    sections := instr_431_sections,
    defs := instr_431_defs,
    internalRefs := instr_431_internalRefs,
    externalRefs := instr_431_externalRefs,
    defRefs := instr_431_defRefs }
theorem instr_431_internal : internalFaults instr_431 = [] := by decide +kernel
theorem instr_431_omitted : omittedRefFaults instr_431 = [] := by decide +kernel
theorem instr_431_external : externalFaults statuteIndex instr_431 = [] := by decide +kernel
theorem instr_431_defrefs : defRefFaults instr_431 = [] := by decide +kernel

-- ACT-IX-1908: Limitation Act, 1908
def instr_432_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "def:applicant", "def:bond", "def:defendant", "def:easement", "def:foreign country", "def:plaintiff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := true, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "32", omitted := true, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/11A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/d", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "partIV/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/24", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/26", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIV/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/32", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/33", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/34", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/35", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV/36", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/37", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/38", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/39", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/40", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/41", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/42", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/43", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/361", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/44", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/47", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/48", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/48A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/48B", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/49", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/50", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/51", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/52", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/53", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/54", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/55", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/56", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/57", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/58", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/59", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/60", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/61", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/62", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/63", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/64", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/64A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/65", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/66", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/67", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/68", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/69", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/70", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/71", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/72", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/73", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/74", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/75", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/76", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/77", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/78", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/79", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/80", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/81", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/82", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/83", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/84", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/85", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/86", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch1", label := "partVI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/87", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/88", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/89", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/90", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/91", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/92", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/93", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/94", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/95", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/96", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/97", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/98", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/99", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/100", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/101", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/102", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/103", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/104", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/105", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/106", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP/107", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP/108", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP/109", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP/110", omitted := false, subs := [] },
   { ctx := "sch1", label := "partNERSHIP/112", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/113", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/114", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVI/115", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII/116", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII/117", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII/118", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII/119", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVII/120", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/121", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/122", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/123", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/124", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/125", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/126", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/127", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/128", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/129", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/130", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/131", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/132", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "partVIII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/134", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/134A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/134B", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/134C", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/135", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/136", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/137", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/138", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/139", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/140", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/141", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/142", omitted := false, subs := [] },
   { ctx := "sch1", label := "partVIII/143", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIX", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIX/145", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIX", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIX/146", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIX/146A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/147", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/148", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/149", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/150", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/151", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/152", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/153", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/154", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/155", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/156", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/157", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/158", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/159", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/160", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/161", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/162", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/163", omitted := false, subs := [] },
   { ctx := "sch1", label := "partX/164", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/165", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/166", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/167", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/168", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/169", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/170", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/171", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/172", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/173", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/174", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/175", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/176", omitted := false, subs := [] },
   { ctx := "sch1", label := "partE/177", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY/178", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY/179", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY/180", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY/181", omitted := false, subs := [] },
   { ctx := "sch1", label := "partY/183", omitted := false, subs := [] }]
def instr_432_defs : List String :=
  ["applicant", "bond", "defendant", "easement", "foreign country", "plaintiff"]
def instr_432_internalRefs : List (String × String × Nat) :=
  [("body:1", "31", 30), ("body:3", "4", 3), ("body:3", "25", 24), ("body:8", "6", 5), ("body:8", "7", 6), ("body:8", "6", 5), ("body:8", "6", 5), ("body:8", "6", 5), ("body:21", "19", 18), ("body:21", "20", 19), ("body:29", "3", 2), ("body:29", "4", 3), ("body:29", "9", 8), ("body:29", "18", 17), ("body:29", "22", 21), ("body:29", "26", 25), ("body:29", "27", 26), ("body:29", "2", 1), ("sch1:partVI/43", "360", 262)]
def instr_432_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXVI-1881", 548), ("body:2", "ACT-XXVI-1881", 548), ("body:6", "ACT-V-1908", 108), ("body:29", "ACT-V-1882", 195), ("sch1:partI/1", "ACT-XXIII-1863", 899), ("sch1:partIV/5", "ACT-V-1908", 108), ("sch1:partIV/1", "ACT-V-1908", 108), ("sch1:partIV", "ACT-V-1908", 108), ("sch1:partIV/20", "ACT-XII-1855", 424), ("sch1:partIV/21", "ACT-XIII-1855", 241), ("sch1:partVI/47", "ACT-V-1898", 109), ("sch1:partVI/64A", "ACT-V-1908", 108), ("sch1:partVII/117", "ACT-V-1908", 108), ("sch1:partX/154", "ACT-V-1898", 109), ("sch1:partX/159", "ACT-V-1908", 108), ("sch1:partY/181", "ACT-V-1908", 108)]
def instr_432_defRefs : List (String × String × Nat) :=
  []
def instr_432 : Instr :=
  { code := "ACT-IX-1908",
    title := "Limitation Act, 1908",
    year := 1908,
    sections := instr_432_sections,
    defs := instr_432_defs,
    internalRefs := instr_432_internalRefs,
    externalRefs := instr_432_externalRefs,
    defRefs := instr_432_defRefs }
theorem instr_432_internal : internalFaults instr_432 = [("sch1:partVI/43", "360")] := by decide +kernel
theorem instr_432_omitted : omittedRefFaults instr_432 = [("body:1", "31")] := by decide +kernel
theorem instr_432_external : externalFaults statuteIndex instr_432 = [] := by decide +kernel
theorem instr_432_defrefs : defRefFaults instr_432 = [] := by decide +kernel

-- ACT-XV-2017: Limited Liability Partnership Act, 2017
def instr_433_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(2)", "def:advocate", "def:Appellate Bench", "def:body corporate", "def:business", "def:chartered accountant", "def:Commission", "def:cost and management accountant", "def:Court", "def:designated partner", "def:financial year", "def:foreign limited liability partnership", "def:limited liability partnership", "def:limited liability partnership agreement", "def:Ordinance", "def:prescribed", "def:Registrar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "partNERSHIP", omitted := false, subs := [] },
   { ctx := "sch2", label := "partNERSHIP/11", omitted := false, subs := [] },
   { ctx := "sch2", label := "partNERSHIP/12", omitted := false, subs := [] },
   { ctx := "sch2", label := "partNERSHIP/13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partNERSHIP/14", omitted := false, subs := [] },
   { ctx := "sch2", label := "partNERSHIP/15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "partNERSHIP/16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch3", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
   { ctx := "sch3", label := "9", omitted := false, subs := [] },
   { ctx := "sch3", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch3", label := "11", omitted := false, subs := [] },
   { ctx := "sch3", label := "12", omitted := false, subs := [] },
   { ctx := "sch3", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch3", label := "14", omitted := false, subs := [] },
   { ctx := "sch3", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] }]
def instr_433_defs : List String :=
  ["advocate", "Appellate Bench", "body corporate", "business", "chartered accountant", "Commission", "cost and management accountant", "Court", "designated partner", "financial year", "foreign limited liability partnership", "limited liability partnership", "limited liability partnership agreement", "Ordinance", "prescribed", "Registrar"]
def instr_433_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:7", "5", 4), ("body:7", "5", 4), ("body:11", "8", 7), ("body:11", "9", 8), ("body:11", "10", 9), ("body:16", "15", 14), ("body:16", "15", 14), ("body:45", "44", 44), ("body:45", "44", 44), ("body:46", "44", 44), ("body:49", "48", 48)]
def instr_433_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 423), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ORD-X-1961", 87), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ACT-XIV-1966", 133), ("body:2", "ACT-IX-1932", 674), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XLII-1997", 801), ("body:32", "ACT-IX-1932", 674), ("body:41", "ACT-XLII-1997", 801), ("body:46", "ACT-V-1908", 108), ("body:46", "ACT-XLV-1860", 652), ("body:46", "ACT-V-1908", 108), ("body:46", "ACT-XLV-1860", 652), ("body:48", "ACT-XLII-1997", 801), ("body:49", "ACT-XLII-1997", 801), ("body:49", "ACT-V-1908", 108), ("body:49", "ACT-V-1908", 108), ("body:50", "ACT-V-1898", 109), ("sch2:3", "ACT-IX-1932", 674), ("sch2:6", "ACT-IX-1932", 674), ("sch3:1", "Companies Ordinance, 1984", 962), ("sch3:3", "Companies Ordinance, 1984", 962)]
def instr_433_defRefs : List (String × String × Nat) :=
  [("body:38", "limited liability partnership", 11), ("body:38", "limited liability partnership", 11)]
def instr_433 : Instr :=
  { code := "ACT-XV-2017",
    title := "Limited Liability Partnership Act, 2017",
    year := 2017,
    sections := instr_433_sections,
    defs := instr_433_defs,
    internalRefs := instr_433_internalRefs,
    externalRefs := instr_433_externalRefs,
    defRefs := instr_433_defRefs }
theorem instr_433_internal : internalFaults instr_433 = [] := by decide +kernel
theorem instr_433_omitted : omittedRefFaults instr_433 = [] := by decide +kernel
theorem instr_433_external : externalFaults statuteIndex instr_433 = [("body:2", "Companies Ordinance, 1984"), ("sch3:1", "Companies Ordinance, 1984"), ("sch3:3", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_433_defrefs : defRefFaults instr_433 = [] := by decide +kernel

-- ORD-CIII-2002: Listed Companies (Substantial Acquisition of Voting Shares and Takes-Overs) Ordinance, 2002
def instr_434_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "def:acquirer", "def:Commission", "def:control", "def:financial institution", "def:listed company", "def:manager to the offer", "def:offer period", "def:person acting in concert", "def:prescribed", "def:public announcement", "def:public offer", "def:relative", "def:voting shares", "def:target company"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "expl", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "expl", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)", "ss:(8)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)"] },
   { ctx := "body", label := "29B", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_434_defs : List String :=
  ["acquirer", "Commission", "control", "financial institution", "listed company", "manager to the offer", "offer period", "person acting in concert", "prescribed", "public announcement", "public offer", "relative", "voting shares", "target company"]
def instr_434_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "5", 4), ("body:2", "6", 5), ("body:2", "8", 7), ("body:5", "4", 3), ("body:8", "5", 4), ("body:8", "6", 5), ("body:8", "9", 8), ("body:8", "5", 4), ("body:8", "6", 5), ("body:13", "20", 19), ("body:14", "13", 12), ("body:15", "19", 18), ("body:15", "9", 8), ("body:16", "19", 18), ("body:17", "19", 18), ("body:20", "19", 18), ("body:22", "21", 20), ("body:26", "18", 17)]
def instr_434_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:2", "ORD-LVII-1962", 49), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:3", "ORD-LII-2000", 721), ("body:14", "Companies Ordinance, 1984", 962), ("body:14", "Companies Ordinance, 1984", 962), ("body:27", "ACT-XLII-1997", 801), ("body:30", "Companies Ordinance, 1984", 962)]
def instr_434_defRefs : List (String × String × Nat) :=
  []
def instr_434 : Instr :=
  { code := "ORD-CIII-2002",
    title := "Listed Companies (Substantial Acquisition of Voting Shares and Takes-Overs) Ordinance, 2002",
    year := 2002,
    sections := instr_434_sections,
    defs := instr_434_defs,
    internalRefs := instr_434_internalRefs,
    externalRefs := instr_434_externalRefs,
    defRefs := instr_434_defRefs }
theorem instr_434_internal : internalFaults instr_434 = [] := by decide +kernel
theorem instr_434_omitted : omittedRefFaults instr_434 = [] := by decide +kernel
theorem instr_434_external : externalFaults statuteIndex instr_434 = [("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:30", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_434_defrefs : defRefFaults instr_434 = [] := by decide +kernel

-- ORD-XXVII-1985: Literacy Ordinance, 1985
def instr_435_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:literate person", "def:driving licence", "def:arms licence", "def:authority"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_435_defs : List String :=
  ["literate person", "driving licence", "arms licence", "authority"]
def instr_435_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_435_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XX-1974", 675), ("body:2", "ORD-XIX-1965", 738), ("body:2", "ORD-XX-1965", 583)]
def instr_435_defRefs : List (String × String × Nat) :=
  []
def instr_435 : Instr :=
  { code := "ORD-XXVII-1985",
    title := "Literacy Ordinance, 1985",
    year := 1985,
    sections := instr_435_sections,
    defs := instr_435_defs,
    internalRefs := instr_435_internalRefs,
    externalRefs := instr_435_externalRefs,
    defRefs := instr_435_defRefs }
theorem instr_435_internal : internalFaults instr_435 = [] := by decide +kernel
theorem instr_435_omitted : omittedRefFaults instr_435 = [] := by decide +kernel
theorem instr_435_external : externalFaults statuteIndex instr_435 = [] := by decide +kernel
theorem instr_435_defrefs : defRefFaults instr_435 = [] := by decide +kernel

-- ACT-XLII-1973: Loans for Agricultural, Commercial and Industrial Purposes Act, 1973
def instr_436_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "def:bank", "def:designated agency", "def:land", "def:Loans or advances", "def:pass book", "def:prescribed"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] }]
def instr_436_defs : List String :=
  ["bank", "designated agency", "land", "Loans or advances", "pass book", "prescribed"]
def instr_436_internalRefs : List (String × String × Nat) :=
  []
def instr_436_externalRefs : List (String × String × Nat) :=
  [("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:3", "ACT-XVII-1967", 926), ("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:3", "ACT-XVII-1967", 926), ("body:4", "ACT-I-1890", 781), ("body:5", "Land Reforms Regulation, 1972", 962)]
def instr_436_defRefs : List (String × String × Nat) :=
  []
def instr_436 : Instr :=
  { code := "ACT-XLII-1973",
    title := "Loans for Agricultural, Commercial and Industrial Purposes Act, 1973",
    year := 1973,
    sections := instr_436_sections,
    defs := instr_436_defs,
    internalRefs := instr_436_internalRefs,
    externalRefs := instr_436_externalRefs,
    defRefs := instr_436_defRefs }
theorem instr_436_internal : internalFaults instr_436 = [] := by decide +kernel
theorem instr_436_omitted : omittedRefFaults instr_436 = [] := by decide +kernel
theorem instr_436_external : externalFaults statuteIndex instr_436 = [("body:3", "Banking Tribunals Ordinance, 1984"), ("body:3", "Banking Tribunals Ordinance, 1984"), ("body:5", "Land Reforms Regulation, 1972")] := by decide +kernel
theorem instr_436_defrefs : defRefFaults instr_436 = [] := by decide +kernel

-- ACT-IX-1914: Local Authorities Loans Act, 1914
def instr_437_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:local authority", "def:prescribed", "def:work", "def:the appropriate Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] }]
def instr_437_defs : List String :=
  ["local authority", "prescribed", "work", "the appropriate Government"]
def instr_437_internalRefs : List (String × String × Nat) :=
  []
def instr_437_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XXXIII-1956", 833)]
def instr_437_defRefs : List (String × String × Nat) :=
  []
def instr_437 : Instr :=
  { code := "ACT-IX-1914",
    title := "Local Authorities Loans Act, 1914",
    year := 1914,
    sections := instr_437_sections,
    defs := instr_437_defs,
    internalRefs := instr_437_internalRefs,
    externalRefs := instr_437_externalRefs,
    defRefs := instr_437_defRefs }
theorem instr_437_internal : internalFaults instr_437 = [] := by decide +kernel
theorem instr_437_omitted : omittedRefFaults instr_437 = [] := by decide +kernel
theorem instr_437_external : externalFaults statuteIndex instr_437 = [] := by decide +kernel
theorem instr_437_defrefs : defRefFaults instr_437 = [] := by decide +kernel

-- ACT-I-1919: Local Authorities Pensions and Gratuities Act, 1919
def instr_438_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:officer"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] }]
def instr_438_defs : List String :=
  ["officer"]
def instr_438_internalRefs : List (String × String × Nat) :=
  []
def instr_438_externalRefs : List (String × String × Nat) :=
  []
def instr_438_defRefs : List (String × String × Nat) :=
  []
def instr_438 : Instr :=
  { code := "ACT-I-1919",
    title := "Local Authorities Pensions and Gratuities Act, 1919",
    year := 1919,
    sections := instr_438_sections,
    defs := instr_438_defs,
    internalRefs := instr_438_internalRefs,
    externalRefs := instr_438_externalRefs,
    defRefs := instr_438_defRefs }
theorem instr_438_internal : internalFaults instr_438 = [] := by decide +kernel
theorem instr_438_omitted : omittedRefFaults instr_438 = [] := by decide +kernel
theorem instr_438_external : externalFaults statuteIndex instr_438 = [] := by decide +kernel
theorem instr_438_defrefs : defRefFaults instr_438 = [] := by decide +kernel

-- ACT-XVIII-1921: Maintenance Orders Enforcement Act, 1921
def instr_439_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Court of summary jurisdiction", "def:dependants", "def:maintenance order", "def:prescribed", "def:Proper authority", "def:reciprocating territory"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_439_defs : List String :=
  ["Court of summary jurisdiction", "dependants", "maintenance order", "prescribed", "Proper authority", "reciprocating territory"]
def instr_439_internalRefs : List (String × String × Nat) :=
  []
def instr_439_externalRefs : List (String × String × Nat) :=
  []
def instr_439_defRefs : List (String × String × Nat) :=
  []
def instr_439 : Instr :=
  { code := "ACT-XVIII-1921",
    title := "Maintenance Orders Enforcement Act, 1921",
    year := 1921,
    sections := instr_439_sections,
    defs := instr_439_defs,
    internalRefs := instr_439_internalRefs,
    externalRefs := instr_439_externalRefs,
    defRefs := instr_439_defRefs }
theorem instr_439_internal : internalFaults instr_439 = [] := by decide +kernel
theorem instr_439_omitted : omittedRefFaults instr_439 = [] := by decide +kernel
theorem instr_439_external : externalFaults statuteIndex instr_439 = [] := by decide +kernel
theorem instr_439_defrefs : defRefFaults instr_439 = [] := by decide +kernel

-- ACT-IX-1875: Majority Act, 1875
def instr_440_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_440_defs : List String :=
  []
def instr_440_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_440_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1908", 108), ("body:3", "ACT-XXXIX-1925", 838)]
def instr_440_defRefs : List (String × String × Nat) :=
  []
def instr_440 : Instr :=
  { code := "ACT-IX-1875",
    title := "Majority Act, 1875",
    year := 1875,
    sections := instr_440_sections,
    defs := instr_440_defs,
    internalRefs := instr_440_internalRefs,
    externalRefs := instr_440_externalRefs,
    defRefs := instr_440_defRefs }
theorem instr_440_internal : internalFaults instr_440 = [] := by decide +kernel
theorem instr_440_omitted : omittedRefFaults instr_440 = [] := by decide +kernel
theorem instr_440_external : externalFaults statuteIndex instr_440 = [] := by decide +kernel
theorem instr_440_defrefs : defRefFaults instr_440 = [] := by decide +kernel

-- ACT-LXIV-1975: Malaria Eradication Board (Repeal) Act, 1975
def instr_441_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] }]
def instr_441_defs : List String :=
  []
def instr_441_internalRefs : List (String × String × Nat) :=
  []
def instr_441_externalRefs : List (String × String × Nat) :=
  [("body:2", "Malaria Eradication Board Ordinance, 1961", 962)]
def instr_441_defRefs : List (String × String × Nat) :=
  []
def instr_441 : Instr :=
  { code := "ACT-LXIV-1975",
    title := "Malaria Eradication Board (Repeal) Act, 1975",
    year := 1975,
    sections := instr_441_sections,
    defs := instr_441_defs,
    internalRefs := instr_441_internalRefs,
    externalRefs := instr_441_externalRefs,
    defRefs := instr_441_defRefs }
theorem instr_441_internal : internalFaults instr_441 = [] := by decide +kernel
theorem instr_441_omitted : omittedRefFaults instr_441 = [] := by decide +kernel
theorem instr_441_external : externalFaults statuteIndex instr_441 = [("body:2", "Malaria Eradication Board Ordinance, 1961")] := by decide +kernel
theorem instr_441_defrefs : defRefFaults instr_441 = [] := by decide +kernel

-- ORD-II-1979: Managed Cement Establishments (Payment to Corporation) Ordinance, 1979
def instr_442_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Corporation", "def:unit"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] }]
def instr_442_defs : List String :=
  ["Corporation", "unit"]
def instr_442_internalRefs : List (String × String × Nat) :=
  []
def instr_442_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Economic Reforms Order, 1972", 962), ("body:2", "ACT-XXVIII-1974", 616), ("body:2", "ACT-VII-1975", 43), ("body:4", "Income-tax Ordinance, 1979", 962)]
def instr_442_defRefs : List (String × String × Nat) :=
  []
def instr_442 : Instr :=
  { code := "ORD-II-1979",
    title := "Managed Cement Establishments (Payment to Corporation) Ordinance, 1979",
    year := 1979,
    sections := instr_442_sections,
    defs := instr_442_defs,
    internalRefs := instr_442_internalRefs,
    externalRefs := instr_442_externalRefs,
    defRefs := instr_442_defRefs }
theorem instr_442_internal : internalFaults instr_442 = [] := by decide +kernel
theorem instr_442_omitted : omittedRefFaults instr_442 = [] := by decide +kernel
theorem instr_442_external : externalFaults statuteIndex instr_442 = [("body:2", "Companies Act, 1913"), ("body:2", "Economic Reforms Order, 1972"), ("body:4", "Income-tax Ordinance, 1979")] := by decide +kernel
theorem instr_442_defrefs : defRefFaults instr_442 = [] := by decide +kernel

-- ACT-V-1938: Manoeuvres, Field Firing and Artillery Practice Act, 1938
def instr_443_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:classification firing", "def:classification range", "def:field firing", "def:notified area"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_443_defs : List String :=
  ["classification firing", "classification range", "field firing", "notified area"]
def instr_443_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 13), ("body:3", "2", 1), ("body:5", "2", 1), ("body:6", "5", 4), ("body:6", "5", 4), ("body:7", "2", 1), ("body:8", "9", 8), ("body:9", "13", 13), ("body:10", "9", 8), ("body:10", "3", 2), ("body:10", "4", 3), ("body:10", "3", 2), ("body:10", "3", 2), ("body:11", "5", 4), ("body:11", "6", 5), ("body:11", "10A", 10), ("body:11", "13", 13), ("body:12", "9", 8), ("body:12", "10A", 10), ("body:13", "2", 1), ("body:13", "9", 8), ("body:13", "6", 5), ("body:13", "6", 5)]
def instr_443_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-1976", 29)]
def instr_443_defRefs : List (String × String × Nat) :=
  []
def instr_443 : Instr :=
  { code := "ACT-V-1938",
    title := "Manoeuvres, Field Firing and Artillery Practice Act, 1938",
    year := 1938,
    sections := instr_443_sections,
    defs := instr_443_defs,
    internalRefs := instr_443_internalRefs,
    externalRefs := instr_443_externalRefs,
    defRefs := instr_443_defRefs }
theorem instr_443_internal : internalFaults instr_443 = [] := by decide +kernel
theorem instr_443_omitted : omittedRefFaults instr_443 = [] := by decide +kernel
theorem instr_443_external : externalFaults statuteIndex instr_443 = [] := by decide +kernel
theorem instr_443_defrefs : defRefFaults instr_443 = [] := by decide +kernel

-- ACT-XXII-2018-2: Marine Insurance Act, 2018
def instr_444_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "def:Commission", "def:freight", "def:marine insurance", "def:maritime perils", "def:moveables", "def:policy", "def:ship"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(e)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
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
   { ctx := "sch1", label := "17", omitted := false, subs := [] }]
def instr_444_defs : List String :=
  ["Commission", "freight", "marine insurance", "maritime perils", "moveables", "policy", "ship"]
def instr_444_internalRefs : List (String × String × Nat) :=
  [("body:6", "7", 6), ("body:20", "19", 18), ("body:20", "19", 18)]
def instr_444_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:2", "Insurance Ordinance, 2000", 962), ("body:91", "ACT-IV-1882", 875), ("body:91", "ACT-IV-1882", 875), ("body:92", "ACT-IV-1882", 875)]
def instr_444_defRefs : List (String × String × Nat) :=
  []
def instr_444 : Instr :=
  { code := "ACT-XXII-2018-2",
    title := "Marine Insurance Act, 2018",
    year := 2018,
    sections := instr_444_sections,
    defs := instr_444_defs,
    internalRefs := instr_444_internalRefs,
    externalRefs := instr_444_externalRefs,
    defRefs := instr_444_defRefs }
theorem instr_444_internal : internalFaults instr_444 = [] := by decide +kernel
theorem instr_444_omitted : omittedRefFaults instr_444 = [] := by decide +kernel
theorem instr_444_external : externalFaults statuteIndex instr_444 = [("body:2", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_444_defrefs : defRefFaults instr_444 = [] := by decide +kernel

-- ACT-X-1994: Maritime Security Agency, Act, 1994
def instr_445_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "def:Agency", "def:Commanding Officer", "def:Director-General", "def:establishment", "def:maritime interests of Pakistan", "def:Maritime Zones", "def:member of the staff", "def:officer", "def:prescribed", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_445_defs : List String :=
  ["Agency", "Commanding Officer", "Director-General", "establishment", "maritime interests of Pakistan", "Maritime Zones", "member of the staff", "officer", "prescribed", "regulations", "rules"]
def instr_445_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "3", 2), ("body:15", "16", 15), ("body:15", "16", 15), ("body:15", "17", 16)]
def instr_445_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "ORD-XXXV-1961", 646), ("body:9", "ORD-XXXV-1961", 646), ("body:9", "ACT-XXXIX-1952", 584), ("body:9", "ACT-VI-1953", 578), ("body:9", "ACT-XIX-1923", 565), ("body:9", "ACT-LXXI-1973", 102), ("body:11", "ACT-IV-1969", 150), ("body:11", "ACT-XXXII-1975", 229), ("body:11", "ACT-V-1861", 689), ("body:11", "ACT-V-1898", 109), ("body:15", "Offences Against (Enforcement of Hudood) Ordinance, 1979", 962), ("body:15", "ORD-VII-1979", 562), ("body:15", "ORD-VIII-1979", 561), ("body:15", "ORD-XVIII-1980", 961), ("body:15", "PO-4-1979", 726), ("body:16", "ACT-XLV-1860", 652), ("body:16", "ACT-V-1898", 109), ("body:16", "ACT-XLV-1860", 652)]
def instr_445_defRefs : List (String × String × Nat) :=
  []
def instr_445 : Instr :=
  { code := "ACT-X-1994",
    title := "Maritime Security Agency, Act, 1994",
    year := 1994,
    sections := instr_445_sections,
    defs := instr_445_defs,
    internalRefs := instr_445_internalRefs,
    externalRefs := instr_445_externalRefs,
    defRefs := instr_445_defRefs }
theorem instr_445_internal : internalFaults instr_445 = [] := by decide +kernel
theorem instr_445_omitted : omittedRefFaults instr_445 = [] := by decide +kernel
theorem instr_445_external : externalFaults statuteIndex instr_445 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:15", "Offences Against (Enforcement of Hudood) Ordinance, 1979")] := by decide +kernel
theorem instr_445_defrefs : defRefFaults instr_445 = [] := by decide +kernel

-- ORD-LXXXIX-2002: Marketing Of Petroleum Products (Federal Control) (Repeal) Ordinance, 2002
def instr_446_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:Act", "def:Board", "def:Board of Directors", "def:Board of Management", "def:Companies Ordinance", "def:effective date", "def:Order", "def:PSO", "def:Managing Director", "def:Monopolies Ordinance"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)"] }]
def instr_446_defs : List String :=
  ["Act", "Board", "Board of Directors", "Board of Management", "Companies Ordinance", "effective date", "Order", "PSO", "Managing Director", "Monopolies Ordinance"]
def instr_446_internalRefs : List (String × String × Nat) :=
  [("body:1", "3", 2), ("body:1", "7", 6), ("body:2", "4", 3), ("body:2", "3", 2), ("body:4", "6", 5), ("body:5", "6", 5), ("body:5", "6", 5)]
def instr_446_externalRefs : List (String × String × Nat) :=
  [("body:2", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("body:2", "Privatisation Commission Ordinance, 2000", 962), ("body:3", "Privatisation Commission Ordinance, 2000", 962)]
def instr_446_defRefs : List (String × String × Nat) :=
  []
def instr_446 : Instr :=
  { code := "ORD-LXXXIX-2002",
    title := "Marketing Of Petroleum Products (Federal Control) (Repeal) Ordinance, 2002",
    year := 2002,
    sections := instr_446_sections,
    defs := instr_446_defs,
    internalRefs := instr_446_internalRefs,
    externalRefs := instr_446_externalRefs,
    defRefs := instr_446_defRefs }
theorem instr_446_internal : internalFaults instr_446 = [] := by decide +kernel
theorem instr_446_omitted : omittedRefFaults instr_446 = [] := by decide +kernel
theorem instr_446_external : externalFaults statuteIndex instr_446 = [("body:2", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("body:2", "Privatisation Commission Ordinance, 2000"), ("body:3", "Privatisation Commission Ordinance, 2000")] := by decide +kernel
theorem instr_446_defrefs : defRefFaults instr_446 = [] := by decide +kernel

-- ORD-III-1999: Marriage Functions (Ostentatious Displays) Ordinance, 1999
def instr_447_sections : List Section :=
  []
def instr_447_defs : List String :=
  []
def instr_447_internalRefs : List (String × String × Nat) :=
  []
def instr_447_externalRefs : List (String × String × Nat) :=
  []
def instr_447_defRefs : List (String × String × Nat) :=
  []
def instr_447 : Instr :=
  { code := "ORD-III-1999",
    title := "Marriage Functions (Ostentatious Displays) Ordinance, 1999",
    year := 1999,
    sections := instr_447_sections,
    defs := instr_447_defs,
    internalRefs := instr_447_internalRefs,
    externalRefs := instr_447_externalRefs,
    defRefs := instr_447_defRefs }
theorem instr_447_internal : internalFaults instr_447 = [] := by decide +kernel
theorem instr_447_omitted : omittedRefFaults instr_447 = [] := by decide +kernel
theorem instr_447_external : externalFaults statuteIndex instr_447 = [] := by decide +kernel
theorem instr_447_defrefs : defRefFaults instr_447 = [] := by decide +kernel

-- ORD-II-2000: Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000
def instr_448_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:marriage"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_448_defs : List String :=
  ["marriage"]
def instr_448_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4)]
def instr_448_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 109)]
def instr_448_defRefs : List (String × String × Nat) :=
  []
def instr_448 : Instr :=
  { code := "ORD-II-2000",
    title := "Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000",
    year := 2000,
    sections := instr_448_sections,
    defs := instr_448_defs,
    internalRefs := instr_448_internalRefs,
    externalRefs := instr_448_externalRefs,
    defRefs := instr_448_defRefs }
theorem instr_448_internal : internalFaults instr_448 = [] := by decide +kernel
theorem instr_448_omitted : omittedRefFaults instr_448 = [] := by decide +kernel
theorem instr_448_external : externalFaults statuteIndex instr_448 = [] := by decide +kernel
theorem instr_448_defrefs : defRefFaults instr_448 = [] := by decide +kernel

-- ACT-II-1892: Marriages Validation Act, 1892
def instr_449_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := true, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_449_defs : List String :=
  []
def instr_449_internalRefs : List (String × String × Nat) :=
  []
def instr_449_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-1872", 94), ("body:3", "ACT-XV-1872", 94), ("body:5", "ACT-XV-1872", 94), ("body:5", "Indian Marriage Act 1865", 962)]
def instr_449_defRefs : List (String × String × Nat) :=
  []
def instr_449 : Instr :=
  { code := "ACT-II-1892",
    title := "Marriages Validation Act, 1892",
    year := 1892,
    sections := instr_449_sections,
    defs := instr_449_defs,
    internalRefs := instr_449_internalRefs,
    externalRefs := instr_449_externalRefs,
    defRefs := instr_449_defRefs }
theorem instr_449_internal : internalFaults instr_449 = [] := by decide +kernel
theorem instr_449_omitted : omittedRefFaults instr_449 = [] := by decide +kernel
theorem instr_449_external : externalFaults statuteIndex instr_449 = [("body:5", "Indian Marriage Act 1865")] := by decide +kernel
theorem instr_449_defrefs : defRefFaults instr_449 = [] := by decide +kernel

-- ACT-III-1874: Married Women's Property Act, 1874
def instr_450_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_450_defs : List String :=
  []
def instr_450_internalRefs : List (String × String × Nat) :=
  [("body:6", "2", 1)]
def instr_450_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-II-1913", 566), ("body:7", "ACT-XXXIX-1925", 838)]
def instr_450_defRefs : List (String × String × Nat) :=
  []
def instr_450 : Instr :=
  { code := "ACT-III-1874",
    title := "Married Women's Property Act, 1874",
    year := 1874,
    sections := instr_450_sections,
    defs := instr_450_defs,
    internalRefs := instr_450_internalRefs,
    externalRefs := instr_450_externalRefs,
    defRefs := instr_450_defRefs }
theorem instr_450_internal : internalFaults instr_450 = [] := by decide +kernel
theorem instr_450_omitted : omittedRefFaults instr_450 = [] := by decide +kernel
theorem instr_450_external : externalFaults statuteIndex instr_450 = [] := by decide +kernel
theorem instr_450_defrefs : defRefFaults instr_450 = [] := by decide +kernel

-- ACT-VI-1989: Martial Law Regulation No. 60 (Repeal) Act, 1989
def instr_451_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_451_defs : List String :=
  []
def instr_451_internalRefs : List (String × String × Nat) :=
  []
def instr_451_externalRefs : List (String × String × Nat) :=
  [("body:1", "(Repeal) Act, 1989", 962)]
def instr_451_defRefs : List (String × String × Nat) :=
  []
def instr_451 : Instr :=
  { code := "ACT-VI-1989",
    title := "Martial Law Regulation No. 60 (Repeal) Act, 1989",
    year := 1989,
    sections := instr_451_sections,
    defs := instr_451_defs,
    internalRefs := instr_451_internalRefs,
    externalRefs := instr_451_externalRefs,
    defRefs := instr_451_defRefs }
theorem instr_451_internal : internalFaults instr_451 = [] := by decide +kernel
theorem instr_451_omitted : omittedRefFaults instr_451 = [] := by decide +kernel
theorem instr_451_external : externalFaults statuteIndex instr_451 = [("body:1", "(Repeal) Act, 1989")] := by decide +kernel
theorem instr_451_defrefs : defRefFaults instr_451 = [] := by decide +kernel

-- ACT-XXXI-2023: Maternity and Paternity Leave Act, 2023
def instr_452_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:employee", "def:establishment", "def:employer", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_452_defs : List String :=
  ["employee", "establishment", "employer", "prescribed"]
def instr_452_internalRefs : List (String × String × Nat) :=
  []
def instr_452_externalRefs : List (String × String × Nat) :=
  []
def instr_452_defRefs : List (String × String × Nat) :=
  []
def instr_452 : Instr :=
  { code := "ACT-XXXI-2023",
    title := "Maternity and Paternity Leave Act, 2023",
    year := 2023,
    sections := instr_452_sections,
    defs := instr_452_defs,
    internalRefs := instr_452_internalRefs,
    externalRefs := instr_452_externalRefs,
    defRefs := instr_452_defRefs }
theorem instr_452_internal : internalFaults instr_452 = [] := by decide +kernel
theorem instr_452_omitted : omittedRefFaults instr_452 = [] := by decide +kernel
theorem instr_452_external : externalFaults statuteIndex instr_452 = [] := by decide +kernel
theorem instr_452_defrefs : defRefFaults instr_452 = [] := by decide +kernel

-- ACT-II-1889: Measures of Length Act, 1889
def instr_453_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_453_defs : List String :=
  []
def instr_453_internalRefs : List (String × String × Nat) :=
  []
def instr_453_externalRefs : List (String × String × Nat) :=
  []
def instr_453_defRefs : List (String × String × Nat) :=
  []
def instr_453 : Instr :=
  { code := "ACT-II-1889",
    title := "Measures of Length Act, 1889",
    year := 1889,
    sections := instr_453_sections,
    defs := instr_453_defs,
    internalRefs := instr_453_internalRefs,
    externalRefs := instr_453_externalRefs,
    defRefs := instr_453_defRefs }
theorem instr_453_internal : internalFaults instr_453 = [] := by decide +kernel
theorem instr_453_omitted : omittedRefFaults instr_453 = [] := by decide +kernel
theorem instr_453_external : externalFaults statuteIndex instr_453 = [] := by decide +kernel
theorem instr_453_defrefs : defRefFaults instr_453 = [] := by decide +kernel

-- ORD-XXVI-1982: Medical and Dental Degrees Ordinance, 1982
def instr_454_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:scientific Medical and Dental System"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_454_defs : List String :=
  ["scientific Medical and Dental System"]
def instr_454_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "4", 3), ("body:6", "3", 2)]
def instr_454_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 109), ("body:10", "Medical Degrees Act, 1916", 962)]
def instr_454_defRefs : List (String × String × Nat) :=
  []
def instr_454 : Instr :=
  { code := "ORD-XXVI-1982",
    title := "Medical and Dental Degrees Ordinance, 1982",
    year := 1982,
    sections := instr_454_sections,
    defs := instr_454_defs,
    internalRefs := instr_454_internalRefs,
    externalRefs := instr_454_externalRefs,
    defRefs := instr_454_defRefs }
theorem instr_454_internal : internalFaults instr_454 = [] := by decide +kernel
theorem instr_454_omitted : omittedRefFaults instr_454 = [] := by decide +kernel
theorem instr_454_external : externalFaults statuteIndex instr_454 = [("body:10", "Medical Degrees Act, 1916")] := by decide +kernel
theorem instr_454_defrefs : defRefFaults instr_454 = [] := by decide +kernel

-- ORD-XIII-1961: Medical Colleges (Governing Bodies) Ordinance, 1961
def instr_455_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Chairman", "def:Governing Body", "def:Medical College", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_455_defs : List String :=
  ["Chairman", "Governing Body", "Medical College", "member"]
def instr_455_internalRefs : List (String × String × Nat) :=
  []
def instr_455_externalRefs : List (String × String × Nat) :=
  []
def instr_455_defRefs : List (String × String × Nat) :=
  []
def instr_455 : Instr :=
  { code := "ORD-XIII-1961",
    title := "Medical Colleges (Governing Bodies) Ordinance, 1961",
    year := 1961,
    sections := instr_455_sections,
    defs := instr_455_defs,
    internalRefs := instr_455_internalRefs,
    externalRefs := instr_455_externalRefs,
    defRefs := instr_455_defRefs }
theorem instr_455_internal : internalFaults instr_455 = [] := by decide +kernel
theorem instr_455_omitted : omittedRefFaults instr_455 = [] := by decide +kernel
theorem instr_455_external : externalFaults statuteIndex instr_455 = [] := by decide +kernel
theorem instr_455_defrefs : defRefFaults instr_455 = [] := by decide +kernel

-- ACT-XVI-1992: Medical Officers (Regularization of Appointments) Act, 1992
def instr_456_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Medical Officers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] }]
def instr_456_defs : List String :=
  ["Medical Officers"]
def instr_456_internalRefs : List (String × String × Nat) :=
  []
def instr_456_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 102), ("body:3", "ORD-XLV-1977", 257)]
def instr_456_defRefs : List (String × String × Nat) :=
  []
def instr_456 : Instr :=
  { code := "ACT-XVI-1992",
    title := "Medical Officers (Regularization of Appointments) Act, 1992",
    year := 1992,
    sections := instr_456_sections,
    defs := instr_456_defs,
    internalRefs := instr_456_internalRefs,
    externalRefs := instr_456_externalRefs,
    defRefs := instr_456_defRefs }
theorem instr_456_internal : internalFaults instr_456 = [] := by decide +kernel
theorem instr_456_omitted : omittedRefFaults instr_456 = [] := by decide +kernel
theorem instr_456_external : externalFaults statuteIndex instr_456 = [] := by decide +kernel
theorem instr_456_defrefs : defRefFaults instr_456 = [] := by decide +kernel

-- ORD-IV-1960: Medical Qualifications (Information) Ordinance, 1960
def instr_457_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Director-General"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "sch3", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch3", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch3", label := "13", omitted := false, subs := [] },
   { ctx := "sch3", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_457_defs : List String :=
  ["Director-General"]
def instr_457_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_457_externalRefs : List (String × String × Nat) :=
  []
def instr_457_defRefs : List (String × String × Nat) :=
  []
def instr_457 : Instr :=
  { code := "ORD-IV-1960",
    title := "Medical Qualifications (Information) Ordinance, 1960",
    year := 1960,
    sections := instr_457_sections,
    defs := instr_457_defs,
    internalRefs := instr_457_internalRefs,
    externalRefs := instr_457_externalRefs,
    defRefs := instr_457_defRefs }
theorem instr_457_internal : internalFaults instr_457 = [] := by decide +kernel
theorem instr_457_omitted : omittedRefFaults instr_457 = [] := by decide +kernel
theorem instr_457_external : externalFaults statuteIndex instr_457 = [] := by decide +kernel
theorem instr_457_defrefs : defRefFaults instr_457 = [] := by decide +kernel

-- ACT-XXXIV-2020: Medical Tribunal Act, 2020.
def instr_458_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Bench", "def:Chairman", "def:members", "def:prescribed", "def:Registrar", "def:regulations", "def:rules", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "prov", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_458_defs : List String :=
  ["Bench", "Chairman", "members", "prescribed", "Registrar", "regulations", "rules", "Tribunal"]
def instr_458_internalRefs : List (String × String × Nat) :=
  [("body:8", "6", 5)]
def instr_458_externalRefs : List (String × String × Nat) :=
  [("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 684), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 684), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 684), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-V-1908", 108), ("body:6", "ACT-V-1908", 108), ("body:6", "ACT-V-1898", 109), ("body:6", "Pakistan Penal Code, 1898", 962), ("body:6", "ACT-V-1898", 109), ("body:7", "ACT-XIX-2017", 113), ("body:7", "Registration Act, 1860", 962), ("body:7", "ACT-VII-1925", 811), ("body:7", "ACT-II-1882", 882), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:8", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:8", "Pakistan Nursing Council Act, 1973", 962), ("body:8", "Pakistan Health Research Council Act, 2016", 962), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:8", "ACT-XI-1967", 684), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:8", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:8", "Pakistan Nursing Council Act, 1973", 962), ("body:8", "Pakistan Health Research Council Act, 2016", 962), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:8", "ACT-XI-1967", 684), ("body:11", "ACT-IX-1908", 431), ("body:16", "Medical Tribunal Ordinance, 2019", 962)]
def instr_458_defRefs : List (String × String × Nat) :=
  []
def instr_458 : Instr :=
  { code := "ACT-XXXIV-2020",
    title := "Medical Tribunal Act, 2020.",
    year := 2020,
    sections := instr_458_sections,
    defs := instr_458_defs,
    internalRefs := instr_458_internalRefs,
    externalRefs := instr_458_externalRefs,
    defRefs := instr_458_defRefs }
theorem instr_458_internal : internalFaults instr_458 = [] := by decide +kernel
theorem instr_458_omitted : omittedRefFaults instr_458 = [] := by decide +kernel
theorem instr_458_external : externalFaults statuteIndex instr_458 = [("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Penal Code, 1898"), ("body:7", "Registration Act, 1860"), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:8", "Pakistan Medical Commission Ordinance, 2019"), ("body:8", "Pakistan Nursing Council Act, 1973"), ("body:8", "Pakistan Health Research Council Act, 2016"), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:8", "Pakistan Medical Commission Ordinance, 2019"), ("body:8", "Pakistan Nursing Council Act, 1973"), ("body:8", "Pakistan Health Research Council Act, 2016"), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:16", "Medical Tribunal Ordinance, 2019")] := by decide +kernel
theorem instr_458_defrefs : defRefFaults instr_458 = [] := by decide +kernel

-- ACT-XX-2023: Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023
def instr_459_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Assembly", "def:Chairman", "def:member", "def:Senate", "def:session", "def:Speaker"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_459_defs : List String :=
  ["Assembly", "Chairman", "member", "Senate", "session", "Speaker"]
def instr_459_internalRefs : List (String × String × Nat) :=
  []
def instr_459_externalRefs : List (String × String × Nat) :=
  []
def instr_459_defRefs : List (String × String × Nat) :=
  []
def instr_459 : Instr :=
  { code := "ACT-XX-2023",
    title := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023",
    year := 2023,
    sections := instr_459_sections,
    defs := instr_459_defs,
    internalRefs := instr_459_internalRefs,
    externalRefs := instr_459_externalRefs,
    defRefs := instr_459_defRefs }
theorem instr_459_internal : internalFaults instr_459 = [] := by decide +kernel
theorem instr_459_omitted : omittedRefFaults instr_459 = [] := by decide +kernel
theorem instr_459_external : externalFaults statuteIndex instr_459 = [] := by decide +kernel
theorem instr_459_defrefs : defRefFaults instr_459 = [] := by decide +kernel

-- ACT-XXVII-1974: Members of Parliament (Salaries and Allowances) Act, 1974
def instr_460_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "def:Assembly", "def:committee", "def:House", "def:Joint sitting", "def:Leader of the House", "def:Leader of the Opposition", "def:members", "def:session", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "4B", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(2A)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "11A", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(f)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "14B", omitted := false, subs := [] },
   { ctx := "body", label := "14C", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_460_defs : List String :=
  ["Assembly", "committee", "House", "Joint sitting", "Leader of the House", "Leader of the Opposition", "members", "session", "year"]
def instr_460_internalRefs : List (String × String × Nat) :=
  [("body:4", "9", 10), ("body:6", "4", 3), ("body:6", "9", 10), ("body:7", "4", 3), ("body:7", "9", 10), ("body:7", "6", 7)]
def instr_460_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:13", "ACT-LXII-1975", 253)]
def instr_460_defRefs : List (String × String × Nat) :=
  []
def instr_460 : Instr :=
  { code := "ACT-XXVII-1974",
    title := "Members of Parliament (Salaries and Allowances) Act, 1974",
    year := 1974,
    sections := instr_460_sections,
    defs := instr_460_defs,
    internalRefs := instr_460_internalRefs,
    externalRefs := instr_460_externalRefs,
    defRefs := instr_460_defRefs }
theorem instr_460_internal : internalFaults instr_460 = [] := by decide +kernel
theorem instr_460_omitted : omittedRefFaults instr_460 = [] := by decide +kernel
theorem instr_460_external : externalFaults statuteIndex instr_460 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_460_defrefs : defRefFaults instr_460 = [] := by decide +kernel

-- ACT-XIX-1976: Members of Parliament and Provincial Assemblies (Exemption of Advisers from Disqualification) Act, 1976
def instr_461_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := true, subs := [] }]
def instr_461_defs : List String :=
  []
def instr_461_internalRefs : List (String × String × Nat) :=
  []
def instr_461_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962)]
def instr_461_defRefs : List (String × String × Nat) :=
  []
def instr_461 : Instr :=
  { code := "ACT-XIX-1976",
    title := "Members of Parliament and Provincial Assemblies (Exemption of Advisers from Disqualification) Act, 1976",
    year := 1976,
    sections := instr_461_sections,
    defs := instr_461_defs,
    internalRefs := instr_461_internalRefs,
    externalRefs := instr_461_externalRefs,
    defRefs := instr_461_defRefs }
theorem instr_461_internal : internalFaults instr_461 = [] := by decide +kernel
theorem instr_461_omitted : omittedRefFaults instr_461 = [] := by decide +kernel
theorem instr_461_external : externalFaults statuteIndex instr_461 = [("body:2", "the Constitution"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_461_defrefs : defRefFaults instr_461 = [] := by decide +kernel

-- ACT-XLII-2016: Members of the Election Commission (Salary, Allowances, Perks and Privileges) Act, 2016
def instr_462_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Member"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_462_defs : List String :=
  ["Member"]
def instr_462_internalRefs : List (String × String × Nat) :=
  []
def instr_462_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-XIX-1925", 734)]
def instr_462_defRefs : List (String × String × Nat) :=
  []
def instr_462 : Instr :=
  { code := "ACT-XLII-2016",
    title := "Members of the Election Commission (Salary, Allowances, Perks and Privileges) Act, 2016",
    year := 2016,
    sections := instr_462_sections,
    defs := instr_462_defs,
    internalRefs := instr_462_internalRefs,
    externalRefs := instr_462_externalRefs,
    defRefs := instr_462_defRefs }
theorem instr_462_internal : internalFaults instr_462 = [] := by decide +kernel
theorem instr_462_omitted : omittedRefFaults instr_462 = [] := by decide +kernel
theorem instr_462_external : externalFaults statuteIndex instr_462 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_462_defrefs : defRefFaults instr_462 = [] := by decide +kernel

-- ORD-IX-1963: Members Of The National Assembly (Exemption From Preventive Detention And Personal Appearance) Ordinance, 1963
def instr_463_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Assembly", "def:Member", "def:session"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_463_defs : List String :=
  ["Assembly", "Member", "session"]
def instr_463_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_463_externalRefs : List (String × String × Nat) :=
  []
def instr_463_defRefs : List (String × String × Nat) :=
  []
def instr_463 : Instr :=
  { code := "ORD-IX-1963",
    title := "Members Of The National Assembly (Exemption From Preventive Detention And Personal Appearance) Ordinance, 1963",
    year := 1963,
    sections := instr_463_sections,
    defs := instr_463_defs,
    internalRefs := instr_463_internalRefs,
    externalRefs := instr_463_externalRefs,
    defRefs := instr_463_defRefs }
theorem instr_463_internal : internalFaults instr_463 = [] := by decide +kernel
theorem instr_463_omitted : omittedRefFaults instr_463 = [] := by decide +kernel
theorem instr_463_external : externalFaults statuteIndex instr_463 = [] := by decide +kernel
theorem instr_463_defrefs : defRefFaults instr_463 = [] := by decide +kernel

-- ORD-VIII-2001: Mental Health Ordinance, 2001
def instr_464_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "expl", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "def:approved psychiatrist", "def:Authority", "def:Court of Protection", "def:Court", "def:Government", "def:health facility", "def:hospital management", "def:informed consent", "def:Magistrate", "def:medical officer", "def:medical practitioner", "def:mental disorder", "def:mental impairment", "def:severe personality disorder", "def:severe mental impairment", "def:mentally disordered prisoner", "def:minor", "def:patient", "def:place of safety", "def:prescribed", "def:psychiatric facility", "def:psychiatrist", "def:relative", "def:rules", "def:specialized psychiatric treatments", "def:treatment of mentally disordered person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] }]
def instr_464_defs : List String :=
  ["approved psychiatrist", "Authority", "Court of Protection", "Court", "Government", "health facility", "hospital management", "informed consent", "Magistrate", "medical officer", "medical practitioner", "mental disorder", "mental impairment", "severe personality disorder", "severe mental impairment", "mentally disordered prisoner", "minor", "patient", "place of safety", "prescribed", "psychiatric facility", "psychiatrist", "relative", "rules", "specialized psychiatric treatments", "treatment of mentally disordered person"]
def instr_464_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:9", "10", 9), ("body:9", "11", 10), ("body:9", "12", 11), ("body:9", "13", 12), ("body:11", "9", 8), ("body:12", "11", 10), ("body:12", "11", 10), ("body:12", "17", 16), ("body:14", "51", 50), ("body:16", "12", 11), ("body:16", "11", 10), ("body:16", "10", 9), ("body:16", "11", 10), ("body:16", "12", 11), ("body:16", "10", 9), ("body:16", "11", 10), ("body:16", "12", 11), ("body:18", "17", 16), ("body:18", "12", 11), ("body:20", "10", 9), ("body:20", "11", 10), ("body:25", "10", 9), ("body:25", "11", 10), ("body:31", "30", 29), ("body:33", "32", 31)]
def instr_464_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-III-1900", 716), ("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:42", "ACT-IX-1932", 674), ("body:54", "ACT-V-1898", 109), ("body:54", "ACT-XXXIX-1952", 584), ("body:54", "ACT-VI-1953", 578), ("body:54", "ORD-XXXV-1961", 646), ("body:61", "Lunacy Act, 1912", 962), ("body:61", "Lunacy Act, 1912", 962)]
def instr_464_defRefs : List (String × String × Nat) :=
  []
def instr_464 : Instr :=
  { code := "ORD-VIII-2001",
    title := "Mental Health Ordinance, 2001",
    year := 2001,
    sections := instr_464_sections,
    defs := instr_464_defs,
    internalRefs := instr_464_internalRefs,
    externalRefs := instr_464_externalRefs,
    defRefs := instr_464_defRefs }
theorem instr_464_internal : internalFaults instr_464 = [] := by decide +kernel
theorem instr_464_omitted : omittedRefFaults instr_464 = [] := by decide +kernel
theorem instr_464_external : externalFaults statuteIndex instr_464 = [("body:61", "Lunacy Act, 1912"), ("body:61", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_464_defrefs : defRefFaults instr_464 = [] := by decide +kernel

-- ACT-IV-1889: Merchandise Marks Act, 1889
def instr_465_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "def:trade mark", "def:trade description", "def:goods", "def:name"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_465_defs : List String :=
  ["trade mark", "trade description", "goods", "name"]
def instr_465_internalRefs : List (String × String × Nat) :=
  [("body:5A", "7", 7), ("body:8", "6", 6), ("body:9", "7", 7), ("body:9", "8", 8), ("body:18", "14", 12), ("body:19", "12", 10)]
def instr_465_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Marks Act, 1940", 962), ("body:5A", "ACT-X-1897", 287), ("body:5A", "ACT-IV-1969", 150), ("body:8", "ACT-XLV-1860", 652), ("body:8", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:9", "Sea Customs Act, 1878", 962), ("body:9", "Repealing Act, 1938", 962), ("body:12", "ACT-XXV-1934", 240), ("body:13", "ACT-IV-1969", 150), ("body:14", "ACT-XLV-1860", 652), ("body:19", "ACT-IV-1969", 150), ("body:22", "ACT-XLV-1860", 652)]
def instr_465_defRefs : List (String × String × Nat) :=
  []
def instr_465 : Instr :=
  { code := "ACT-IV-1889",
    title := "Merchandise Marks Act, 1889",
    year := 1889,
    sections := instr_465_sections,
    defs := instr_465_defs,
    internalRefs := instr_465_internalRefs,
    externalRefs := instr_465_externalRefs,
    defRefs := instr_465_defRefs }
theorem instr_465_internal : internalFaults instr_465 = [] := by decide +kernel
theorem instr_465_omitted : omittedRefFaults instr_465 = [] := by decide +kernel
theorem instr_465_external : externalFaults statuteIndex instr_465 = [("body:2", "Trade Marks Act, 1940"), ("body:9", "Sea Customs Act, 1878"), ("body:9", "Repealing Act, 1938")] := by decide +kernel
theorem instr_465_defrefs : defRefFaults instr_465 = [] := by decide +kernel

-- ACT-XI-1855: Mesne Profits and Improvements Act, 1855
def instr_466_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] }]
def instr_466_defs : List String :=
  []
def instr_466_internalRefs : List (String × String × Nat) :=
  []
def instr_466_externalRefs : List (String × String × Nat) :=
  []
def instr_466_defRefs : List (String × String × Nat) :=
  []
def instr_466 : Instr :=
  { code := "ACT-XI-1855",
    title := "Mesne Profits and Improvements Act, 1855",
    year := 1855,
    sections := instr_466_sections,
    defs := instr_466_defs,
    internalRefs := instr_466_internalRefs,
    externalRefs := instr_466_externalRefs,
    defRefs := instr_466_defRefs }
theorem instr_466_internal : internalFaults instr_466 = [] := by decide +kernel
theorem instr_466_omitted : omittedRefFaults instr_466 = [] := by decide +kernel
theorem instr_466_external : externalFaults statuteIndex instr_466 = [] := by decide +kernel
theorem instr_466_defrefs : defRefFaults instr_466 = [] := by decide +kernel

-- ACT-I-1889: Metal Tokens Act, 1889
def instr_467_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:issue"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := true, subs := [] }]
def instr_467_defs : List String :=
  ["issue"]
def instr_467_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:5", "4", 3)]
def instr_467_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 109), ("body:6", "ACT-IV-1969", 150), ("body:6", "ACT-IV-1969", 150), ("body:6", "ACT-IV-1969", 150), ("body:8", "ACT-XLV-1860", 652)]
def instr_467_defRefs : List (String × String × Nat) :=
  []
def instr_467 : Instr :=
  { code := "ACT-I-1889",
    title := "Metal Tokens Act, 1889",
    year := 1889,
    sections := instr_467_sections,
    defs := instr_467_defs,
    internalRefs := instr_467_internalRefs,
    externalRefs := instr_467_externalRefs,
    defRefs := instr_467_defRefs }
theorem instr_467_internal : internalFaults instr_467 = [] := by decide +kernel
theorem instr_467_omitted : omittedRefFaults instr_467 = [] := by decide +kernel
theorem instr_467_external : externalFaults statuteIndex instr_467 = [] := by decide +kernel
theorem instr_467_defrefs : defRefFaults instr_467 = [] := by decide +kernel

-- ORD-LV-2001: Microfinance Institutions Ordinance, 2001
def instr_468_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:auditor", "def:Banking Companies Ordinance", "def:company", "def:customer", "def:deposit", "def:depositor", "def:license", "def:member", "def:microfinance institution", "def:microfinance bank", "def:microfinance services", "def:poor persons", "def:prescribed", "def:specified area", "def:State Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "expl", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "22A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22D", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)"] }]
def instr_468_defs : List String :=
  ["auditor", "Banking Companies Ordinance", "company", "customer", "deposit", "depositor", "license", "member", "microfinance institution", "microfinance bank", "microfinance services", "poor persons", "prescribed", "specified area", "State Bank"]
def instr_468_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:13A", "12", 11), ("body:13A", "13", 36), ("body:20", "4", 3), ("body:20", "22", 21), ("body:22B", "22A", 22), ("body:22B", "22A", 22), ("body:22C", "22A", 22), ("body:22C", "22B", 23), ("body:22C", "22A", 22), ("body:22C", "22B", 23), ("body:22C", "22A", 22), ("body:22C", "22B", 23), ("body:22D", "22A", 22)]
def instr_468_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 49), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "State Bank Act, 1956", 962), ("body:3", "Bank of Pakistan Act, 1956", 962), ("body:28", "ACT-V-1898", 109)]
def instr_468_defRefs : List (String × String × Nat) :=
  [("body:5", "microfinance bank", 9)]
def instr_468 : Instr :=
  { code := "ORD-LV-2001",
    title := "Microfinance Institutions Ordinance, 2001",
    year := 2001,
    sections := instr_468_sections,
    defs := instr_468_defs,
    internalRefs := instr_468_internalRefs,
    externalRefs := instr_468_externalRefs,
    defRefs := instr_468_defRefs }
theorem instr_468_internal : internalFaults instr_468 = [("body:13A", "13")] := by decide +kernel
theorem instr_468_omitted : omittedRefFaults instr_468 = [] := by decide +kernel
theorem instr_468_external : externalFaults statuteIndex instr_468 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "State Bank Act, 1956"), ("body:3", "Bank of Pakistan Act, 1956")] := by decide +kernel
theorem instr_468_defrefs : defRefFaults instr_468 = [] := by decide +kernel

-- ORD-XVII-1962: Military College of Engineering, Risalpur (Degree) Ordinance, 1962
def instr_469_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "def:Academic Board", "def:College", "def:Commandant", "def:Controlling Authority"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_469_defs : List String :=
  ["Academic Board", "College", "Commandant", "Controlling Authority"]
def instr_469_internalRefs : List (String × String × Nat) :=
  []
def instr_469_externalRefs : List (String × String × Nat) :=
  []
def instr_469_defRefs : List (String × String × Nat) :=
  []
def instr_469 : Instr :=
  { code := "ORD-XVII-1962",
    title := "Military College of Engineering, Risalpur (Degree) Ordinance, 1962",
    year := 1962,
    sections := instr_469_sections,
    defs := instr_469_defs,
    internalRefs := instr_469_internalRefs,
    externalRefs := instr_469_externalRefs,
    defRefs := instr_469_defRefs }
theorem instr_469_internal : internalFaults instr_469 = [] := by decide +kernel
theorem instr_469_omitted : omittedRefFaults instr_469 = [] := by decide +kernel
theorem instr_469_external : externalFaults statuteIndex instr_469 = [] := by decide +kernel
theorem instr_469_defrefs : defRefFaults instr_469 = [] := by decide +kernel

end PkLaw.Gen
