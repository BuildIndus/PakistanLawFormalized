-- shard-weight: 89999 heavy=false
-- Generated shard pk-acts-20 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-II-1899, ORD-VI-1943, ACT-IX-1939, ORD-XXX-1978, ACT-XXXIII-1956, ORD-LXVII-2001, ORD-VI-1981, ACT-VII-2023, ACT-XV-2012, ACT-XXXIX-1925, ORD-XX-1970, ACT-XV-1934, PK-1887-SUITS-VALUATION-ACT-1887, ACT-VII-1887, ACT-VIII-2020, ACT-XXXIII-1997, ACT-XVII-2023, ACT-XXIII-2023, ACT-XXVII-1973, ACT-X-2018, ACT-XXI-1991, ORD-XV-2000, ACT-I-2014, ACT-XL-1976-2, ORD-XXVIII-1960, ORD-XLVI-1959, ORD-XXXIX-1962, ACT-XIII-1885, ACT-X-1992, ACT-XXXV-1964, ACT-XIII-2024, ACT-II-1901, ACT-VIII-1851, ACT-XXVIII-2022, ACT-III-2024, ACT-III-2013, ACT-LVI-2023, ORD-XIX-2001, ACT-II-2013, ORD-XXXIX-1981, ACT-XXX-2023, ACT-XI-1886, ACT-XLV-1956, ACT-XIII-1972, ORD-XXXVII-2002, ORD-XIX-1983, ACT-IV-1882, ORD-X-2025, ACT-XIII-2018, ACT-VI-2010, ACT-XXX-1976, ACT-VI-1878, ACT-II-1964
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

-- ACT-II-1899: Stamp Act, 1899
def instr_830_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(11A)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "cl:(d)", "ss:(16A)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "def:banker", "def:bill of exchange", "def:bill of exchange payable on demand", "def:bill of lading", "def:chargeable", "def:cheque", "def:conveyance", "def:Duly stamped", "def:e-stamp", "def:impressed stamp", "def:instrument", "def:instrument of partition", "def:lease", "def:marketable security", "def:paper", "def:power-of-attorney", "def:promissory note", "def:receipt", "def:settlement", "def:soldier"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "23A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["prov", "expl", "ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "27A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "cl:(c)"] },
   { ctx := "body", label := "32A", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(1)", "ss:(2)", "ss:(3)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "expl"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "55", omitted := false, subs := ["prov", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := true, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "27", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "55", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "28", omitted := false, subs := [] },
   { ctx := "sch1", label := "29", omitted := false, subs := [] },
   { ctx := "sch1", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "31", omitted := false, subs := [] },
   { ctx := "sch1", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "33", omitted := false, subs := [] },
   { ctx := "sch1", label := "34", omitted := false, subs := [] },
   { ctx := "sch1", label := "35", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "sch1", label := "36", omitted := false, subs := [] },
   { ctx := "sch1", label := "37", omitted := false, subs := [] },
   { ctx := "sch1", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl", "cl:(c)", "cl:(d)", "scl:(ii)", "ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "42", omitted := false, subs := [] },
   { ctx := "sch1", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "44", omitted := false, subs := [] },
   { ctx := "sch1", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "46", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch1", label := "500", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch1", label := "47", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(iii)", "prov"] },
   { ctx := "sch1", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl"] },
   { ctx := "sch1", label := "49", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)"] },
   { ctx := "sch1", label := "50", omitted := false, subs := [] },
   { ctx := "sch1", label := "51", omitted := false, subs := [] },
   { ctx := "sch1", label := "52", omitted := false, subs := [] },
   { ctx := "sch1", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(2)"] },
   { ctx := "sch1", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "56", omitted := false, subs := [] },
   { ctx := "sch1", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "58", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "prov"] },
   { ctx := "sch1", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "60", omitted := false, subs := [] },
   { ctx := "sch1", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "63", omitted := false, subs := [] },
   { ctx := "sch1", label := "64", omitted := false, subs := [] },
   { ctx := "sch1", label := "65", omitted := false, subs := [] }]
def instr_830_defs : List String :=
  ["banker", "bill of exchange", "bill of exchange payable on demand", "bill of lading", "chargeable", "cheque", "conveyance", "Duly stamped", "e-stamp", "impressed stamp", "instrument", "instrument of partition", "lease", "marketable security", "paper", "power-of-attorney", "promissory note", "receipt", "settlement", "soldier"]
def instr_830_internalRefs : List (String × String × Nat) :=
  [("body:15", "13", 12), ("body:15", "14", 13), ("body:15", "13", 12), ("body:15", "14", 13), ("body:19", "12", 11), ("body:26", "31", 32), ("body:26", "41", 43), ("body:27A", "31", 32), ("body:27A", "32", 33), ("body:29", "8", 7), ("body:32", "31", 32), ("body:32", "31", 32), ("body:35", "32", 33), ("body:36", "61", 63), ("body:38", "33", 35), ("body:38", "35", 37), ("body:38", "37", 39), ("body:39", "38", 40), ("body:39", "38", 40), ("body:39", "13", 12), ("body:39", "14", 13), ("body:40", "33", 35), ("body:40", "38", 40), ("body:40", "13", 12), ("body:40", "14", 13), ("body:40", "38", 40), ("body:41", "33", 35), ("body:41", "40", 42), ("body:42", "35", 37), ("body:42", "40", 42), ("body:42", "41", 43), ("body:42", "35", 37), ("body:42", "40", 42), ("body:42", "41", 43), ("body:42", "35", 37), ("body:44", "35", 37), ("body:44", "37", 39), ("body:44", "40", 42), ("body:44", "41", 43), ("body:44", "29", 30), ("body:45", "35", 37), ("body:45", "40", 42), ("body:45", "35", 37), ("body:45", "40", 42), ("body:46", "38", 40), ("body:46", "38", 40), ("body:49", "50", 52), ("body:49", "32", 33), ("body:50", "49", 51), ("body:50", "49", 51), ("body:52", "15", 14), ("body:52", "13", 12), ("body:56", "26", 26), ("body:56", "31", 32), ("body:56", "40", 42), ("body:56", "41", 43), ("body:57", "56", 58), ("body:60", "57", 59), ("body:60", "35", 37), ("body:60", "57", 59), ("body:60", "57", 59), ("body:61", "35", 37), ("body:61", "42", 44), ("body:61", "43", 45), ("body:61", "35", 37), ("body:61", "42", 44), ("body:62", "35", 37), ("body:62", "40", 42), ("body:62", "61", 63), ("body:63", "12", 11), ("body:64", "27", 27), ("body:64", "27", 27), ("body:65", "30", 31), ("body:69", "74", 76), ("body:70", "48", 50), ("body:76A", "2", 1), ("body:76A", "33", 35), ("body:76A", "70", 72), ("body:76A", "74", 76), ("body:76A", "78", 81), ("body:76A", "45", 47), ("body:76A", "56", 58), ("body:76A", "70", 72), ("sch1:13", "2", 84), ("sch1:15", "2", 84), ("sch1:23", "2", 84), ("sch1:27", "8", 90), ("sch1:45", "2", 84), ("sch1:47", "7", 89), ("sch1:53", "3", 85), ("sch1:62", "8", 90)]
def instr_830_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXVI-1881", 548), ("body:2", "ACT-XXVI-1881", 548), ("body:2", "Indian Army Act 1911", 962), ("body:2", "ACT-XXXIX-1952", 584), ("body:3", "Merchant Shipping Act, 1894", 962), ("body:3", "Registration of Ships Act, 1841", 962), ("body:7", "Merchant Shipping Act, 1894", 962), ("body:8", "ACT-IX-1914", 436), ("body:33", "ACT-V-1898", 109), ("body:35", "ACT-V-1898", 109), ("body:42", "ACT-V-1908", 108), ("body:61", "ACT-V-1898", 109), ("body:72", "ACT-V-1898", 109), ("sch1:2", "ACT-XXXIX-1925", 838), ("sch1:2", "ACT-V-1873", 298), ("sch1:4", "ACT-XXXIX-1952", 584), ("sch1:4", "ACT-VI-1953", 578), ("sch1:4", "ORD-XXXV-1961", 646), ("sch1:9", "Apprenticeship Ordinance, 1962", 962), ("sch1:10", "ACT-XIX-2017", 113), ("sch1:14", "ACT-XV-1908", 695), ("sch1:15", "ACT-VII-1870", 145), ("sch1:30", "ACT-XXXV-1973", 423), ("sch1:39", "ACT-XIX-2017", 113), ("sch1:39", "ACT-XIX-2017", 113), ("sch1:40", "ACT-XIX-1883", 411), ("sch1:40", "ACT-XII-1884", 13), ("sch1:47", "ACT-VIII-1923", 958), ("sch1:48", "ACT-XVI-1908", 770), ("sch1:57", "Sind Irrigation Act, 1879", 962), ("sch1:57", "Loans Act, 1883", 962), ("sch1:57", "ACT-XII-1884", 13), ("sch1:59", "ACT-XIX-2017", 113), ("sch1:59", "ACT-XIX-2017", 113), ("sch1:62", "ACT-III-1913", 6)]
def instr_830_defRefs : List (String × String × Nat) :=
  []
def instr_830 : Instr :=
  { code := "ACT-II-1899",
    title := "Stamp Act, 1899",
    year := 1899,
    sections := instr_830_sections,
    defs := instr_830_defs,
    internalRefs := instr_830_internalRefs,
    externalRefs := instr_830_externalRefs,
    defRefs := instr_830_defRefs }
theorem instr_830_internal : internalFaults instr_830 = [] := by decide +kernel
theorem instr_830_omitted : omittedRefFaults instr_830 = [] := by decide +kernel
theorem instr_830_external : externalFaults statuteIndex instr_830 = [("body:2", "Indian Army Act 1911"), ("body:3", "Merchant Shipping Act, 1894"), ("body:3", "Registration of Ships Act, 1841"), ("body:7", "Merchant Shipping Act, 1894"), ("sch1:9", "Apprenticeship Ordinance, 1962"), ("sch1:57", "Sind Irrigation Act, 1879"), ("sch1:57", "Loans Act, 1883")] := by decide +kernel
theorem instr_830_defrefs : defRefFaults instr_830 = [] := by decide +kernel

-- ORD-VI-1943: Standard Time (Interpretation of References) Ordinance, 1943
def instr_831_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_831_defs : List String :=
  []
def instr_831_internalRefs : List (String × String × Nat) :=
  []
def instr_831_externalRefs : List (String × String × Nat) :=
  []
def instr_831_defRefs : List (String × String × Nat) :=
  []
def instr_831 : Instr :=
  { code := "ORD-VI-1943",
    title := "Standard Time (Interpretation of References) Ordinance, 1943",
    year := 1943,
    sections := instr_831_sections,
    defs := instr_831_defs,
    internalRefs := instr_831_internalRefs,
    externalRefs := instr_831_externalRefs,
    defRefs := instr_831_defRefs }
theorem instr_831_internal : internalFaults instr_831 = [] := by decide +kernel
theorem instr_831_omitted : omittedRefFaults instr_831 = [] := by decide +kernel
theorem instr_831_external : externalFaults statuteIndex instr_831 = [] := by decide +kernel
theorem instr_831_defrefs : defRefFaults instr_831 = [] := by decide +kernel

-- ACT-IX-1939: Standards of Weight Act, 1939
def instr_832_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_832_defs : List String :=
  []
def instr_832_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "4", 3)]
def instr_832_externalRefs : List (String × String × Nat) :=
  []
def instr_832_defRefs : List (String × String × Nat) :=
  []
def instr_832 : Instr :=
  { code := "ACT-IX-1939",
    title := "Standards of Weight Act, 1939",
    year := 1939,
    sections := instr_832_sections,
    defs := instr_832_defs,
    internalRefs := instr_832_internalRefs,
    externalRefs := instr_832_externalRefs,
    defRefs := instr_832_defRefs }
theorem instr_832_internal : internalFaults instr_832 = [] := by decide +kernel
theorem instr_832_omitted : omittedRefFaults instr_832 = [] := by decide +kernel
theorem instr_832_external : externalFaults statuteIndex instr_832 = [] := by decide +kernel
theorem instr_832_defrefs : defRefFaults instr_832 = [] := by decide +kernel

-- ORD-XXX-1978: Staple Cotton (Excise Duty) Ordinance, 1978
def instr_833_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Board", "def:Corporation", "def:factory", "def:sale price", "def:staple cotton"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_833_defs : List String :=
  ["Board", "Corporation", "factory", "sale price", "staple cotton"]
def instr_833_internalRefs : List (String × String × Nat) :=
  []
def instr_833_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:7", "ACT-I-1944", 79), ("body:7", "ACT-I-1944", 79)]
def instr_833_defRefs : List (String × String × Nat) :=
  []
def instr_833 : Instr :=
  { code := "ORD-XXX-1978",
    title := "Staple Cotton (Excise Duty) Ordinance, 1978",
    year := 1978,
    sections := instr_833_sections,
    defs := instr_833_defs,
    internalRefs := instr_833_internalRefs,
    externalRefs := instr_833_externalRefs,
    defRefs := instr_833_defRefs }
theorem instr_833_internal : internalFaults instr_833 = [] := by decide +kernel
theorem instr_833_omitted : omittedRefFaults instr_833 = [] := by decide +kernel
theorem instr_833_external : externalFaults statuteIndex instr_833 = [("body:2", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_833_defrefs : defRefFaults instr_833 = [] := by decide +kernel

-- ACT-XXXIII-1956: State Bank of Pakistan (SBP) Act, 1956
def instr_834_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ff)", "cl:(ffa)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "scl:(ii)", "cl:(j)", "cl:(k)", "cl:(ka)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(kb)", "cl:(kc)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(oa)", "cl:(p)", "def:advanced degree", "def:approved foreign exchange", "def:the Bank", "def:bank notes", "def:Co-operative Bank", "def:debentures", "def:development finance activity", "def:Director", "def:Deputy Governor", "def:international reserves", "def:loans and advances", "def:member", "def:monetary liabilities", "def:price stability", "def:recognized university", "def:rupee coin", "def:scheduled bank", "def:securities", "def:shares", "def:Government", "def:Monetary Policy Committee"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4B", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9B", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9C", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9E", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9F", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9G", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "11A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "14B", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "16A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(4B)", "ss:(4C)", "ss:(4D)", "ss:(5)", "ss:(6)", "ss:(6A)", "ss:(6B)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "cl:(f)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(18A)", "ss:(19)", "ss:(19A)", "ss:(20)"] },
   { ctx := "body", label := "17A", omitted := true, subs := [] },
   { ctx := "body", label := "17B", omitted := true, subs := [] },
   { ctx := "body", label := "17C", omitted := true, subs := [] },
   { ctx := "body", label := "17D", omitted := true, subs := [] },
   { ctx := "body", label := "17E", omitted := true, subs := [] },
   { ctx := "body", label := "17F", omitted := false, subs := [] },
   { ctx := "body", label := "17G", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "17H", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(5A)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(2)", "ss:(5)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "45A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46B", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := true, subs := [] },
   { ctx := "body", label := "52A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "ss:(3)"] },
   { ctx := "body", label := "54A", omitted := false, subs := [] },
   { ctx := "body", label := "54B", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_834_defs : List String :=
  ["advanced degree", "approved foreign exchange", "the Bank", "bank notes", "Co-operative Bank", "debentures", "development finance activity", "Director", "Deputy Governor", "international reserves", "loans and advances", "member", "monetary liabilities", "price stability", "recognized university", "rupee coin", "scheduled bank", "securities", "shares", "Government", "Monetary Policy Committee"]
def instr_834_internalRefs : List (String × String × Nat) :=
  [("body:1", "46", 66), ("body:2", "19", 38), ("body:2", "24", 43), ("body:2", "37", 56), ("body:2", "9D", 13), ("body:4", "42", 61), ("body:4A", "4", 3), ("body:4C", "4B", 5), ("body:9", "9D", 13), ("body:9A", "9D", 13), ("body:15", "13", 21), ("body:15", "13", 21), ("body:16A", "11A", 19), ("body:16A", "11A", 19), ("body:17", "17A", 29), ("body:17", "17B", 30), ("body:17", "17C", 31), ("body:17", "17D", 32), ("body:17", "17E", 33), ("body:17G", "20", 39), ("body:17G", "20", 39), ("body:18", "17G", 35), ("body:24", "35", 54), ("body:26", "32", 51), ("body:30", "17", 28), ("body:30", "17", 28), ("body:30", "17", 28), ("body:31", "30", 49), ("body:32", "26", 45), ("body:34", "33", 52), ("body:38", "17", 28), ("body:38", "36", 55), ("body:38", "36", 55), ("body:44", "43", 62), ("body:45", "9", 9), ("body:46B", "39", 58), ("body:54", "17", 28)]
def instr_834_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 105), ("body:2", "Capital Issues (Continuance of Control) Act, 1947", 962), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:14", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:17", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:17G", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:18", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:23", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:30", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:35", "ACT-XXVI-1881", 548), ("body:37", "Companies Act, 1913", 962), ("body:46", "Evidence Act, 1872", 962), ("body:46", "ACT-V-1908", 108), ("body:46", "ACT-XLV-1860", 652), ("body:46A", "ORD-LVII-1962", 49), ("body:46A", "ACT-XIX-1974", 51), ("body:48", "ACT-II-1899", 829), ("body:49", "Wealth Tax Act, 1963", 962), ("body:49", "Income Tax Ordinance, 1979", 962), ("body:55", "State Bank of Pakistan Ordinance, 1955", 962), ("body:55", "State Bank of Pakistan Ordinance, 1955", 962)]
def instr_834_defRefs : List (String × String × Nat) :=
  []
def instr_834 : Instr :=
  { code := "ACT-XXXIII-1956",
    title := "State Bank of Pakistan (SBP) Act, 1956",
    year := 1956,
    sections := instr_834_sections,
    defs := instr_834_defs,
    internalRefs := instr_834_internalRefs,
    externalRefs := instr_834_externalRefs,
    defRefs := instr_834_defRefs }
theorem instr_834_internal : internalFaults instr_834 = [] := by decide +kernel
theorem instr_834_omitted : omittedRefFaults instr_834 = [("body:17", "17A"), ("body:17", "17B"), ("body:17", "17C"), ("body:17", "17D"), ("body:17", "17E")] := by decide +kernel
theorem instr_834_external : externalFaults statuteIndex instr_834 = [("body:2", "Capital Issues (Continuance of Control) Act, 1947"), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:14", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:17", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:17G", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:18", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:23", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:30", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:37", "Companies Act, 1913"), ("body:46", "Evidence Act, 1872"), ("body:49", "Wealth Tax Act, 1963"), ("body:49", "Income Tax Ordinance, 1979"), ("body:55", "State Bank of Pakistan Ordinance, 1955"), ("body:55", "State Bank of Pakistan Ordinance, 1955")] := by decide +kernel
theorem instr_834_defrefs : defRefFaults instr_834 = [] := by decide +kernel

-- ORD-LXVII-2001: State Bank of Pakistan (SBP) Banking Services Corporation Ordinance, 2001
def instr_835_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Act", "def:Bank", "def:Board", "def:Chairman", "def:Committee of Directors", "def:Director", "def:Governor", "def:Managing Director", "def:regulations", "def:rules", "def:seal", "def:State Bank", "def:Transfer Date", "def:Transfer Order", "def:Transferred Employees", "def:Transferred Undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(5)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "24A", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov"] }]
def instr_835_defs : List String :=
  ["Act", "Bank", "Board", "Chairman", "Committee of Directors", "Director", "Governor", "Managing Director", "regulations", "rules", "seal", "State Bank", "Transfer Date", "Transfer Order", "Transferred Employees", "Transferred Undertaking"]
def instr_835_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "11", 10), ("body:2", "9", 8), ("body:2", "15", 14), ("body:2", "15", 14), ("body:6", "15", 14), ("body:10", "9", 8), ("body:15", "5", 4), ("body:18", "5", 4)]
def instr_835_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 833), ("body:5", "ACT-XXXIII-1956", 833), ("body:10", "Companies Ordinance, 1984", 962), ("body:10", "ORD-LVII-1962", 49), ("body:13", "ORD-X-1961", 87), ("body:15", "ACT-VII-1947", 276), ("body:15", "ORD-LVII-1962", 49), ("body:15", "ACT-XVIII-1944", 742), ("body:15", "ACT-X-1920", 799), ("body:15", "ACT-II-1899", 829), ("body:18", "ORD-LVII-1962", 49), ("body:18", "ACT-VII-1947", 276), ("body:19", "ACT-VII-1947", 276), ("body:19", "ACT-VII-1947", 276), ("body:19", "ACT-VII-1947", 276), ("body:21", "PO-X-1984", 755), ("body:21", "ACT-V-1908", 108), ("body:21", "PO-X-1984", 755), ("body:22", "ACT-XLV-1860", 652), ("body:25", "Wealth Tax Act, 1963", 962), ("body:25", "Income Tax Ordinance, 1979", 962), ("body:29", "ORD-LVII-1962", 49)]
def instr_835_defRefs : List (String × String × Nat) :=
  []
def instr_835 : Instr :=
  { code := "ORD-LXVII-2001",
    title := "State Bank of Pakistan (SBP) Banking Services Corporation Ordinance, 2001",
    year := 2001,
    sections := instr_835_sections,
    defs := instr_835_defs,
    internalRefs := instr_835_internalRefs,
    externalRefs := instr_835_externalRefs,
    defRefs := instr_835_defRefs }
theorem instr_835_internal : internalFaults instr_835 = [] := by decide +kernel
theorem instr_835_omitted : omittedRefFaults instr_835 = [] := by decide +kernel
theorem instr_835_external : externalFaults statuteIndex instr_835 = [("body:10", "Companies Ordinance, 1984"), ("body:25", "Wealth Tax Act, 1963"), ("body:25", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_835_defrefs : defRefFaults instr_835 = [] := by decide +kernel

-- ORD-VI-1981: State Immunity Ordinance, 1981
def instr_836_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Court"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_836_defs : List String :=
  ["Court"]
def instr_836_internalRefs : List (String × String × Nat) :=
  [("body:4", "14", 13), ("body:11", "5", 4), ("body:11", "6", 5), ("body:15", "14", 13), ("body:15", "14", 13), ("body:15", "13", 12), ("body:17", "6", 5), ("body:17", "12", 11), ("body:18", "13", 12)]
def instr_836_externalRefs : List (String × String × Nat) :=
  [("body:17", "ACT-IX-1972", 175), ("body:19", "ACT-V-1908", 108)]
def instr_836_defRefs : List (String × String × Nat) :=
  []
def instr_836 : Instr :=
  { code := "ORD-VI-1981",
    title := "State Immunity Ordinance, 1981",
    year := 1981,
    sections := instr_836_sections,
    defs := instr_836_defs,
    internalRefs := instr_836_internalRefs,
    externalRefs := instr_836_externalRefs,
    defRefs := instr_836_defRefs }
theorem instr_836_internal : internalFaults instr_836 = [] := by decide +kernel
theorem instr_836_omitted : omittedRefFaults instr_836 = [] := by decide +kernel
theorem instr_836_external : externalFaults statuteIndex instr_836 = [] := by decide +kernel
theorem instr_836_defrefs : defRefFaults instr_836 = [] := by decide +kernel

-- ACT-VII-2023: State-owned Enterprises (Governance and Operations) Act, 2023
def instr_837_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:articles", "def:board", "def:chief executive officer", "def:controlled by the Government", "def:commercial state-owned enterprise", "def:company", "def:director", "def:nominee director", "def:independent director", "def:owned by the Federal Government", "def:prescribed", "def:public service obligation", "def:public service obligation agreement", "def:Schedule", "def:state-owned enterprise", "def:statutory state-owned enterprise"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(3)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(j)", "cl:(k)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "expl"] }]
def instr_837_defs : List String :=
  ["articles", "board", "chief executive officer", "controlled by the Government", "commercial state-owned enterprise", "company", "director", "nominee director", "independent director", "owned by the Federal Government", "prescribed", "public service obligation", "public service obligation agreement", "Schedule", "state-owned enterprise", "statutory state-owned enterprise"]
def instr_837_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "2", 1), ("body:4", "29", 28), ("body:4", "10", 9), ("body:4", "3", 2), ("body:4", "8", 7), ("body:4", "18", 17), ("body:4", "20", 19), ("body:4", "21", 20), ("body:4", "24", 23), ("body:4", "28", 27), ("body:4", "32", 31), ("body:4", "31", 30), ("body:4", "31", 30), ("body:4", "31", 30), ("body:4", "34", 33), ("body:4", "33", 32), ("body:4", "7", 6), ("body:10", "10", 9), ("body:13", "10", 9), ("body:13", "13", 12), ("body:31", "32", 31), ("body:37", "3", 2), ("body:37", "8", 7), ("body:37", "16", 15), ("body:37", "19", 18), ("body:37", "25", 24)]
def instr_837_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XIX-2017", 113), ("body:3", "ACT-XIX-2017", 113), ("body:10", "ACT-XIX-2017", 113), ("body:13", "ACT-XIX-2017", 113), ("body:17", "ORD-XXII-2002", 751), ("body:17", "ORD-XXII-2002", 751)]
def instr_837_defRefs : List (String × String × Nat) :=
  []
def instr_837 : Instr :=
  { code := "ACT-VII-2023",
    title := "State-owned Enterprises (Governance and Operations) Act, 2023",
    year := 2023,
    sections := instr_837_sections,
    defs := instr_837_defs,
    internalRefs := instr_837_internalRefs,
    externalRefs := instr_837_externalRefs,
    defRefs := instr_837_defRefs }
theorem instr_837_internal : internalFaults instr_837 = [] := by decide +kernel
theorem instr_837_omitted : omittedRefFaults instr_837 = [] := by decide +kernel
theorem instr_837_external : externalFaults statuteIndex instr_837 = [] := by decide +kernel
theorem instr_837_defrefs : defRefFaults instr_837 = [] := by decide +kernel

-- ACT-XV-2012: Stock Exchange (Corporatisation, Demutualization and Integration) Act, 2012
def instr_838_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "ss:(2)", "def:assets", "def:blocked account", "def:CDC", "def:Commission", "def:Committee", "def:Companies Ordinance", "def:Connected Person", "def:corporatisation", "def:date of corporatisation", "def:date of demutualization", "def:demutualization", "def:financial institution", "def:first directors", "def:initial shareholders", "def:integration", "def:liabilities", "def:member", "def:prescribe or prescribed", "def:scheme of integration", "def:Securities Ordinance", "def:security", "def:shareholders", "def:stakeholders", "def:stock exchange", "def:strategic investor", "def:substantial shareholder", "def:trading right entitlement certificate or TRE certificate", "def:trading right entitlement certificate holder or TRE certificate holder", "def:undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "expl", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] }]
def instr_838_defs : List String :=
  ["assets", "blocked account", "CDC", "Commission", "Committee", "Companies Ordinance", "Connected Person", "corporatisation", "date of corporatisation", "date of demutualization", "demutualization", "financial institution", "first directors", "initial shareholders", "integration", "liabilities", "member", "prescribe or prescribed", "scheme of integration", "Securities Ordinance", "security", "shareholders", "stakeholders", "stock exchange", "strategic investor", "substantial shareholder", "trading right entitlement certificate or TRE certificate", "trading right entitlement certificate holder or TRE certificate holder", "undertaking"]
def instr_838_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "12", 11), ("body:2", "5", 4), ("body:2", "16", 15), ("body:3", "4", 3), ("body:3", "4", 3), ("body:4", "12", 11), ("body:5", "4", 3), ("body:5", "4", 3), ("body:5", "12", 11), ("body:5", "5", 4), ("body:6", "5", 4), ("body:8", "6", 5), ("body:9", "12", 11), ("body:9", "12", 11), ("body:12", "12", 11), ("body:13", "12", 11), ("body:13", "12", 11), ("body:13", "12", 11), ("body:14", "12", 11), ("body:16", "5", 4), ("body:16", "5", 4), ("body:18", "17", 16)]
def instr_838_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:13", "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002", 962), ("body:16", "Companies Ordinance, 1984", 962), ("body:26", "ACT-XLII-1997", 801)]
def instr_838_defRefs : List (String × String × Nat) :=
  []
def instr_838 : Instr :=
  { code := "ACT-XV-2012",
    title := "Stock Exchange (Corporatisation, Demutualization and Integration) Act, 2012",
    year := 2012,
    sections := instr_838_sections,
    defs := instr_838_defs,
    internalRefs := instr_838_internalRefs,
    externalRefs := instr_838_externalRefs,
    defRefs := instr_838_defRefs }
theorem instr_838_internal : internalFaults instr_838 = [] := by decide +kernel
theorem instr_838_omitted : omittedRefFaults instr_838 = [] := by decide +kernel
theorem instr_838_external : externalFaults statuteIndex instr_838 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:13", "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002"), ("body:16", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_838_defrefs : defRefFaults instr_838 = [] := by decide +kernel

-- ACT-XXXIX-1925: Succession Act, 1925
def instr_839_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:administrator", "def:codicil", "def:District Judge", "def:executor", "def:Pakistan Christian", "def:minor", "def:minority", "def:probate", "def:Province", "def:will"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(c)", "prov"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["expl", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "70", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "72", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["expl", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)"] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "128", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "141", omitted := false, subs := [] },
   { ctx := "body", label := "142", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := ["expl", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := [] },
   { ctx := "body", label := "167", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "168", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "169", omitted := false, subs := [] },
   { ctx := "body", label := "170", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "171", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "173", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "174", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := [] },
   { ctx := "body", label := "178", omitted := false, subs := [] },
   { ctx := "body", label := "179", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := [] },
   { ctx := "body", label := "186", omitted := false, subs := [] },
   { ctx := "body", label := "187", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "188", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "189", omitted := false, subs := [] },
   { ctx := "body", label := "190", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "192", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "193", omitted := false, subs := [] },
   { ctx := "body", label := "194", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "195", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "196", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "197", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "198", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "199", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "200", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "201", omitted := false, subs := [] },
   { ctx := "body", label := "202", omitted := false, subs := [] },
   { ctx := "body", label := "203", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "204", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := [] },
   { ctx := "body", label := "207", omitted := false, subs := [] },
   { ctx := "body", label := "208", omitted := false, subs := [] },
   { ctx := "body", label := "209", omitted := false, subs := [] },
   { ctx := "body", label := "210", omitted := false, subs := [] },
   { ctx := "body", label := "211", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "212", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "213", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "214", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(v)", "ss:(2)"] },
   { ctx := "body", label := "215", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "217", omitted := false, subs := [] },
   { ctx := "body", label := "218", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "219", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "220", omitted := false, subs := [] },
   { ctx := "body", label := "221", omitted := false, subs := [] },
   { ctx := "body", label := "222", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "223", omitted := false, subs := [] },
   { ctx := "body", label := "224", omitted := false, subs := [] },
   { ctx := "body", label := "225", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "226", omitted := false, subs := [] },
   { ctx := "body", label := "227", omitted := false, subs := [] },
   { ctx := "body", label := "228", omitted := false, subs := [] },
   { ctx := "body", label := "229", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "230", omitted := false, subs := [] },
   { ctx := "body", label := "231", omitted := false, subs := [] },
   { ctx := "body", label := "232", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "233", omitted := false, subs := [] },
   { ctx := "body", label := "234", omitted := false, subs := [] },
   { ctx := "body", label := "235", omitted := false, subs := [] },
   { ctx := "body", label := "236", omitted := false, subs := [] },
   { ctx := "body", label := "237", omitted := false, subs := [] },
   { ctx := "body", label := "238", omitted := false, subs := [] },
   { ctx := "body", label := "239", omitted := false, subs := [] },
   { ctx := "body", label := "240", omitted := false, subs := [] },
   { ctx := "body", label := "241", omitted := false, subs := [] },
   { ctx := "body", label := "242", omitted := false, subs := [] },
   { ctx := "body", label := "243", omitted := false, subs := [] },
   { ctx := "body", label := "244", omitted := false, subs := [] },
   { ctx := "body", label := "245", omitted := false, subs := [] },
   { ctx := "body", label := "246", omitted := false, subs := [] },
   { ctx := "body", label := "247", omitted := false, subs := [] },
   { ctx := "body", label := "248", omitted := false, subs := [] },
   { ctx := "body", label := "249", omitted := false, subs := [] },
   { ctx := "body", label := "250", omitted := false, subs := [] },
   { ctx := "body", label := "251", omitted := false, subs := [] },
   { ctx := "body", label := "252", omitted := false, subs := [] },
   { ctx := "body", label := "253", omitted := false, subs := [] },
   { ctx := "body", label := "254", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "255", omitted := false, subs := [] },
   { ctx := "body", label := "256", omitted := false, subs := [] },
   { ctx := "body", label := "257", omitted := false, subs := [] },
   { ctx := "body", label := "258", omitted := false, subs := [] },
   { ctx := "body", label := "259", omitted := false, subs := [] },
   { ctx := "body", label := "260", omitted := false, subs := [] },
   { ctx := "body", label := "261", omitted := false, subs := [] },
   { ctx := "body", label := "262", omitted := false, subs := [] },
   { ctx := "body", label := "263", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "264", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "265", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "266", omitted := false, subs := [] },
   { ctx := "body", label := "267", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "268", omitted := false, subs := [] },
   { ctx := "body", label := "269", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "270", omitted := false, subs := [] },
   { ctx := "body", label := "271", omitted := false, subs := [] },
   { ctx := "body", label := "272", omitted := false, subs := [] },
   { ctx := "body", label := "273", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "274", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "275", omitted := false, subs := [] },
   { ctx := "body", label := "276", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "277", omitted := false, subs := [] },
   { ctx := "body", label := "278", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "279", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "280", omitted := false, subs := [] },
   { ctx := "body", label := "281", omitted := false, subs := [] },
   { ctx := "body", label := "282", omitted := false, subs := [] },
   { ctx := "body", label := "283", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "284", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "285", omitted := false, subs := [] },
   { ctx := "body", label := "286", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "287", omitted := false, subs := [] },
   { ctx := "body", label := "288", omitted := false, subs := [] },
   { ctx := "body", label := "289", omitted := false, subs := [] },
   { ctx := "body", label := "290", omitted := false, subs := [] },
   { ctx := "body", label := "291", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "292", omitted := false, subs := [] },
   { ctx := "body", label := "293", omitted := false, subs := [] },
   { ctx := "body", label := "294", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "295", omitted := false, subs := [] },
   { ctx := "body", label := "296", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "297", omitted := false, subs := [] },
   { ctx := "body", label := "298", omitted := false, subs := [] },
   { ctx := "body", label := "299", omitted := false, subs := [] },
   { ctx := "body", label := "300", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "301", omitted := false, subs := [] },
   { ctx := "body", label := "302", omitted := false, subs := [] },
   { ctx := "body", label := "303", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "304", omitted := false, subs := [] },
   { ctx := "body", label := "305", omitted := false, subs := [] },
   { ctx := "body", label := "306", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "307", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(iii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "308", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "309", omitted := false, subs := [] },
   { ctx := "body", label := "310", omitted := false, subs := [] },
   { ctx := "body", label := "311", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "312", omitted := false, subs := [] },
   { ctx := "body", label := "313", omitted := false, subs := [] },
   { ctx := "body", label := "314", omitted := false, subs := [] },
   { ctx := "body", label := "315", omitted := false, subs := [] },
   { ctx := "body", label := "316", omitted := false, subs := [] },
   { ctx := "body", label := "317", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "318", omitted := false, subs := [] },
   { ctx := "body", label := "319", omitted := false, subs := [] },
   { ctx := "body", label := "320", omitted := false, subs := [] },
   { ctx := "body", label := "321", omitted := false, subs := [] },
   { ctx := "body", label := "322", omitted := false, subs := [] },
   { ctx := "body", label := "323", omitted := false, subs := [] },
   { ctx := "body", label := "324", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "325", omitted := false, subs := [] },
   { ctx := "body", label := "326", omitted := false, subs := [] },
   { ctx := "body", label := "327", omitted := false, subs := [] },
   { ctx := "body", label := "328", omitted := false, subs := [] },
   { ctx := "body", label := "329", omitted := false, subs := [] },
   { ctx := "body", label := "330", omitted := false, subs := [] },
   { ctx := "body", label := "331", omitted := false, subs := [] },
   { ctx := "body", label := "332", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "333", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "334", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "335", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "336", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "337", omitted := false, subs := [] },
   { ctx := "body", label := "338", omitted := false, subs := [] },
   { ctx := "body", label := "339", omitted := false, subs := [] },
   { ctx := "body", label := "340", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "341", omitted := false, subs := [] },
   { ctx := "body", label := "342", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "343", omitted := false, subs := [] },
   { ctx := "body", label := "344", omitted := false, subs := [] },
   { ctx := "body", label := "345", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "346", omitted := false, subs := [] },
   { ctx := "body", label := "347", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "348", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "349", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "350", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "351", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "352", omitted := false, subs := [] },
   { ctx := "body", label := "353", omitted := false, subs := [] },
   { ctx := "body", label := "354", omitted := false, subs := [] },
   { ctx := "body", label := "355", omitted := false, subs := [] },
   { ctx := "body", label := "356", omitted := false, subs := [] },
   { ctx := "body", label := "357", omitted := false, subs := [] },
   { ctx := "body", label := "358", omitted := false, subs := [] },
   { ctx := "body", label := "359", omitted := false, subs := [] },
   { ctx := "body", label := "360", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "361", omitted := false, subs := [] },
   { ctx := "body", label := "362", omitted := false, subs := [] },
   { ctx := "body", label := "363", omitted := false, subs := [] },
   { ctx := "body", label := "364", omitted := false, subs := [] },
   { ctx := "body", label := "365", omitted := false, subs := [] },
   { ctx := "body", label := "366", omitted := false, subs := [] },
   { ctx := "body", label := "367", omitted := false, subs := [] },
   { ctx := "body", label := "368", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "369", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "370", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "371", omitted := false, subs := [] },
   { ctx := "body", label := "372", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "373", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "374", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "375", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "376", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "377", omitted := false, subs := [] },
   { ctx := "body", label := "378", omitted := false, subs := [] },
   { ctx := "body", label := "379", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "380", omitted := false, subs := [] },
   { ctx := "body", label := "381", omitted := false, subs := [] },
   { ctx := "body", label := "382", omitted := false, subs := [] },
   { ctx := "body", label := "383", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "384", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "385", omitted := false, subs := [] },
   { ctx := "body", label := "386", omitted := false, subs := [] },
   { ctx := "body", label := "387", omitted := false, subs := [] },
   { ctx := "body", label := "388", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "389", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "390", omitted := false, subs := [] },
   { ctx := "body", label := "391", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "392", omitted := true, subs := [] },
   { ctx := "sch2", label := "partI", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch2", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch3", label := "117", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch3", label := "4", omitted := false, subs := [] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] }]
def instr_839_defs : List String :=
  ["administrator", "codicil", "District Judge", "executor", "Pakistan Christian", "minor", "minority", "probate", "Province", "will"]
def instr_839_internalRefs : List (String × String × Nat) :=
  [("body:3", "5", 4), ("body:3", "49", 49), ("body:3", "58", 58), ("body:3", "191", 191), ("body:3", "212", 212), ("body:3", "213", 213), ("body:3", "215", 215), ("body:3", "369", 369), ("body:22", "21", 20), ("body:33", "33A", 33), ("body:33A", "33", 32), ("body:36", "37", 37), ("body:36", "40", 40), ("body:41", "42", 42), ("body:41", "48", 48), ("body:58", "57", 57), ("body:65", "66", 66), ("body:79", "78", 78), ("body:81", "89", 89), ("body:87", "118", 118), ("body:103", "118", 118), ("body:115", "113", 113), ("body:115", "114", 114), ("body:115", "113", 113), ("body:115", "114", 114), ("body:116", "113", 113), ("body:116", "114", 114), ("body:116", "114", 114), ("body:116", "114", 114), ("body:131", "120", 120), ("body:131", "121", 121), ("body:131", "122", 122), ("body:131", "123", 123), ("body:131", "124", 124), ("body:131", "125", 125), ("body:131", "126", 126), ("body:131", "127", 127), ("body:131", "129", 129), ("body:131", "130", 130), ("body:132", "131", 131), ("body:133", "105", 105), ("body:135", "120", 120), ("body:135", "120", 120), ("body:181", "180", 180), ("body:182", "180", 180), ("body:182", "181", 181), ("body:186", "180", 180), ("body:186", "185", 185), ("body:213", "57", 57), ("body:219", "218", 218), ("body:242", "241", 241), ("body:243", "241", 241), ("body:264", "57", 57), ("body:274", "273", 273), ("body:274", "273", 273), ("body:274", "276", 276), ("body:274", "278", 278), ("body:276", "237", 237), ("body:276", "238", 238), ("body:276", "239", 239), ("body:279", "273", 273), ("body:279", "276", 276), ("body:279", "278", 278), ("body:279", "273", 273), ("body:291", "241", 241), ("body:291", "241", 241), ("body:298", "57", 57), ("body:300", "57", 57), ("body:307", "211", 211), ("body:307", "211", 211), ("body:342", "341", 341), ("body:343", "341", 341), ("body:345", "341", 341), ("body:347", "345", 345), ("body:347", "346", 346), ("body:358", "137", 137), ("body:358", "137", 137), ("body:362", "361", 361), ("body:362", "361", 361), ("body:367", "360", 360), ("body:370", "212", 212), ("body:370", "213", 213), ("body:372", "370", 370), ("body:375", "373", 373), ("body:376", "375", 375), ("body:381", "370", 370), ("body:386", "383", 383), ("body:386", "384", 384), ("body:388", "384", 384), ("body:389", "386", 386), ("body:390", "370", 370), ("body:390", "372", 372), ("body:390", "374", 374), ("body:390", "375", 375), ("body:390", "376", 376), ("body:390", "377", 377), ("body:390", "378", 378), ("body:390", "379", 379), ("body:390", "381", 381), ("body:390", "383", 383), ("body:390", "384", 384), ("body:390", "387", 387), ("body:390", "388", 388), ("body:390", "389", 389), ("body:390", "317", 317), ("sch2:partI", "54", 54), ("sch2:partII", "55", 55), ("sch3:4", "70", 70)]
def instr_839_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 439), ("body:3", "Indian Succession Act, 1865", 962), ("body:33A", "ACT-III-1872", 824), ("body:214", "ACT-III-1913", 6), ("body:267", "ACT-XLV-1860", 652), ("body:268", "ACT-V-1908", 108), ("body:282", "ACT-XLV-1860", 652), ("body:295", "ACT-V-1908", 108), ("body:299", "ACT-V-1908", 108), ("body:306", "ACT-XLV-1860", 652), ("body:309", "ACT-III-1913", 6), ("body:317", "ACT-XLV-1860", 652), ("body:372", "ACT-V-1908", 108), ("body:372", "ACT-XLV-1860", 652), ("body:379", "ACT-VII-1870", 145), ("body:382", "ACT-VII-1870", 145), ("body:384", "ACT-V-1908", 108), ("body:384", "ACT-V-1908", 108), ("body:388", "ACT-V-1908", 108), ("body:391", "ACT-III-1913", 6)]
def instr_839_defRefs : List (String × String × Nat) :=
  [("body:101", "will", 9)]
def instr_839 : Instr :=
  { code := "ACT-XXXIX-1925",
    title := "Succession Act, 1925",
    year := 1925,
    sections := instr_839_sections,
    defs := instr_839_defs,
    internalRefs := instr_839_internalRefs,
    externalRefs := instr_839_externalRefs,
    defRefs := instr_839_defRefs }
theorem instr_839_internal : internalFaults instr_839 = [] := by decide +kernel
theorem instr_839_omitted : omittedRefFaults instr_839 = [] := by decide +kernel
theorem instr_839_external : externalFaults statuteIndex instr_839 = [("body:3", "Indian Succession Act, 1865")] := by decide +kernel
theorem instr_839_defrefs : defRefFaults instr_839 = [] := by decide +kernel

-- ORD-XX-1970: Sugar Export Subsidy Fund Ordinance, 1970
def instr_840_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:export", "def:prescribed", "def:sugar-cane"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_840_defs : List String :=
  ["export", "prescribed", "sugar-cane"]
def instr_840_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_840_externalRefs : List (String × String × Nat) :=
  []
def instr_840_defRefs : List (String × String × Nat) :=
  []
def instr_840 : Instr :=
  { code := "ORD-XX-1970",
    title := "Sugar Export Subsidy Fund Ordinance, 1970",
    year := 1970,
    sections := instr_840_sections,
    defs := instr_840_defs,
    internalRefs := instr_840_internalRefs,
    externalRefs := instr_840_externalRefs,
    defRefs := instr_840_defRefs }
theorem instr_840_internal : internalFaults instr_840 = [] := by decide +kernel
theorem instr_840_omitted : omittedRefFaults instr_840 = [] := by decide +kernel
theorem instr_840_external : externalFaults statuteIndex instr_840 = [] := by decide +kernel
theorem instr_840_defrefs : defRefFaults instr_840 = [] := by decide +kernel

-- ACT-XV-1934: SugarCane Act, 1934
def instr_841_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "def:controlled area", "def:factory", "def:sugar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_841_defs : List String :=
  ["controlled area", "factory", "sugar"]
def instr_841_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:6", "5", 4), ("body:7", "3", 2)]
def instr_841_externalRefs : List (String × String × Nat) :=
  []
def instr_841_defRefs : List (String × String × Nat) :=
  []
def instr_841 : Instr :=
  { code := "ACT-XV-1934",
    title := "SugarCane Act, 1934",
    year := 1934,
    sections := instr_841_sections,
    defs := instr_841_defs,
    internalRefs := instr_841_internalRefs,
    externalRefs := instr_841_externalRefs,
    defRefs := instr_841_defRefs }
theorem instr_841_internal : internalFaults instr_841 = [] := by decide +kernel
theorem instr_841_omitted : omittedRefFaults instr_841 = [] := by decide +kernel
theorem instr_841_external : externalFaults statuteIndex instr_841 = [] := by decide +kernel
theorem instr_841_defrefs : defRefFaults instr_841 = [] := by decide +kernel

-- PK-1887-SUITS-VALUATION-ACT-1887: Suits Valuation Act, 1887
def instr_842_sections : List Section :=
  []
def instr_842_defs : List String :=
  []
def instr_842_internalRefs : List (String × String × Nat) :=
  []
def instr_842_externalRefs : List (String × String × Nat) :=
  []
def instr_842_defRefs : List (String × String × Nat) :=
  []
def instr_842 : Instr :=
  { code := "PK-1887-SUITS-VALUATION-ACT-1887",
    title := "Suits Valuation Act, 1887",
    year := 1887,
    sections := instr_842_sections,
    defs := instr_842_defs,
    internalRefs := instr_842_internalRefs,
    externalRefs := instr_842_externalRefs,
    defRefs := instr_842_defRefs }
theorem instr_842_internal : internalFaults instr_842 = [] := by decide +kernel
theorem instr_842_omitted : omittedRefFaults instr_842 = [] := by decide +kernel
theorem instr_842_external : externalFaults statuteIndex instr_842 = [] := by decide +kernel
theorem instr_842_defrefs : defRefFaults instr_842 = [] := by decide +kernel

-- ACT-VII-1887: Suits Valuation Act, 1887
def instr_843_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_843_defs : List String :=
  []
def instr_843_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2)]
def instr_843_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VII-1870", 145), ("body:8", "ACT-VII-1870", 145), ("body:8", "ACT-VII-1870", 145), ("body:9", "ACT-VII-1870", 145), ("body:9", "ACT-VII-1870", 145), ("body:11", "ACT-V-1908", 108), ("body:11", "ACT-V-1908", 108)]
def instr_843_defRefs : List (String × String × Nat) :=
  []
def instr_843 : Instr :=
  { code := "ACT-VII-1887",
    title := "Suits Valuation Act, 1887",
    year := 1887,
    sections := instr_843_sections,
    defs := instr_843_defs,
    internalRefs := instr_843_internalRefs,
    externalRefs := instr_843_externalRefs,
    defRefs := instr_843_defRefs }
theorem instr_843_internal : internalFaults instr_843 = [] := by decide +kernel
theorem instr_843_omitted : omittedRefFaults instr_843 = [] := by decide +kernel
theorem instr_843_external : externalFaults statuteIndex instr_843 = [] := by decide +kernel
theorem instr_843_defrefs : defRefFaults instr_843 = [] := by decide +kernel

-- ACT-VIII-2020: Superior Courts (Court Dress and Mode of Address) Order (Repeal) Act, 2020
def instr_844_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_844_defs : List String :=
  []
def instr_844_internalRefs : List (String × String × Nat) :=
  []
def instr_844_externalRefs : List (String × String × Nat) :=
  [("body:2", "Superior Courts (Court Dress and Mode of Address) Order, 1980", 962)]
def instr_844_defRefs : List (String × String × Nat) :=
  []
def instr_844 : Instr :=
  { code := "ACT-VIII-2020",
    title := "Superior Courts (Court Dress and Mode of Address) Order (Repeal) Act, 2020",
    year := 2020,
    sections := instr_844_sections,
    defs := instr_844_defs,
    internalRefs := instr_844_internalRefs,
    externalRefs := instr_844_externalRefs,
    defRefs := instr_844_defRefs }
theorem instr_844_internal : internalFaults instr_844 = [] := by decide +kernel
theorem instr_844_omitted : omittedRefFaults instr_844 = [] := by decide +kernel
theorem instr_844_external : externalFaults statuteIndex instr_844 = [("body:2", "Superior Courts (Court Dress and Mode of Address) Order, 1980")] := by decide +kernel
theorem instr_844_defrefs : defRefFaults instr_844 = [] := by decide +kernel

-- ACT-XXXIII-1997: Supreme Court (Number of Judges) Act, 1997
def instr_845_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_845_defs : List String :=
  []
def instr_845_internalRefs : List (String × String × Nat) :=
  []
def instr_845_externalRefs : List (String × String × Nat) :=
  []
def instr_845_defRefs : List (String × String × Nat) :=
  []
def instr_845 : Instr :=
  { code := "ACT-XXXIII-1997",
    title := "Supreme Court (Number of Judges) Act, 1997",
    year := 1997,
    sections := instr_845_sections,
    defs := instr_845_defs,
    internalRefs := instr_845_internalRefs,
    externalRefs := instr_845_externalRefs,
    defRefs := instr_845_defRefs }
theorem instr_845_internal : internalFaults instr_845 = [] := by decide +kernel
theorem instr_845_omitted : omittedRefFaults instr_845 = [] := by decide +kernel
theorem instr_845_external : externalFaults statuteIndex instr_845 = [] := by decide +kernel
theorem instr_845_defrefs : defRefFaults instr_845 = [] := by decide +kernel

-- ACT-XVII-2023: Supreme Court (Practice and Procedure) Act, 2023
def instr_846_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "2A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "7B", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_846_defs : List String :=
  []
def instr_846_internalRefs : List (String × String × Nat) :=
  []
def instr_846_externalRefs : List (String × String × Nat) :=
  [("body:1", "Constitution (Twenty-sixth Amendment) Act, 2024", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:6", "the Constitution", 962)]
def instr_846_defRefs : List (String × String × Nat) :=
  []
def instr_846 : Instr :=
  { code := "ACT-XVII-2023",
    title := "Supreme Court (Practice and Procedure) Act, 2023",
    year := 2023,
    sections := instr_846_sections,
    defs := instr_846_defs,
    internalRefs := instr_846_internalRefs,
    externalRefs := instr_846_externalRefs,
    defRefs := instr_846_defRefs }
theorem instr_846_internal : internalFaults instr_846 = [] := by decide +kernel
theorem instr_846_omitted : omittedRefFaults instr_846 = [] := by decide +kernel
theorem instr_846_external : externalFaults statuteIndex instr_846 = [("body:1", "Constitution (Twenty-sixth Amendment) Act, 2024"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:6", "the Constitution")] := by decide +kernel
theorem instr_846_defrefs : defRefFaults instr_846 = [] := by decide +kernel

-- ACT-XXIII-2023: Supreme Court (Review of Judgments and Orders) Act, 2023
def instr_847_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_847_defs : List String :=
  []
def instr_847_internalRefs : List (String × String × Nat) :=
  []
def instr_847_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:5", "the Constitution", 962)]
def instr_847_defRefs : List (String × String × Nat) :=
  []
def instr_847 : Instr :=
  { code := "ACT-XXIII-2023",
    title := "Supreme Court (Review of Judgments and Orders) Act, 2023",
    year := 2023,
    sections := instr_847_sections,
    defs := instr_847_defs,
    internalRefs := instr_847_internalRefs,
    externalRefs := instr_847_externalRefs,
    defRefs := instr_847_defRefs }
theorem instr_847_internal : internalFaults instr_847 = [] := by decide +kernel
theorem instr_847_omitted : omittedRefFaults instr_847 = [] := by decide +kernel
theorem instr_847_external : externalFaults statuteIndex instr_847 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:5", "the Constitution")] := by decide +kernel
theorem instr_847_defrefs : defRefFaults instr_847 = [] := by decide +kernel

-- ACT-XXVII-1973: Supreme Court and High Court (Extension of Jurisdiction to certain Tribal Areas) Act, 1973
def instr_848_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_848_defs : List String :=
  []
def instr_848_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_848_externalRefs : List (String × String × Nat) :=
  []
def instr_848_defRefs : List (String × String × Nat) :=
  []
def instr_848 : Instr :=
  { code := "ACT-XXVII-1973",
    title := "Supreme Court and High Court (Extension of Jurisdiction to certain Tribal Areas) Act, 1973",
    year := 1973,
    sections := instr_848_sections,
    defs := instr_848_defs,
    internalRefs := instr_848_internalRefs,
    externalRefs := instr_848_externalRefs,
    defRefs := instr_848_defRefs }
theorem instr_848_internal : internalFaults instr_848 = [] := by decide +kernel
theorem instr_848_omitted : omittedRefFaults instr_848 = [] := by decide +kernel
theorem instr_848_external : externalFaults statuteIndex instr_848 = [] := by decide +kernel
theorem instr_848_defrefs : defRefFaults instr_848 = [] := by decide +kernel

-- ACT-X-2018: Supreme Court and High Court (Extension of Jurisdiction to Federally Administered Tribal Areas) Act, 2018
def instr_849_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_849_defs : List String :=
  []
def instr_849_internalRefs : List (String × String × Nat) :=
  []
def instr_849_externalRefs : List (String × String × Nat) :=
  []
def instr_849_defRefs : List (String × String × Nat) :=
  []
def instr_849 : Instr :=
  { code := "ACT-X-2018",
    title := "Supreme Court and High Court (Extension of Jurisdiction to Federally Administered Tribal Areas) Act, 2018",
    year := 2018,
    sections := instr_849_sections,
    defs := instr_849_defs,
    internalRefs := instr_849_internalRefs,
    externalRefs := instr_849_externalRefs,
    defRefs := instr_849_defRefs }
theorem instr_849_internal : internalFaults instr_849 = [] := by decide +kernel
theorem instr_849_omitted : omittedRefFaults instr_849 = [] := by decide +kernel
theorem instr_849_external : externalFaults statuteIndex instr_849 = [] := by decide +kernel
theorem instr_849_defrefs : defRefFaults instr_849 = [] := by decide +kernel

-- ACT-XXI-1991: Surrender of Illicit Arms Act, 1991
def instr_850_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "ss:(2)", "def:illicit arms", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_850_defs : List String :=
  ["illicit arms", "prescribed"]
def instr_850_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "2", 1), ("body:7", "2", 1), ("body:7", "2", 1), ("body:8", "4", 3), ("body:8", "5", 4), ("body:12", "11", 10)]
def instr_850_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XX-1965", 583), ("body:2", "ACT-VI-1908", 232), ("body:2", "ACT-IV-1884", 233), ("body:2", "ACT-XI-1878", 38), ("body:2", "ACT-IV-1884", 233), ("body:2", "ACT-VI-1908", 232), ("body:2", "ORD-XX-1965", 583), ("body:9", "ACT-V-1898", 109), ("body:11", "ORD-XX-1965", 583), ("body:11", "ACT-VI-1908", 232), ("body:11", "ACT-IV-1884", 233), ("body:11", "ACT-XI-1878", 38), ("body:13", "ORD-XX-1965", 583)]
def instr_850_defRefs : List (String × String × Nat) :=
  []
def instr_850 : Instr :=
  { code := "ACT-XXI-1991",
    title := "Surrender of Illicit Arms Act, 1991",
    year := 1991,
    sections := instr_850_sections,
    defs := instr_850_defs,
    internalRefs := instr_850_internalRefs,
    externalRefs := instr_850_externalRefs,
    defRefs := instr_850_defRefs }
theorem instr_850_internal : internalFaults instr_850 = [] := by decide +kernel
theorem instr_850_omitted : omittedRefFaults instr_850 = [] := by decide +kernel
theorem instr_850_external : externalFaults statuteIndex instr_850 = [] := by decide +kernel
theorem instr_850_defrefs : defRefFaults instr_850 = [] := by decide +kernel

-- ORD-XV-2000: Survey for Documentation of National Economy Ordinance, 2000
def instr_851_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_851_defs : List String :=
  []
def instr_851_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_851_externalRefs : List (String × String × Nat) :=
  [("body:3", "Income Tax Ordinance, 1979", 962), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109)]
def instr_851_defRefs : List (String × String × Nat) :=
  []
def instr_851 : Instr :=
  { code := "ORD-XV-2000",
    title := "Survey for Documentation of National Economy Ordinance, 2000",
    year := 2000,
    sections := instr_851_sections,
    defs := instr_851_defs,
    internalRefs := instr_851_internalRefs,
    externalRefs := instr_851_externalRefs,
    defRefs := instr_851_defRefs }
theorem instr_851_internal : internalFaults instr_851 = [] := by decide +kernel
theorem instr_851_omitted : omittedRefFaults instr_851 = [] := by decide +kernel
theorem instr_851_external : externalFaults statuteIndex instr_851 = [("body:3", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_851_defrefs : defRefFaults instr_851 = [] := by decide +kernel

-- ACT-I-2014: Surveying and Mapping Act, 2014
def instr_852_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "def:aerial photography", "def:datum", "def:deposit works", "def:digital maps", "def:engineering maps", "def:gravity datum", "def:Government department", "def:geodetic datum", "def:geographical maps", "def:geospatial data", "def:imagery", "def:local plane coordinate system", "def:mapping", "def:national co-ordinate system", "def:National Naming Authority", "def:National Spatial Data Infrastructure", "def:prescribed", "def:photogrammetry", "def:public survey", "def:registered surveyor", "def:remote sensing", "def:registered organization", "def:survey", "def:satellite", "def:Survey of Pakistan", "def:Surveyor General of Pakistan", "def:survey mark", "def:sub-standard work", "def:topographical data", "def:vertical datum"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_852_defs : List String :=
  ["aerial photography", "datum", "deposit works", "digital maps", "engineering maps", "gravity datum", "Government department", "geodetic datum", "geographical maps", "geospatial data", "imagery", "local plane coordinate system", "mapping", "national co-ordinate system", "National Naming Authority", "National Spatial Data Infrastructure", "prescribed", "photogrammetry", "public survey", "registered surveyor", "remote sensing", "registered organization", "survey", "satellite", "Survey of Pakistan", "Surveyor General of Pakistan", "survey mark", "sub-standard work", "topographical data", "vertical datum"]
def instr_852_internalRefs : List (String × String × Nat) :=
  [("body:2", "19", 19)]
def instr_852_externalRefs : List (String × String × Nat) :=
  [("body:21", "ACT-V-1898", 109), ("body:25", "ACT-LXXI-1973", 102)]
def instr_852_defRefs : List (String × String × Nat) :=
  []
def instr_852 : Instr :=
  { code := "ACT-I-2014",
    title := "Surveying and Mapping Act, 2014",
    year := 2014,
    sections := instr_852_sections,
    defs := instr_852_defs,
    internalRefs := instr_852_internalRefs,
    externalRefs := instr_852_externalRefs,
    defRefs := instr_852_defRefs }
theorem instr_852_internal : internalFaults instr_852 = [] := by decide +kernel
theorem instr_852_omitted : omittedRefFaults instr_852 = [] := by decide +kernel
theorem instr_852_external : externalFaults statuteIndex instr_852 = [] := by decide +kernel
theorem instr_852_defrefs : defRefFaults instr_852 = [] := by decide +kernel

-- ACT-XL-1976-2: System of Sardari (Abolition) Act, 1976
def instr_853_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Sardar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_853_defs : List String :=
  ["Sardar"]
def instr_853_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_853_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 109), ("body:6", "(Abolition) Ordinance, 1976", 962)]
def instr_853_defRefs : List (String × String × Nat) :=
  []
def instr_853 : Instr :=
  { code := "ACT-XL-1976-2",
    title := "System of Sardari (Abolition) Act, 1976",
    year := 1976,
    sections := instr_853_sections,
    defs := instr_853_defs,
    internalRefs := instr_853_internalRefs,
    externalRefs := instr_853_externalRefs,
    defRefs := instr_853_defRefs }
theorem instr_853_internal : internalFaults instr_853 = [] := by decide +kernel
theorem instr_853_omitted : omittedRefFaults instr_853 = [] := by decide +kernel
theorem instr_853_external : externalFaults statuteIndex instr_853 = [("body:6", "(Abolition) Ordinance, 1976")] := by decide +kernel
theorem instr_853_defrefs : defRefFaults instr_853 = [] := by decide +kernel

-- ORD-XXVIII-1960: Tea (Control of Prices, Distribution and Movement) Ordinance, 1960
def instr_854_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:approved dealer", "def:appropriate Government", "def:bidder", "def:blender", "def:brewed tea", "def:broker", "def:Controller-General", "def:dealer", "def:importer", "def:prescribed", "def:retailer", "def:tea", "def:wholesaler"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(b)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] }]
def instr_854_defs : List String :=
  ["approved dealer", "appropriate Government", "bidder", "blender", "brewed tea", "broker", "Controller-General", "dealer", "importer", "prescribed", "retailer", "tea", "wholesaler"]
def instr_854_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:10", "9", 8), ("body:10", "9", 8), ("body:10", "9", 8)]
def instr_854_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-V-1898", 109), ("body:27", "ACT-V-1898", 109), ("body:28", "Evidence Act, 1872", 962)]
def instr_854_defRefs : List (String × String × Nat) :=
  []
def instr_854 : Instr :=
  { code := "ORD-XXVIII-1960",
    title := "Tea (Control of Prices, Distribution and Movement) Ordinance, 1960",
    year := 1960,
    sections := instr_854_sections,
    defs := instr_854_defs,
    internalRefs := instr_854_internalRefs,
    externalRefs := instr_854_externalRefs,
    defRefs := instr_854_defRefs }
theorem instr_854_internal : internalFaults instr_854 = [] := by decide +kernel
theorem instr_854_omitted : omittedRefFaults instr_854 = [] := by decide +kernel
theorem instr_854_external : externalFaults statuteIndex instr_854 = [("body:28", "Evidence Act, 1872")] := by decide +kernel
theorem instr_854_defrefs : defRefFaults instr_854 = [] := by decide +kernel

-- ORD-XLVI-1959: Tea Ordinance, 1959
def instr_855_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Board", "def:Collector", "def:Committee", "def:estate", "def:export", "def:owner", "def:prescribed", "def:tea", "def:tea seed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_855_defs : List String :=
  ["Board", "Collector", "Committee", "estate", "export", "owner", "prescribed", "tea", "tea seed"]
def instr_855_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "9", 8), ("body:16", "17", 17), ("body:23", "13A", 13), ("body:23", "17", 17)]
def instr_855_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:3", "Pakistan Tea Act, 1950", 962), ("body:17", "ACT-IV-1969", 150), ("body:27", "ACT-V-1898", 109), ("body:28", "Evidence Act, 1872", 962)]
def instr_855_defRefs : List (String × String × Nat) :=
  []
def instr_855 : Instr :=
  { code := "ORD-XLVI-1959",
    title := "Tea Ordinance, 1959",
    year := 1959,
    sections := instr_855_sections,
    defs := instr_855_defs,
    internalRefs := instr_855_internalRefs,
    externalRefs := instr_855_externalRefs,
    defRefs := instr_855_defRefs }
theorem instr_855_internal : internalFaults instr_855 = [] := by decide +kernel
theorem instr_855_omitted : omittedRefFaults instr_855 = [] := by decide +kernel
theorem instr_855_external : externalFaults statuteIndex instr_855 = [("body:3", "Pakistan Tea Act, 1950"), ("body:28", "Evidence Act, 1872")] := by decide +kernel
theorem instr_855_defrefs : defRefFaults instr_855 = [] := by decide +kernel

-- ORD-XXXIX-1962: Tea Plantations Labour Ordinance, 1962
def instr_856_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "scl:(iii)", "cl:(k)", "def:adolescent", "def:adult", "def:child", "def:day", "def:prescribed", "def:tea plantation", "def:week", "def:worker"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] }]
def instr_856_defs : List String :=
  ["adolescent", "adult", "child", "day", "prescribed", "tea plantation", "week", "worker"]
def instr_856_internalRefs : List (String × String × Nat) :=
  [("body:19", "31", 30), ("body:23", "24", 23), ("body:26", "27", 26), ("body:30", "27", 26), ("body:30", "28", 27), ("body:30", "27", 26), ("body:31", "18", 17), ("body:33", "10", 9), ("body:34", "24", 23)]
def instr_856_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 678), ("body:3", "ACT-XLV-1860", 652), ("body:42", "ACT-XXV-1934", 240)]
def instr_856_defRefs : List (String × String × Nat) :=
  []
def instr_856 : Instr :=
  { code := "ORD-XXXIX-1962",
    title := "Tea Plantations Labour Ordinance, 1962",
    year := 1962,
    sections := instr_856_sections,
    defs := instr_856_defs,
    internalRefs := instr_856_internalRefs,
    externalRefs := instr_856_externalRefs,
    defRefs := instr_856_defRefs }
theorem instr_856_internal : internalFaults instr_856 = [] := by decide +kernel
theorem instr_856_omitted : omittedRefFaults instr_856 = [] := by decide +kernel
theorem instr_856_external : externalFaults statuteIndex instr_856 = [] := by decide +kernel
theorem instr_856_defrefs : defRefFaults instr_856 = [] := by decide +kernel

-- ACT-XIII-1885: Telegraphs Act, 1885
def instr_857_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "def:telegraph", "def:telegraph officer", "def:message", "def:telegraph line", "def:post", "def:telegraph authority", "def:local authority", "def:works"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "25B", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "25C", omitted := false, subs := [] },
   { ctx := "body", label := "25D", omitted := false, subs := [] },
   { ctx := "body", label := "25E", omitted := false, subs := [] },
   { ctx := "body", label := "25F", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] }]
def instr_857_defs : List String :=
  ["telegraph", "telegraph officer", "message", "telegraph line", "post", "telegraph authority", "local authority", "works"]
def instr_857_internalRefs : List (String × String × Nat) :=
  [("body:8", "4", 3), ("body:12", "10", 10), ("body:12", "10", 10), ("body:12", "15", 15), ("body:15", "10", 10), ("body:15", "12", 12), ("body:15", "13", 13), ("body:16", "10", 10), ("body:16", "10", 10), ("body:17", "10", 10), ("body:19B", "4", 3), ("body:19B", "19A", 20), ("body:19B", "19A", 20), ("body:20", "4", 3), ("body:20A", "4", 3), ("body:22", "6", 5), ("body:24", "23", 26), ("body:24", "23", 26), ("body:25A", "25", 28), ("body:25A", "19A", 20), ("body:25F", "25B", 30)]
def instr_857_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 652), ("body:20", "ACT-V-1898", 109), ("body:25B", "ACT-XLV-1860", 652), ("body:25E", "ACT-V-1898", 109), ("body:31", "ACT-XLV-1860", 652)]
def instr_857_defRefs : List (String × String × Nat) :=
  []
def instr_857 : Instr :=
  { code := "ACT-XIII-1885",
    title := "Telegraphs Act, 1885",
    year := 1885,
    sections := instr_857_sections,
    defs := instr_857_defs,
    internalRefs := instr_857_internalRefs,
    externalRefs := instr_857_externalRefs,
    defRefs := instr_857_defRefs }
theorem instr_857_internal : internalFaults instr_857 = [] := by decide +kernel
theorem instr_857_omitted : omittedRefFaults instr_857 = [] := by decide +kernel
theorem instr_857_external : externalFaults statuteIndex instr_857 = [] := by decide +kernel
theorem instr_857_defrefs : defRefFaults instr_857 = [] := by decide +kernel

-- ACT-X-1992: Terrorist Affected Areas (Special Courts) Act, 1992
def instr_858_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "def:Code", "def:Government", "def:Civil armed forces", "def:Notification", "def:Public Prosecutor", "def:Schedule offence", "def:Special Court", "def:terrorist affected area", "def:Zone"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)", "expl", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] }]
def instr_858_defs : List String :=
  ["Code", "Government", "Civil armed forces", "Notification", "Public Prosecutor", "Schedule offence", "Special Court", "terrorist affected area", "Zone"]
def instr_858_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "6", 5), ("body:2", "3", 2), ("body:5", "4", 3), ("body:5", "4", 3), ("body:9", "6", 5), ("body:13", "10", 9), ("body:13", "10", 9)]
def instr_858_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:24", "Suppression of the Terrorist Activities (Special Courts) Act, 1975", 962), ("body:25", "ACT-XLV-1860", 652), ("sch1:1", "ACT-XLV-1860", 652), ("sch1:2", "ACT-XIII-1885", 856), ("sch1:3", "ACT-IX-1890", 762), ("sch1:4", "ACT-VI-1908", 232), ("sch1:5", "ACT-XI-1878", 38), ("sch1:6", "ORD-XX-1965", 583), ("sch1:7", "ACT-VII-1974", 705), ("sch1:8", "ACT-XXI-1991", 849)]
def instr_858_defRefs : List (String × String × Nat) :=
  []
def instr_858 : Instr :=
  { code := "ACT-X-1992",
    title := "Terrorist Affected Areas (Special Courts) Act, 1992",
    year := 1992,
    sections := instr_858_sections,
    defs := instr_858_defs,
    internalRefs := instr_858_internalRefs,
    externalRefs := instr_858_externalRefs,
    defRefs := instr_858_defRefs }
theorem instr_858_internal : internalFaults instr_858 = [] := by decide +kernel
theorem instr_858_omitted : omittedRefFaults instr_858 = [] := by decide +kernel
theorem instr_858_external : externalFaults statuteIndex instr_858 = [("body:24", "Suppression of the Terrorist Activities (Special Courts) Act, 1975")] := by decide +kernel
theorem instr_858_defrefs : defRefFaults instr_858 = [] := by decide +kernel

-- ACT-XXXV-1964: The Family Courts Act, 1964
def instr_859_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "def:Family Court", "def:Government", "def:party", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "scl:(ii)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(1a)", "ss:(1b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(d)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17A", omitted := false, subs := [] },
   { ctx := "body", label := "17B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "25A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(2a)", "ss:(2b)", "ss:(3)", "prov"] },
   { ctx := "body", label := "25B", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6A", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] }]
def instr_859_defs : List String :=
  ["Family Court", "Government", "party", "prescribed"]
def instr_859_internalRefs : List (String × String × Nat) :=
  [("body:8", "7", 6), ("body:8", "7", 6), ("body:9", "8", 7), ("body:9", "10", 9), ("body:9", "8", 7), ("body:9", "8", 7), ("body:17", "10", 9), ("body:17", "11", 10)]
def instr_859_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-VIII-1890", 301), ("body:1", "ACT-VIII-1890", 301), ("body:2", "ORD-VIII-1961", 479), ("body:2", "ACT-V-1908", 108), ("body:5", "ORD-VIII-1961", 479), ("body:5", "ORD-XLIV-1961", 120), ("body:5", "ACT-V-1898", 109), ("body:8", "ACT-V-1908", 108), ("body:8", "ACT-V-1908", 108), ("body:14", "ACT-VIII-1939", 180), ("body:15", "ACT-V-1908", 108), ("body:17", "ACT-V-1908", 108), ("body:17", "PO-X-1984", 755), ("body:17", "ACT-V-1908", 108), ("body:17", "Oaths Act, 1873", 962), ("body:19", "ACT-VII-1870", 145), ("body:20", "ACT-V-1898", 109), ("body:21", "ORD-VIII-1961", 479), ("body:21", "Muslims Family Laws Ordinance, 1961", 962), ("body:23", "ORD-VIII-1961", 479), ("body:23", "ORD-VIII-1961", 479), ("body:24", "ORD-VIII-1961", 479), ("body:24", "ORD-VIII-1961", 479), ("body:25", "ACT-VIII-1890", 301), ("body:25", "ACT-VIII-1890", 301), ("sch1:partII", "ACT-XLV-1860", 652)]
def instr_859_defRefs : List (String × String × Nat) :=
  []
def instr_859 : Instr :=
  { code := "ACT-XXXV-1964",
    title := "The Family Courts Act, 1964",
    year := 1964,
    sections := instr_859_sections,
    defs := instr_859_defs,
    internalRefs := instr_859_internalRefs,
    externalRefs := instr_859_externalRefs,
    defRefs := instr_859_defRefs }
theorem instr_859_internal : internalFaults instr_859 = [] := by decide +kernel
theorem instr_859_omitted : omittedRefFaults instr_859 = [] := by decide +kernel
theorem instr_859_external : externalFaults statuteIndex instr_859 = [("body:17", "Oaths Act, 1873"), ("body:21", "Muslims Family Laws Ordinance, 1961")] := by decide +kernel
theorem instr_859_defrefs : defRefFaults instr_859 = [] := by decide +kernel

-- ACT-XIII-2024: The International Islamic Institute for Peace (IIIP) Act, 2024
def instr_860_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Academic Council", "def:Act", "def:Authority", "def:Board", "def:Chancellor", "def:College or School", "def:Commission", "def:Controller", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Government", "def:Head of the department", "def:Institute", "def:Prescribed", "def:Registrar", "def:Representation Committee", "def:Review Panel", "def:Senate", "def:Syndicate", "def:Teacher", "def:Treasurer", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(6)", "ss:(7)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(e)", "cl:(d)", "cl:(f)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_860_defs : List String :=
  ["Academic Council", "Act", "Authority", "Board", "Chancellor", "College or School", "Commission", "Controller", "Dean", "Department", "Director", "Faculty", "Government", "Head of the department", "Institute", "Prescribed", "Registrar", "Representation Committee", "Review Panel", "Senate", "Syndicate", "Teacher", "Treasurer", "Vice-Chancellor"]
def instr_860_internalRefs : List (String × String × Nat) :=
  [("body:9", "19", 18)]
def instr_860_externalRefs : List (String × String × Nat) :=
  [("body:2", "International Islamic Institute for Peace Act 2021", 962), ("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311)]
def instr_860_defRefs : List (String × String × Nat) :=
  []
def instr_860 : Instr :=
  { code := "ACT-XIII-2024",
    title := "The International Islamic Institute for Peace (IIIP) Act, 2024",
    year := 2024,
    sections := instr_860_sections,
    defs := instr_860_defs,
    internalRefs := instr_860_internalRefs,
    externalRefs := instr_860_externalRefs,
    defRefs := instr_860_defRefs }
theorem instr_860_internal : internalFaults instr_860 = [] := by decide +kernel
theorem instr_860_omitted : omittedRefFaults instr_860 = [] := by decide +kernel
theorem instr_860_external : externalFaults statuteIndex instr_860 = [("body:2", "International Islamic Institute for Peace Act 2021")] := by decide +kernel
theorem instr_860_defrefs : defRefFaults instr_860 = [] := by decide +kernel

-- ACT-II-1901: Tolls (Army and Air Force) Act, 1901
def instr_861_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:authorised followers", "def:carriage", "def:ferry", "def:horse", "def:Irregular Corps", "def:Pakistan Reserve Forces", "def:landing-place", "def:public authority", "def:tolls"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "prov", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := true, subs := [] }]
def instr_861_defs : List String :=
  ["authorised followers", "carriage", "ferry", "horse", "Irregular Corps", "Pakistan Reserve Forces", "landing-place", "public authority", "tolls"]
def instr_861_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:5", "4", 3)]
def instr_861_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 762), ("body:2", "ACT-XLVII-1950", 573), ("body:2", "ACT-IX-1890", 762), ("body:2", "ACT-IV-1969", 150)]
def instr_861_defRefs : List (String × String × Nat) :=
  []
def instr_861 : Instr :=
  { code := "ACT-II-1901",
    title := "Tolls (Army and Air Force) Act, 1901",
    year := 1901,
    sections := instr_861_sections,
    defs := instr_861_defs,
    internalRefs := instr_861_internalRefs,
    externalRefs := instr_861_externalRefs,
    defRefs := instr_861_defRefs }
theorem instr_861_internal : internalFaults instr_861 = [] := by decide +kernel
theorem instr_861_omitted : omittedRefFaults instr_861 = [] := by decide +kernel
theorem instr_861_external : externalFaults statuteIndex instr_861 = [] := by decide +kernel
theorem instr_861_defrefs : defRefFaults instr_861 = [] := by decide +kernel

-- ACT-VIII-1851: Tolls Act, 1851
def instr_862_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "1B", omitted := true, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_862_defs : List String :=
  []
def instr_862_internalRefs : List (String × String × Nat) :=
  []
def instr_862_externalRefs : List (String × String × Nat) :=
  [("body:1", "Repealing Act, 1870", 962), ("body:9", "Devolution Act, 1920", 962)]
def instr_862_defRefs : List (String × String × Nat) :=
  []
def instr_862 : Instr :=
  { code := "ACT-VIII-1851",
    title := "Tolls Act, 1851",
    year := 1851,
    sections := instr_862_sections,
    defs := instr_862_defs,
    internalRefs := instr_862_internalRefs,
    externalRefs := instr_862_externalRefs,
    defRefs := instr_862_defRefs }
theorem instr_862_internal : internalFaults instr_862 = [] := by decide +kernel
theorem instr_862_omitted : omittedRefFaults instr_862 = [] := by decide +kernel
theorem instr_862_external : externalFaults statuteIndex instr_862 = [("body:1", "Repealing Act, 1870"), ("body:9", "Devolution Act, 1920")] := by decide +kernel
theorem instr_862_defrefs : defRefFaults instr_862 = [] := by decide +kernel

-- ACT-XXVIII-2022: Torture and Custodial Death (Prevention and Punishment) Act, 2022
def instr_863_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "def:Agency", "def:Code", "def:complaint", "def:complainant", "def:concerned division", "def:custody", "def:degrading treatment", "def:custodial death", "def:custodial rape", "def:Government", "def:malafide complaint", "def:torture", "def:aggrieved person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "8", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_863_defs : List String :=
  ["Agency", "Code", "complaint", "complainant", "concerned division", "custody", "degrading treatment", "custodial death", "custodial rape", "Government", "malafide complaint", "torture", "aggrieved person"]
def instr_863_internalRefs : List (String × String × Nat) :=
  [("body:11", "8", 7)]
def instr_863_externalRefs : List (String × String × Nat) :=
  [("body:2", "Federal Investigation Act, 1974", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:5", "ACT-VIII-1975", 251), ("body:8", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652)]
def instr_863_defRefs : List (String × String × Nat) :=
  []
def instr_863 : Instr :=
  { code := "ACT-XXVIII-2022",
    title := "Torture and Custodial Death (Prevention and Punishment) Act, 2022",
    year := 2022,
    sections := instr_863_sections,
    defs := instr_863_defs,
    internalRefs := instr_863_internalRefs,
    externalRefs := instr_863_externalRefs,
    defRefs := instr_863_defRefs }
theorem instr_863_internal : internalFaults instr_863 = [] := by decide +kernel
theorem instr_863_omitted : omittedRefFaults instr_863 = [] := by decide +kernel
theorem instr_863_external : externalFaults statuteIndex instr_863 = [("body:2", "Federal Investigation Act, 1974")] := by decide +kernel
theorem instr_863_defrefs : defRefFaults instr_863 = [] := by decide +kernel

-- ACT-III-2024: Toshakhana (Management and Regulation) Act, 2024
def instr_864_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "def:Government", "def:Toshakhana", "def:public office holder", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_864_defs : List String :=
  ["Government", "Toshakhana", "public office holder", "prescribed", "rules"]
def instr_864_internalRefs : List (String × String × Nat) :=
  []
def instr_864_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1970", 80)]
def instr_864_defRefs : List (String × String × Nat) :=
  []
def instr_864 : Instr :=
  { code := "ACT-III-2024",
    title := "Toshakhana (Management and Regulation) Act, 2024",
    year := 2024,
    sections := instr_864_sections,
    defs := instr_864_defs,
    internalRefs := instr_864_internalRefs,
    externalRefs := instr_864_externalRefs,
    defRefs := instr_864_defRefs }
theorem instr_864_internal : internalFaults instr_864 = [] := by decide +kernel
theorem instr_864_omitted : omittedRefFaults instr_864 = [] := by decide +kernel
theorem instr_864_external : externalFaults statuteIndex instr_864 = [] := by decide +kernel
theorem instr_864_defrefs : defRefFaults instr_864 = [] := by decide +kernel

-- ACT-III-2013: Trade Development authority of Pakistan Act, 2013
def instr_865_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "def:Authority", "def:Board", "def:Chairman", "def:Chief Executive", "def:civil servant", "def:Commerce and Trade Group", "def:Commerce and Trade Group officer", "def:committee", "def:critical success factors", "def:Directors-General", "def:EMDF", "def:EMDF Board", "def:employee", "def:Executive Committee", "def:exporter", "def:Export Promotion Bureau", "def:Fund", "def:key performance indicators", "def:member", "def:prescribed", "def:private sector person", "def:regulations", "def:resolution", "def:rules", "def:Secretary", "def:sectoral", "def:supply chain management"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "prov", "scl:(v)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_865_defs : List String :=
  ["Authority", "Board", "Chairman", "Chief Executive", "civil servant", "Commerce and Trade Group", "Commerce and Trade Group officer", "committee", "critical success factors", "Directors-General", "EMDF", "EMDF Board", "employee", "Executive Committee", "exporter", "Export Promotion Bureau", "Fund", "key performance indicators", "member", "prescribed", "private sector person", "regulations", "resolution", "rules", "Secretary", "sectoral", "supply chain management"]
def instr_865_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "12", 11), ("body:2", "5", 4), ("body:2", "15", 14), ("body:2", "12", 11), ("body:2", "23", 22), ("body:2", "6", 5), ("body:18", "12", 11), ("body:19", "18", 17), ("body:19", "18", 17), ("body:37", "8", 7), ("body:37", "8", 7)]
def instr_865_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 102), ("body:31", "ACT-XLV-1860", 652)]
def instr_865_defRefs : List (String × String × Nat) :=
  [("body:37", "Export Promotion Bureau", 15)]
def instr_865 : Instr :=
  { code := "ACT-III-2013",
    title := "Trade Development authority of Pakistan Act, 2013",
    year := 2013,
    sections := instr_865_sections,
    defs := instr_865_defs,
    internalRefs := instr_865_internalRefs,
    externalRefs := instr_865_externalRefs,
    defRefs := instr_865_defRefs }
theorem instr_865_internal : internalFaults instr_865 = [] := by decide +kernel
theorem instr_865_omitted : omittedRefFaults instr_865 = [] := by decide +kernel
theorem instr_865_external : externalFaults statuteIndex instr_865 = [] := by decide +kernel
theorem instr_865_defrefs : defRefFaults instr_865 = [] := by decide +kernel

-- ACT-LVI-2023: Trade Dispute Resolution Act, 2022
def instr_866_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "ss:(33)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)", "ss:(42)", "ss:(43)", "ss:(44)", "ss:(45)", "def:arbitration", "def:arbitration agreement", "def:arbitrator", "def:black-listed party", "def:commercial bench", "def:TDRC", "def:complaint", "def:conciliation", "def:conciliator", "def:costs of arbitration", "def:Chairman", "def:dispute", "def:division concerned", "def:e-commerce", "def:expert", "def:freeze", "def:goods", "def:guidelines", "def:ICC", "def:interim determination", "def:judgment", "def:list of black-listed parties", "def:member", "def:New York Convention", "def:parties", "def:person", "def:prescribed", "def:property", "def:regional conciliation committee", "def:regulations", "def:rules", "def:secretary", "def:services", "def:trade body", "def:UNCITRAL", "def:UNCITRAL Conciliation Rules", "def:UNCTAD", "def:website", "def:WIPO", "def:WTO"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(33)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] }]
def instr_866_defs : List String :=
  ["arbitration", "arbitration agreement", "arbitrator", "black-listed party", "commercial bench", "TDRC", "complaint", "conciliation", "conciliator", "costs of arbitration", "Chairman", "dispute", "division concerned", "e-commerce", "expert", "freeze", "goods", "guidelines", "ICC", "interim determination", "judgment", "list of black-listed parties", "member", "New York Convention", "parties", "person", "prescribed", "property", "regional conciliation committee", "regulations", "rules", "secretary", "services", "trade body", "UNCITRAL", "UNCITRAL Conciliation Rules", "UNCTAD", "website", "WIPO", "WTO"]
def instr_866_internalRefs : List (String × String × Nat) :=
  [("body:2", "48", 47), ("body:2", "48", 47), ("body:2", "51", 50), ("body:2", "36", 35), ("body:2", "53", 52), ("body:2", "43", 42), ("body:2", "27", 26), ("body:2", "3", 2), ("body:8", "5", 4), ("body:11", "26", 25), ("body:14", "10", 9), ("body:26", "60", 59), ("body:26", "61", 60), ("body:26", "62", 61), ("body:28", "3", 2), ("body:28", "29", 28), ("body:29", "28", 27), ("body:30", "28", 27), ("body:30", "29", 28), ("body:31", "33", 32), ("body:32", "29", 28), ("body:32", "33", 32), ("body:32", "34", 33), ("body:32", "29", 28), ("body:33", "52", 51), ("body:33", "42", 41), ("body:33", "48", 47), ("body:34", "33", 32), ("body:35", "3", 2), ("body:35", "53", 52), ("body:39", "29", 28), ("body:43", "45", 44), ("body:50", "3", 2), ("body:50", "33", 32), ("body:51", "3", 2), ("body:52", "51", 50), ("body:59", "58", 57)]
def instr_866_externalRefs : List (String × String × Nat) :=
  [("body:2", "Exports (Control) Act, 1950", 962), ("body:2", "Pakistan by the Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011", 962), ("body:2", "ACT-II-2013", 867), ("body:15", "ACT-V-2019-2", 743), ("body:22", "ACT-XLV-1860", 652), ("body:23", "ACT-X-1940", 33), ("body:25", "ACT-V-1908", 108), ("body:25", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1898", 109), ("body:47", "ACT-X-1940", 33), ("body:55", "ACT-V-1908", 108), ("body:56", "ACT-V-1908", 108), ("body:56", "ACT-V-2019-2", 743), ("body:63", "ACT-XXXIX-1950", 332)]
def instr_866_defRefs : List (String × String × Nat) :=
  []
def instr_866 : Instr :=
  { code := "ACT-LVI-2023",
    title := "Trade Dispute Resolution Act, 2022",
    year := 2022,
    sections := instr_866_sections,
    defs := instr_866_defs,
    internalRefs := instr_866_internalRefs,
    externalRefs := instr_866_externalRefs,
    defRefs := instr_866_defRefs }
theorem instr_866_internal : internalFaults instr_866 = [] := by decide +kernel
theorem instr_866_omitted : omittedRefFaults instr_866 = [] := by decide +kernel
theorem instr_866_external : externalFaults statuteIndex instr_866 = [("body:2", "Exports (Control) Act, 1950"), ("body:2", "Pakistan by the Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011")] := by decide +kernel
theorem instr_866_defrefs : defRefFaults instr_866 = [] := by decide +kernel

-- ORD-XIX-2001: Trade Marks Ordinance, 2001
def instr_867_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "cl:(ia)", "cl:(ib)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(e)", "cl:(xix)", "scl:(xx)", "cl:(xxa)", "cl:(xxb)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(xlix)", "cl:(l)", "cl:(lii)", "cl:(liii)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "cl:(g)", "expl", "ss:(2)", "ss:(3)", "def:unfair competition", "def:a manner contrary to honest industrial or commercial practice"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(c)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "92A", omitted := false, subs := [] },
   { ctx := "body", label := "92B", omitted := false, subs := ["scl:(i)", "expl", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "def:real and effective industrial or commercial establishment", "def:basic application", "def:basic registration", "def:common regulations", "def:contracting organization", "def:contracting party", "def:contracting state", "def:international application", "def:international bureau", "def:international registration", "def:Madrid Agreement", "def:Madrid Protocol", "def:office of origin"] },
   { ctx := "body", label := "92C", omitted := false, subs := [] },
   { ctx := "body", label := "92D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "92G", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92H", omitted := false, subs := [] },
   { ctx := "body", label := "92I", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "103", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(a)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)", "cl:(l)", "cl:(li)", "cl:(lii)", "cl:(liii)", "cl:(liv)", "cl:(lv)", "cl:(lvi)", "cl:(lvii)", "cl:(lix)", "cl:(lx)", "cl:(lxi)", "cl:(lxii)"] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "ss:(1)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)"] },
   { ctx := "sch2", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)"] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "prov", "ss:(3)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch3", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch3", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "6", omitted := false, subs := [] },
   { ctx := "sch3", label := "33", omitted := false, subs := [] },
   { ctx := "sch3", label := "7", omitted := false, subs := [] },
   { ctx := "sch3", label := "8", omitted := false, subs := [] },
   { ctx := "sch4", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch4", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch4", label := "3", omitted := false, subs := [] },
   { ctx := "sch4", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "sch4", label := "5", omitted := false, subs := [] },
   { ctx := "sch4", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "sch4", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch4", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "sch4", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch4", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "12", omitted := false, subs := [] },
   { ctx := "sch4", label := "13", omitted := false, subs := [] },
   { ctx := "sch4", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch4", label := "15", omitted := false, subs := [] },
   { ctx := "sch4", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "sch4", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "sch4", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_867_defs : List String :=
  ["unfair competition", "a manner contrary to honest industrial or commercial practice", "real and effective industrial or commercial establishment", "basic application", "basic registration", "common regulations", "contracting organization", "contracting party", "contracting state", "international application", "international bureau", "international registration", "Madrid Agreement", "Madrid Protocol", "office of origin"]
def instr_867_internalRefs : List (String × String × Nat) :=
  [("body:1", "132", 139), ("body:2", "83", 83), ("body:2", "82", 82), ("body:2", "25", 25), ("body:2", "85", 85), ("body:2", "23", 23), ("body:2", "32", 32), ("body:2", "26", 26), ("body:2", "25", 25), ("body:2", "33", 33), ("body:2", "32", 32), ("body:2", "84", 84), ("body:2", "18", 18), ("body:2", "92B", 94), ("body:2", "28", 28), ("body:2", "85", 85), ("body:2", "10", 9), ("body:2", "7", 6), ("body:2", "56", 56), ("body:2", "9", 8), ("body:2", "67", 67), ("body:4", "7", 6), ("body:13", "12", 12), ("body:14", "2", 1), ("body:16", "44", 44), ("body:16", "98", 105), ("body:18", "26", 26), ("body:19", "17", 17), ("body:19", "17", 17), ("body:19", "80", 80), ("body:23", "22", 22), ("body:24", "22", 22), ("body:29", "17", 17), ("body:32", "22", 22), ("body:32", "22", 22), ("body:32", "22", 22), ("body:32", "22", 22), ("body:32", "22", 22), ("body:33", "28", 28), ("body:34", "35", 35), ("body:41", "42", 42), ("body:42", "39", 39), ("body:44", "14", 14), ("body:45", "96", 103), ("body:48", "50", 50), ("body:48", "51", 51), ("body:48", "51", 51), ("body:50", "48", 48), ("body:51", "48", 48), ("body:56", "53", 53), ("body:57", "56", 56), ("body:63", "60", 60), ("body:64", "55", 55), ("body:64", "53", 53), ("body:64", "61", 61), ("body:68", "2", 1), ("body:70", "69", 69), ("body:70", "77", 77), ("body:70", "79", 79), ("body:71", "39", 39), ("body:71", "24", 24), ("body:71", "69", 69), ("body:71", "70", 70), ("body:71", "70", 70), ("body:72", "73", 73), ("body:77", "61", 61), ("body:77", "78", 78), ("body:78", "48", 48), ("body:80", "14", 14), ("body:80", "14", 14), ("body:80", "17", 17), ("body:80", "17", 17), ("body:86", "81", 81), ("body:89", "87", 87), ("body:89", "88", 88), ("body:90", "128", 135), ("body:92B", "22", 22), ("body:92B", "33", 33), ("body:92D", "22", 22), ("body:92D", "33", 33), ("body:92D", "22", 22), ("body:92D", "33", 33), ("body:99", "126", 133), ("body:99", "126", 133), ("body:100", "99", 106), ("body:114", "21", 21), ("body:114", "22", 22), ("body:114", "28", 28), ("body:115", "111", 118), ("body:132", "10", 9), ("body:132", "10", 9), ("body:132", "12", 12), ("body:132", "12", 12), ("body:132", "16", 16), ("body:132", "22", 22), ("body:132", "25", 25), ("body:132", "25", 25), ("body:132", "26", 26), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "28", 28), ("body:132", "30", 30), ("body:132", "33", 33), ("body:132", "33", 33), ("body:132", "33", 33), ("body:132", "33", 33), ("body:132", "35", 35), ("body:132", "35", 35), ("body:132", "35", 35), ("body:132", "37", 37), ("body:132", "38", 38), ("body:132", "70", 70), ("body:132", "70", 70), ("body:132", "72", 72), ("body:132", "93", 100), ("body:132", "94", 101), ("body:132", "95", 102), ("body:132", "96", 103), ("body:132", "97", 104), ("body:132", "97", 104), ("body:132", "97", 104), ("body:132", "108", 115), ("body:132", "109", 116), ("body:132", "109", 116), ("body:132", "110", 117), ("body:132", "110", 117), ("body:132", "114", 121), ("body:132", "114", 121), ("body:132", "121", 128), ("body:132", "121", 128), ("body:132", "123", 130), ("body:132", "127", 134), ("body:132", "127", 134), ("body:132", "128", 135), ("body:132", "128", 135), ("sch1:2", "2", 143), ("sch1:3", "14", 155), ("sch1:4", "27", 27), ("sch1:7", "28", 28), ("sch1:11", "40", 40), ("sch1:11", "51", 51), ("sch1:11", "53", 53), ("sch1:13", "73", 73), ("sch1:14", "80", 80), ("sch2:2", "2", 157), ("sch2:3", "14", 169), ("sch2:5", "27", 27), ("sch2:8", "28", 28), ("sch2:13", "40", 40), ("sch2:13", "51", 51), ("sch2:13", "53", 53), ("sch2:15", "73", 73), ("sch2:16", "80", 80), ("sch3:3", "14", 14), ("sch3:4", "27", 27), ("sch3:6", "32", 32), ("sch3:7", "73", 73), ("sch3:7", "73", 73), ("sch4:3", "15", 195), ("sch4:4", "39", 39), ("sch4:4", "42", 42), ("sch4:4", "46", 46), ("sch4:5", "48", 48), ("sch4:6", "75", 75), ("sch4:7", "24", 24), ("sch4:7", "24", 24), ("sch4:8", "67", 67), ("sch4:8", "70", 70), ("sch4:8", "70", 70), ("sch4:8", "70", 70), ("sch4:8", "68", 68), ("sch4:9", "73", 73), ("sch4:9", "74", 74), ("sch4:9", "70", 70), ("sch4:9", "70", 70), ("sch4:10", "15", 195), ("sch4:11", "15", 195), ("sch4:12", "12", 192), ("sch4:13", "25", 25), ("sch4:14", "32", 32), ("sch4:14", "32", 32), ("sch4:14", "33", 33), ("sch4:16", "73", 73), ("sch4:17", "80", 80), ("sch4:17", "17", 197)]
def instr_867_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXII-2012", 348), ("body:2", "ACT-XVIII-2020", 290), ("body:2", "Ordinance or the Trade Marks Act, 1940", 962), ("body:19", "Trade Marks Act, 1940", 962), ("body:39", "Trade Marks Act, 1940", 962), ("body:43", "Trade Marks Act, 1940", 962), ("body:50", "ACT-IX-1908", 431), ("body:53", "ACT-IV-1969", 150), ("body:53", "ACT-IV-1969", 150), ("body:53", "ACT-IV-1969", 150), ("body:54", "ACT-IV-1969", 150), ("body:55", "ACT-IV-1969", 150), ("body:56", "ACT-IV-1969", 150), ("body:56", "ACT-IV-1969", 150), ("body:56", "ACT-IV-1969", 150), ("body:57", "ACT-IV-1969", 150), ("body:57", "ACT-IV-1969", 150), ("body:57", "ACT-IV-1969", 150), ("body:57", "ACT-IV-1969", 150), ("body:58", "ACT-IV-1969", 150), ("body:58", "ACT-IV-1969", 150), ("body:59", "ACT-IV-1969", 150), ("body:59", "ACT-IV-1969", 150), ("body:59", "ACT-IV-1969", 150), ("body:59", "ACT-IV-1969", 150), ("body:59", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:60", "ACT-IV-1969", 150), ("body:62", "ACT-IV-1969", 150), ("body:62", "ACT-IV-1969", 150), ("body:62", "ACT-IV-1969", 150), ("body:63", "ACT-IV-1969", 150), ("body:63", "ACT-IV-1969", 150), ("body:64", "ACT-IV-1969", 150), ("body:64", "ACT-IV-1969", 150), ("body:65", "ACT-IV-1969", 150), ("body:72", "Companies Ordinance, 1984", 962), ("body:114", "ACT-V-1908", 108), ("body:120", "ACT-XLV-1860", 652), ("body:125", "ACT-X-1897", 287), ("body:125", "ACT-IV-1969", 150), ("body:132", "ACT-IV-1969", 150), ("body:133", "Trade Marks Act, 1940", 962), ("body:134", "Trade Marks Act, 1940", 962), ("body:134", "Trade Marks Act, 1940", 962), ("sch4:1", "Marks Act, 1940", 962), ("sch4:1", "Trade Marks Act, 1940", 962)]
def instr_867_defRefs : List (String × String × Nat) :=
  []
def instr_867 : Instr :=
  { code := "ORD-XIX-2001",
    title := "Trade Marks Ordinance, 2001",
    year := 2001,
    sections := instr_867_sections,
    defs := instr_867_defs,
    internalRefs := instr_867_internalRefs,
    externalRefs := instr_867_externalRefs,
    defRefs := instr_867_defRefs }
theorem instr_867_internal : internalFaults instr_867 = [] := by decide +kernel
theorem instr_867_omitted : omittedRefFaults instr_867 = [] := by decide +kernel
theorem instr_867_external : externalFaults statuteIndex instr_867 = [("body:2", "Ordinance or the Trade Marks Act, 1940"), ("body:19", "Trade Marks Act, 1940"), ("body:39", "Trade Marks Act, 1940"), ("body:43", "Trade Marks Act, 1940"), ("body:72", "Companies Ordinance, 1984"), ("body:133", "Trade Marks Act, 1940"), ("body:134", "Trade Marks Act, 1940"), ("body:134", "Trade Marks Act, 1940"), ("sch4:1", "Marks Act, 1940"), ("sch4:1", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_867_defrefs : defRefFaults instr_867 = [] := by decide +kernel

-- ACT-II-2013: Trade Organizations Act, 2013
def instr_868_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(s)", "cl:(t)", "def:Administrator", "def:articles", "def:district", "def:division", "def:Executive Committee", "def:existing trade organisation", "def:licence", "def:member of the Executive Committee", "def:member of a trade organisation", "def:memorandum", "def:office bearers", "def:Ordinance", "def:prescribed", "def:register", "def:registered trade organisation", "def:Regulator", "def:repealed ordinance", "def:trade organisation", "def:small traders and small business", "def:small industry"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] }]
def instr_868_defs : List String :=
  ["Administrator", "articles", "district", "division", "Executive Committee", "existing trade organisation", "licence", "member of the Executive Committee", "member of a trade organisation", "memorandum", "office bearers", "Ordinance", "prescribed", "register", "registered trade organisation", "Regulator", "repealed ordinance", "trade organisation", "small traders and small business", "small industry"]
def instr_868_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "11", 10), ("body:7", "3", 2), ("body:7", "3", 2), ("body:7", "3", 2), ("body:7", "24", 23), ("body:8", "7", 6), ("body:8", "3", 2), ("body:9", "7", 6), ("body:9", "7", 6), ("body:14", "25", 24)]
def instr_868_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Organisations Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Trade Organizations Ordinance 1961", 962), ("body:14", "ACT-V-1908", 108), ("body:15", "ACT-V-1898", 109), ("body:35", "Trade Organisations Ordinance, 1961", 962)]
def instr_868_defRefs : List (String × String × Nat) :=
  []
def instr_868 : Instr :=
  { code := "ACT-II-2013",
    title := "Trade Organizations Act, 2013",
    year := 2013,
    sections := instr_868_sections,
    defs := instr_868_defs,
    internalRefs := instr_868_internalRefs,
    externalRefs := instr_868_externalRefs,
    defRefs := instr_868_defRefs }
theorem instr_868_internal : internalFaults instr_868 = [] := by decide +kernel
theorem instr_868_omitted : omittedRefFaults instr_868 = [] := by decide +kernel
theorem instr_868_external : externalFaults statuteIndex instr_868 = [("body:2", "Trade Organisations Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Trade Organizations Ordinance 1961"), ("body:35", "Trade Organisations Ordinance, 1961")] := by decide +kernel
theorem instr_868_defrefs : defRefFaults instr_868 = [] := by decide +kernel

-- ORD-XXXIX-1981: Traffic Offences (Special Courts) Ordinance, 1981
def instr_869_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Special Court", "def:traffic offence"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_869_defs : List String :=
  ["Special Court", "traffic offence"]
def instr_869_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_869_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 738), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-V-1898", 109), ("body:4", "ACT-V-1898", 109), ("body:4", "ORD-XIX-1965", 738)]
def instr_869_defRefs : List (String × String × Nat) :=
  []
def instr_869 : Instr :=
  { code := "ORD-XXXIX-1981",
    title := "Traffic Offences (Special Courts) Ordinance, 1981",
    year := 1981,
    sections := instr_869_sections,
    defs := instr_869_defs,
    internalRefs := instr_869_internalRefs,
    externalRefs := instr_869_externalRefs,
    defRefs := instr_869_defRefs }
theorem instr_869_internal : internalFaults instr_869 = [] := by decide +kernel
theorem instr_869_omitted : omittedRefFaults instr_869 = [] := by decide +kernel
theorem instr_869_external : externalFaults statuteIndex instr_869 = [] := by decide +kernel
theorem instr_869_defrefs : defRefFaults instr_869 = [] := by decide +kernel

-- ACT-XXX-2023: Trained Paramedical Staff Facility Act, 2023
def instr_870_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Code", "def:paramedical staff", "def:educational institution"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_870_defs : List String :=
  ["Code", "paramedical staff", "educational institution"]
def instr_870_internalRefs : List (String × String × Nat) :=
  []
def instr_870_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109)]
def instr_870_defRefs : List (String × String × Nat) :=
  []
def instr_870 : Instr :=
  { code := "ACT-XXX-2023",
    title := "Trained Paramedical Staff Facility Act, 2023",
    year := 2023,
    sections := instr_870_sections,
    defs := instr_870_defs,
    internalRefs := instr_870_internalRefs,
    externalRefs := instr_870_externalRefs,
    defRefs := instr_870_defRefs }
theorem instr_870_internal : internalFaults instr_870 = [] := by decide +kernel
theorem instr_870_omitted : omittedRefFaults instr_870 = [] := by decide +kernel
theorem instr_870_external : externalFaults statuteIndex instr_870 = [] := by decide +kernel
theorem instr_870_defrefs : defRefFaults instr_870 = [] := by decide +kernel

-- ACT-XI-1886: Tramways Act, 1886
def instr_871_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "def:local authority", "def:road", "def:tramway", "def:order", "def:promoter", "def:undertaking", "def:toll", "def:lessee", "def:District Magistrate", "def:District Court", "def:Col1ector", "def:prescribed", "def:Government"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := true, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] }]
def instr_871_defs : List String :=
  ["local authority", "road", "tramway", "order", "promoter", "undertaking", "toll", "lessee", "District Magistrate", "District Court", "Col1ector", "prescribed", "Government"]
def instr_871_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5), ("body:13", "7", 6), ("body:20", "19", 18), ("body:21", "20", 19), ("body:22", "19", 18), ("body:22", "21", 20), ("body:24", "6", 5), ("body:24", "8", 7), ("body:24", "7", 6), ("body:25", "24", 23), ("body:27", "12", 11), ("body:30", "14", 13), ("body:32", "16", 15), ("body:35", "22", 21), ("body:35", "22", 21), ("body:47", "27", 26)]
def instr_871_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-XLV-1860", 652), ("body:35", "ACT-X-1940", 33)]
def instr_871_defRefs : List (String × String × Nat) :=
  []
def instr_871 : Instr :=
  { code := "ACT-XI-1886",
    title := "Tramways Act, 1886",
    year := 1886,
    sections := instr_871_sections,
    defs := instr_871_defs,
    internalRefs := instr_871_internalRefs,
    externalRefs := instr_871_externalRefs,
    defRefs := instr_871_defRefs }
theorem instr_871_internal : internalFaults instr_871 = [] := by decide +kernel
theorem instr_871_omitted : omittedRefFaults instr_871 = [] := by decide +kernel
theorem instr_871_external : externalFaults statuteIndex instr_871 = [] := by decide +kernel
theorem instr_871_defrefs : defRefFaults instr_871 = [] := by decide +kernel

-- ACT-XLV-1956: Transfer of Evacuee Deposits Act, 1956
def instr_872_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Custodian", "def:deposit", "def:Securities", "def:refugee", "def:evacuee", "def:Manager", "def:transferable deposit", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_872_defs : List String :=
  ["Custodian", "deposit", "Securities", "refugee", "evacuee", "Manager", "transferable deposit", "prescribed"]
def instr_872_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "13", 12), ("body:5", "4", 3), ("body:6", "5", 4), ("body:6", "5", 4), ("body:8", "4", 3), ("body:8", "5", 4), ("body:13", "7", 6)]
def instr_872_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VIII-1890", 301), ("body:4", "ACT-VIII-1890", 301), ("body:9", "ACT-V-1908", 108), ("body:9", "ACT-VII-1870", 145), ("body:10", "ACT-V-1908", 108), ("body:10", "ACT-V-1898", 109)]
def instr_872_defRefs : List (String × String × Nat) :=
  []
def instr_872 : Instr :=
  { code := "ACT-XLV-1956",
    title := "Transfer of Evacuee Deposits Act, 1956",
    year := 1956,
    sections := instr_872_sections,
    defs := instr_872_defs,
    internalRefs := instr_872_internalRefs,
    externalRefs := instr_872_externalRefs,
    defRefs := instr_872_defRefs }
theorem instr_872_internal : internalFaults instr_872 = [] := by decide +kernel
theorem instr_872_omitted : omittedRefFaults instr_872 = [] := by decide +kernel
theorem instr_872_external : externalFaults statuteIndex instr_872 = [] := by decide +kernel
theorem instr_872_defrefs : defRefFaults instr_872 = [] := by decide +kernel

-- ACT-XIII-1972: Transfer of Evacuee Land (Katchi Abadi) Act, 1972
def instr_873_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "def:Acts", "def:appointed day", "def:Chief Settlement Commissioner", "def:evacuee land", "def:Government", "def:Katchi Abadi"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_873_defs : List String :=
  ["Acts", "appointed day", "Chief Settlement Commissioner", "evacuee land", "Government", "Katchi Abadi"]
def instr_873_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:6", "5", 4)]
def instr_873_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:5", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:5", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:14", "Transfer of Evacuee Land (Katchi Abadi) Ordinance, 1972", 962)]
def instr_873_defRefs : List (String × String × Nat) :=
  []
def instr_873 : Instr :=
  { code := "ACT-XIII-1972",
    title := "Transfer of Evacuee Land (Katchi Abadi) Act, 1972",
    year := 1972,
    sections := instr_873_sections,
    defs := instr_873_defs,
    internalRefs := instr_873_internalRefs,
    externalRefs := instr_873_externalRefs,
    defRefs := instr_873_defRefs }
theorem instr_873_internal : internalFaults instr_873 = [] := by decide +kernel
theorem instr_873_omitted : omittedRefFaults instr_873 = [] := by decide +kernel
theorem instr_873_external : externalFaults statuteIndex instr_873 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958"), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:5", "Displaced Persons (Land Settlement) Act, 1958"), ("body:5", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:14", "Transfer of Evacuee Land (Katchi Abadi) Ordinance, 1972")] := by decide +kernel
theorem instr_873_defrefs : defRefFaults instr_873 = [] := by decide +kernel

-- ORD-XXXVII-2002: Transfer of Offenders Ordinance, 2002
def instr_874_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:agreement", "def:Competent Authority", "def:Inspector-General of Prisons", "def:offender", "def:prescribed", "def:rules", "def:specified country"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_874_defs : List String :=
  ["agreement", "Competent Authority", "Inspector-General of Prisons", "offender", "prescribed", "rules", "specified country"]
def instr_874_internalRefs : List (String × String × Nat) :=
  [("body:8", "7", 6), ("body:8", "6", 5), ("body:9", "4", 3), ("body:10", "7", 6), ("body:11", "9", 8), ("body:11", "10", 9), ("body:11", "9", 8), ("body:11", "10", 9), ("body:12", "9", 8)]
def instr_874_externalRefs : List (String × String × Nat) :=
  [("body:12", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_874_defRefs : List (String × String × Nat) :=
  []
def instr_874 : Instr :=
  { code := "ORD-XXXVII-2002",
    title := "Transfer of Offenders Ordinance, 2002",
    year := 2002,
    sections := instr_874_sections,
    defs := instr_874_defs,
    internalRefs := instr_874_internalRefs,
    externalRefs := instr_874_externalRefs,
    defRefs := instr_874_defRefs }
theorem instr_874_internal : internalFaults instr_874 = [] := by decide +kernel
theorem instr_874_omitted : omittedRefFaults instr_874 = [] := by decide +kernel
theorem instr_874_external : externalFaults statuteIndex instr_874 = [("body:12", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_874_defrefs : defRefFaults instr_874 = [] := by decide +kernel

-- ORD-XIX-1983: Transfer of Population Welfare Programme (Field Activities) Ordinance, 1983
def instr_875_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(d)", "def:employee", "def:field activities", "def:Population Welfare Programme"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] }]
def instr_875_defs : List String :=
  ["employee", "field activities", "Population Welfare Programme"]
def instr_875_internalRefs : List (String × String × Nat) :=
  [("body:5", "6", 5)]
def instr_875_externalRefs : List (String × String × Nat) :=
  [("body:3", "Population Welfare Planning Programme (Appointment and Termination of Service) Ordinance, 1981", 962), ("body:3", "Population Welfare Planning Programme (Appointment and Termination of Service) Ordinance, 1981", 962)]
def instr_875_defRefs : List (String × String × Nat) :=
  []
def instr_875 : Instr :=
  { code := "ORD-XIX-1983",
    title := "Transfer of Population Welfare Programme (Field Activities) Ordinance, 1983",
    year := 1983,
    sections := instr_875_sections,
    defs := instr_875_defs,
    internalRefs := instr_875_internalRefs,
    externalRefs := instr_875_externalRefs,
    defRefs := instr_875_defRefs }
theorem instr_875_internal : internalFaults instr_875 = [] := by decide +kernel
theorem instr_875_omitted : omittedRefFaults instr_875 = [] := by decide +kernel
theorem instr_875_external : externalFaults statuteIndex instr_875 = [("body:3", "Population Welfare Planning Programme (Appointment and Termination of Service) Ordinance, 1981"), ("body:3", "Population Welfare Planning Programme (Appointment and Termination of Service) Ordinance, 1981")] := by decide +kernel
theorem instr_875_defrefs : defRefFaults instr_875 = [] := by decide +kernel

-- ACT-IV-1882: Transfer of Property Act, 1882
def instr_876_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl", "prov", "ss:(1)", "ss:(2)", "ss:(3)", "def:instrument", "def:registered", "def:attached to the earth", "def:Actionable claim"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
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
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "ss:(1)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "59A", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "60A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "60B", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "63A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "65A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "67", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "67A", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "69A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74", omitted := true, subs := [] },
   { ctx := "body", label := "75", omitted := true, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := true, subs := [] },
   { ctx := "body", label := "87", omitted := true, subs := [] },
   { ctx := "body", label := "88", omitted := true, subs := [] },
   { ctx := "body", label := "89", omitted := true, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "108", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "113", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "114A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := [] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "135A", omitted := true, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := ["expl"] }]
def instr_876_defs : List String :=
  ["instrument", "registered", "attached to the earth", "Actionable claim"]
def instr_876_internalRefs : List (String × String × Nat) :=
  [("body:1", "54", 54), ("body:1", "54", 54), ("body:15", "13", 12), ("body:15", "14", 13), ("body:15", "13", 12), ("body:15", "14", 13), ("body:16", "13", 12), ("body:16", "14", 13), ("body:18", "14", 13), ("body:18", "16", 15), ("body:18", "17", 16), ("body:28", "10", 9), ("body:28", "12", 11), ("body:28", "21", 20), ("body:28", "22", 21), ("body:28", "23", 22), ("body:28", "24", 23), ("body:28", "25", 24), ("body:28", "27", 26), ("body:31", "12", 11), ("body:67A", "67", 72), ("body:68", "66", 71), ("body:69A", "69", 75), ("body:77", "76", 83), ("body:82", "81", 88), ("body:84", "83", 90), ("body:84", "83", 90), ("body:84", "83", 90), ("body:92", "91", 98), ("body:93", "79", 86), ("body:95", "92", 99), ("body:102", "83", 90), ("body:112", "111", 118), ("body:113", "111", 118), ("body:115", "114", 121), ("body:116", "106", 113), ("body:128", "127", 135), ("body:130", "131", 139), ("body:130", "130", 138), ("body:130", "132", 140)]
def instr_876_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XVI-1908", 770), ("body:3", "ACT-XVI-1908", 770), ("body:4", "ACT-IX-1872", 122), ("body:58", "Banking Tribunals Ordinance, 1984", 962), ("body:69", "Banking Tribunals Ordinance, 1984", 962), ("body:73", "ACT-I-1894", 409), ("body:103", "ACT-V-1908", 108), ("body:130", "Insurance Act, 1938", 962)]
def instr_876_defRefs : List (String × String × Nat) :=
  []
def instr_876 : Instr :=
  { code := "ACT-IV-1882",
    title := "Transfer of Property Act, 1882",
    year := 1882,
    sections := instr_876_sections,
    defs := instr_876_defs,
    internalRefs := instr_876_internalRefs,
    externalRefs := instr_876_externalRefs,
    defRefs := instr_876_defRefs }
theorem instr_876_internal : internalFaults instr_876 = [] := by decide +kernel
theorem instr_876_omitted : omittedRefFaults instr_876 = [] := by decide +kernel
theorem instr_876_external : externalFaults statuteIndex instr_876 = [("body:58", "Banking Tribunals Ordinance, 1984"), ("body:69", "Banking Tribunals Ordinance, 1984"), ("body:130", "Insurance Act, 1938")] := by decide +kernel
theorem instr_876_defrefs : defRefFaults instr_876 = [] := by decide +kernel

-- ORD-X-2025: Transfer of Railways (Amendment) Ordinance, 2025
def instr_877_sections : List Section :=
  []
def instr_877_defs : List String :=
  []
def instr_877_internalRefs : List (String × String × Nat) :=
  []
def instr_877_externalRefs : List (String × String × Nat) :=
  []
def instr_877_defRefs : List (String × String × Nat) :=
  []
def instr_877 : Instr :=
  { code := "ORD-X-2025",
    title := "Transfer of Railways (Amendment) Ordinance, 2025",
    year := 2025,
    sections := instr_877_sections,
    defs := instr_877_defs,
    internalRefs := instr_877_internalRefs,
    externalRefs := instr_877_externalRefs,
    defRefs := instr_877_defRefs }
theorem instr_877_internal : internalFaults instr_877 = [] := by decide +kernel
theorem instr_877_omitted : omittedRefFaults instr_877 = [] := by decide +kernel
theorem instr_877_external : externalFaults statuteIndex instr_877 = [] := by decide +kernel
theorem instr_877_defrefs : defRefFaults instr_877 = [] := by decide +kernel

-- ACT-XIII-2018: Transgender Persons (Protection and Rights) Act, 2018 (Act No_ XIII of 2018)
def instr_878_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "ss:(2)", "def:Act", "def:CNIC", "def:complainant", "def:CRC", "def:gender identity", "def:Government", "def:harassment", "def:NADRA", "def:notification", "def:PMDC", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov"] }]
def instr_878_defs : List String :=
  ["Act", "CNIC", "complainant", "CRC", "gender identity", "Government", "harassment", "NADRA", "notification", "PMDC", "prescribed", "rules"]
def instr_878_internalRefs : List (String × String × Nat) :=
  []
def instr_878_externalRefs : List (String × String × Nat) :=
  [("body:2", "Transgender Persons (Protection of Rights) Act, 2018", 962), ("body:2", "PMDC Ordinance, 1962", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:3", "NADRA Ordinance, 2000", 962), ("body:3", "NADRA Ordinance, 2000", 962), ("body:8", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:13", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:14", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "Constitution or The Pakistan Penal Code 1860", 962), ("body:18", "ACT-V-1898", 109), ("body:18", "ACT-V-1908", 108)]
def instr_878_defRefs : List (String × String × Nat) :=
  []
def instr_878 : Instr :=
  { code := "ACT-XIII-2018",
    title := "Transgender Persons (Protection and Rights) Act, 2018 (Act No_ XIII of 2018)",
    year := 2018,
    sections := instr_878_sections,
    defs := instr_878_defs,
    internalRefs := instr_878_internalRefs,
    externalRefs := instr_878_externalRefs,
    defRefs := instr_878_defRefs }
theorem instr_878_internal : internalFaults instr_878 = [] := by decide +kernel
theorem instr_878_omitted : omittedRefFaults instr_878 = [] := by decide +kernel
theorem instr_878_external : externalFaults statuteIndex instr_878 = [("body:2", "Transgender Persons (Protection of Rights) Act, 2018"), ("body:2", "PMDC Ordinance, 1962"), ("body:3", "NADRA Ordinance, 2000"), ("body:3", "NADRA Ordinance, 2000"), ("body:8", "the Constitution of the Islamic Republic of Pakistan"), ("body:9", "the Constitution of the Islamic Republic of Pakistan"), ("body:13", "the Constitution of the Islamic Republic of Pakistan"), ("body:14", "the Constitution of the Islamic Republic of Pakistan"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:18", "Constitution or The Pakistan Penal Code 1860")] := by decide +kernel
theorem instr_878_defrefs : defRefFaults instr_878 = [] := by decide +kernel

-- ACT-VI-2010: Transplantation of Human Organs and Tissue Act, 2010
def instr_879_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "cl:(h)", "cl:(j)", "cl:(k)", "def:brain dead", "def:death", "def:donor", "def:Evaluation Committee", "def:human organ", "def:Monitoring Authority", "def:payment", "def:prescribed", "def:recognized institution", "def:recognized transplant surgeon or physician", "def:transplantation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_879_defs : List String :=
  ["brain dead", "death", "donor", "Evaluation Committee", "human organ", "Monitoring Authority", "payment", "prescribed", "recognized institution", "recognized transplant surgeon or physician", "transplantation"]
def instr_879_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "8", 7), ("body:7", "3", 2), ("body:7", "3", 2)]
def instr_879_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:15", "ACT-XLV-1860", 652)]
def instr_879_defRefs : List (String × String × Nat) :=
  []
def instr_879 : Instr :=
  { code := "ACT-VI-2010",
    title := "Transplantation of Human Organs and Tissue Act, 2010",
    year := 2010,
    sections := instr_879_sections,
    defs := instr_879_defs,
    internalRefs := instr_879_internalRefs,
    externalRefs := instr_879_externalRefs,
    defRefs := instr_879_defRefs }
theorem instr_879_internal : internalFaults instr_879 = [] := by decide +kernel
theorem instr_879_omitted : omittedRefFaults instr_879 = [] := by decide +kernel
theorem instr_879_external : externalFaults statuteIndex instr_879 = [] := by decide +kernel
theorem instr_879_defrefs : defRefFaults instr_879 = [] := by decide +kernel

-- ACT-XXX-1976: Travel Agencies Act, 1976
def instr_880_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(g)", "def:Committee", "def:licence", "def:licenced guide", "def:prescribed", "def:rules", "def:travel agency", "def:tourist"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_880_defs : List String :=
  ["Committee", "licence", "licenced guide", "prescribed", "rules", "travel agency", "tourist"]
def instr_880_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "10", 9), ("body:4", "11", 10), ("body:6", "5", 4), ("body:9", "4", 3), ("body:11", "7", 6), ("body:11", "4", 3)]
def instr_880_externalRefs : List (String × String × Nat) :=
  []
def instr_880_defRefs : List (String × String × Nat) :=
  []
def instr_880 : Instr :=
  { code := "ACT-XXX-1976",
    title := "Travel Agencies Act, 1976",
    year := 1976,
    sections := instr_880_sections,
    defs := instr_880_defs,
    internalRefs := instr_880_internalRefs,
    externalRefs := instr_880_externalRefs,
    defRefs := instr_880_defRefs }
theorem instr_880_internal : internalFaults instr_880 = [] := by decide +kernel
theorem instr_880_omitted : omittedRefFaults instr_880 = [] := by decide +kernel
theorem instr_880_external : externalFaults statuteIndex instr_880 = [] := by decide +kernel
theorem instr_880_defrefs : defRefFaults instr_880 = [] := by decide +kernel

-- ACT-VI-1878: Treasure-trove Act, 1878
def instr_881_sections : List Section :=
  [{ ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:treasure", "def:Col1ector"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] }]
def instr_881_defs : List String :=
  ["treasure", "Col1ector"]
def instr_881_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 2), ("body:6", "5", 3), ("body:7", "5", 3), ("body:8", "7", 5), ("body:9", "8", 6), ("body:10", "9", 7), ("body:11", "5", 3), ("body:12", "9", 7), ("body:12", "9", 7), ("body:15", "12", 10), ("body:16", "9", 7), ("body:20", "4", 2), ("body:21", "20", 18)]
def instr_881_externalRefs : List (String × String × Nat) :=
  [("body:18", "ACT-V-1908", 108), ("body:21", "ACT-XLV-1860", 652)]
def instr_881_defRefs : List (String × String × Nat) :=
  []
def instr_881 : Instr :=
  { code := "ACT-VI-1878",
    title := "Treasure-trove Act, 1878",
    year := 1878,
    sections := instr_881_sections,
    defs := instr_881_defs,
    internalRefs := instr_881_internalRefs,
    externalRefs := instr_881_externalRefs,
    defRefs := instr_881_defRefs }
theorem instr_881_internal : internalFaults instr_881 = [] := by decide +kernel
theorem instr_881_omitted : omittedRefFaults instr_881 = [] := by decide +kernel
theorem instr_881_external : externalFaults statuteIndex instr_881 = [] := by decide +kernel
theorem instr_881_defrefs : defRefFaults instr_881 = [] := by decide +kernel

-- ACT-II-1964: Tribal Areas (Restoration of Judisdiction) Act, 1964
def instr_882_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] }]
def instr_882_defs : List String :=
  []
def instr_882_internalRefs : List (String × String × Nat) :=
  []
def instr_882_externalRefs : List (String × String × Nat) :=
  [("body:2", "Constitution (First Amendment) Act, 1963", 962), ("body:3", "the Constitution", 962)]
def instr_882_defRefs : List (String × String × Nat) :=
  []
def instr_882 : Instr :=
  { code := "ACT-II-1964",
    title := "Tribal Areas (Restoration of Judisdiction) Act, 1964",
    year := 1964,
    sections := instr_882_sections,
    defs := instr_882_defs,
    internalRefs := instr_882_internalRefs,
    externalRefs := instr_882_externalRefs,
    defRefs := instr_882_defRefs }
theorem instr_882_internal : internalFaults instr_882 = [] := by decide +kernel
theorem instr_882_omitted : omittedRefFaults instr_882 = [] := by decide +kernel
theorem instr_882_external : externalFaults statuteIndex instr_882 = [("body:2", "Constitution (First Amendment) Act, 1963"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_882_defrefs : defRefFaults instr_882 = [] := by decide +kernel

end PkLaw.Gen
