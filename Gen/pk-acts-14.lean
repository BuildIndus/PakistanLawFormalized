-- shard-weight: 82258 heavy=false
-- Generated shard pk-acts-14 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXXIX-1952, ORD-XVII-1965, ACT-I-1992, ORD-V-1947, ACT-XIII-1992, ORD-XLIII-1959, ACT-XXXII-1973, ACT-II-1951, ACT-XLIX-2023, ORD-XXX-1982, ACT-X-2017, ACT-XVIII-1973, ACT-III-1906, ORD-XX-1962, ACT-IX-2017, ACT-XIV-2017, ORD-IX-1983, ACT-I-2007, ACT-XXX-1973, ACT-XL-1958, ACT-XXIX-1950, ORD-XIII-2002, ACT-V-1976, ACT-XXXIV-1997, ACT-LIII-1952, ACT-XXXV-1997, ACT-XLIII-2023, ORD-XLIV-1960, ACT-XI-2023, ACT-VIII-2016, ACT-LXXXI-1976, ORD-LII-1984, ACT-XXVIII-1974, ACT-LII-2026, ACT-III-2008, ACT-VIII-2010, ORD-X-2000, ACT-X-2011, ORD-VII-1980, ACT-I-2023, ACT-XXII-2023, ORD-XXXVI-2000, ACT-II-2008, ACT-XXXVIII-2026, ORD-III-2026, ACT-XV-2016, ACT-XXXVI-1953, ACT-XXV-2025, ORD-XL-2001, ORD-XXII-1980, ACT-XVIII-2023, ACT-IV-2023, ACT-XXXIII-2020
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

-- ACT-XXXIX-1952: Pakistan Army Act, 1952
def instr_585_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "1A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2A", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2B", omitted := false, subs := [] },
   { ctx := "body", label := "2C", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4A)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(8a)", "ss:(9)", "ss:(9a)", "ss:(9b)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "def:affiliated entities", "def:Civil offence", "def:Commanding Officer", "def:convening authority", "def:corps", "def:Court martial", "def:Criminal Court", "def:enemy", "def:Islamic law", "def:junior commissioned officer", "def:military custody", "def:military reward", "def:non-commissioned officer", "def:offence", "def:officer", "def:prescribed", "def:warrant officer"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8B", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "8C", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8D", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8E", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8F", omitted := false, subs := [] },
   { ctx := "body", label := "8G", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15A", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "55A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "55B", omitted := false, subs := [] },
   { ctx := "body", label := "55C", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(aaa)", "cl:(b)", "cl:(c)", "cl:(cc)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(k)", "prov", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "scl:(i)", "prov", "expl", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "78A", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "96A", omitted := false, subs := ["def:court martial"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "102A", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "108A", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "128", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "133A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "133B", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "134A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := true, subs := [] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := [] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "150", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "160", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "161", omitted := false, subs := [] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "def:regimental and other debts in camp or quarters", "def:representation", "def:representative"] },
   { ctx := "body", label := "167", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "168", omitted := false, subs := [] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "175A", omitted := false, subs := [] },
   { ctx := "body", label := "175B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "175C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "175D", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "175E", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "176", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(la)", "cl:(lb)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "176A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "176B", omitted := false, subs := [] },
   { ctx := "body", label := "176C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "176D", omitted := false, subs := [] },
   { ctx := "body", label := "176E", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := true, subs := [] }]
def instr_585_defs : List String :=
  ["affiliated entities", "Civil offence", "Commanding Officer", "convening authority", "corps", "Court martial", "Criminal Court", "enemy", "Islamic law", "junior commissioned officer", "military custody", "military reward", "non-commissioned officer", "offence", "officer", "prescribed", "warrant officer", "court martial", "regimental and other debts in camp or quarters", "representation", "representative"]
def instr_585_internalRefs : List (String × String × Nat) :=
  [("body:2A", "2", 2), ("body:2B", "2", 2), ("body:3", "2", 2), ("body:4", "2", 2), ("body:5", "2", 2), ("body:7", "8", 11), ("body:8", "2", 2), ("body:12", "11", 22), ("body:26A", "59", 76), ("body:59", "23", 35), ("body:59", "2", 2), ("body:60", "24", 36), ("body:60", "31", 45), ("body:60", "36", 50), ("body:60", "59", 76), ("body:60", "40", 54), ("body:60", "42", 56), ("body:60", "55", 69), ("body:60", "59", 76), ("body:65", "23", 35), ("body:65", "23", 35), ("body:65", "59", 76), ("body:65", "23", 35), ("body:65", "23", 35), ("body:65", "23", 35), ("body:65", "59", 76), ("body:65", "23", 35), ("body:66", "65", 82), ("body:70", "65", 82), ("body:70", "69", 86), ("body:72", "70", 87), ("body:72", "71", 88), ("body:72", "68", 85), ("body:75", "73", 90), ("body:79", "23", 35), ("body:83", "81", 99), ("body:83", "82", 100), ("body:90", "23", 35), ("body:90", "132", 153), ("body:96A", "94", 112), ("body:96A", "96", 114), ("body:96A", "23", 35), ("body:99", "24", 36), ("body:99", "31", 45), ("body:99", "59", 76), ("body:108A", "106", 126), ("body:108A", "107", 127), ("body:108A", "108", 128), ("body:111", "40", 54), ("body:111", "59", 76), ("body:122", "120", 141), ("body:122", "121", 142), ("body:124", "120", 141), ("body:124", "121", 142), ("body:131", "128", 149), ("body:133", "133A", 155), ("body:133", "133B", 156), ("body:137", "136", 160), ("body:143", "62", 79), ("body:145", "144", 168), ("body:145", "144", 168), ("body:145", "127", 148), ("body:146", "144", 168), ("body:148", "144", 168), ("body:149", "144", 168), ("body:149", "144", 168), ("body:149", "144", 168), ("body:150", "148", 172), ("body:150", "149", 173), ("body:151", "144", 168), ("body:151", "148", 172), ("body:152", "144", 168), ("body:152", "144", 168), ("body:152", "148", 172), ("body:154", "153", 177), ("body:155", "153", 177), ("body:155", "154", 178), ("body:156", "153", 177), ("body:156", "155", 179), ("body:156", "153", 177), ("body:156", "155", 179), ("body:156", "153", 177), ("body:157", "158", 182), ("body:157", "163", 187), ("body:159", "158", 182), ("body:160", "158", 182), ("body:160", "159", 183), ("body:161", "158", 182), ("body:161", "159", 183), ("body:161", "160", 184), ("body:162", "158", 182), ("body:163", "158", 182), ("body:163", "158", 182), ("body:164", "158", 182), ("body:164", "163", 187), ("body:164", "158", 182), ("body:164", "163", 187), ("body:164", "158", 182), ("body:176", "23", 35), ("body:176", "61", 78), ("body:176", "71", 88)]
def instr_585_externalRefs : List (String × String × Nat) :=
  [("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Indian Army Act, 1911", 962), ("body:2", "ORD-XXXV-1961", 646), ("body:2", "ACT-VI-1953", 578), ("body:2", "ACT-XIX-1923", 565), ("body:8", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:8", "ACT-XLV-1860", 652), ("body:8A", "the Constitution", 962), ("body:8C", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9A", "Pakistan Army (Amdt.) Act, 1976", 962), ("body:15", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:15A", "Omitted by the Pakistan Army (Amdt.) Act, 1976", 962), ("body:24", "ACT-VI-1953", 578), ("body:24", "ORD-XXXV-1961", 646), ("body:26A", "ACT-XIX-1923", 565), ("body:32", "ACT-VI-1953", 578), ("body:32", "ORD-XXXV-1961", 646), ("body:38", "ACT-VI-1953", 578), ("body:38", "ORD-XXXV-1961", 646), ("body:40", "ACT-VI-1953", 578), ("body:40", "ORD-XXXV-1961", 646), ("body:55B", "ACT-XL-2016", 708), ("body:58", "ACT-VI-1953", 578), ("body:58", "ACT-VI-1953", 578), ("body:58", "ORD-XXXV-1961", 646), ("body:59", "ACT-VI-1953", 578), ("body:59", "ORD-XXXV-1961", 646), ("body:79", "ACT-VI-1953", 578), ("body:79", "ORD-XXXV-1961", 646), ("body:109", "Evidence Act, 1872", 962), ("body:110", "ACT-V-1898", 109), ("body:110", "ACT-V-1898", 109), ("body:111", "ACT-V-1898", 109), ("body:134", "ORD-VII-1979", 562), ("body:134A", "ORD-VI-1979", 563), ("body:134A", "ORD-IX-1979", 230), ("body:142", "ACT-V-1898", 109), ("body:156", "Lunacy Act, 1912", 962), ("body:164", "Lunacy Act, 1912", 962), ("body:172", "ACT-XLVII-1950", 573), ("body:175", "ACT-V-1898", 109), ("body:176", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:176A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:176D", "Pakistan Army (Amendment) Act, 2023", 962)]
def instr_585_defRefs : List (String × String × Nat) :=
  []
def instr_585 : Instr :=
  { code := "ACT-XXXIX-1952",
    title := "Pakistan Army Act, 1952",
    year := 1952,
    sections := instr_585_sections,
    defs := instr_585_defs,
    internalRefs := instr_585_internalRefs,
    externalRefs := instr_585_externalRefs,
    defRefs := instr_585_defRefs }
theorem instr_585_internal : internalFaults instr_585 = [] := by decide +kernel
theorem instr_585_omitted : omittedRefFaults instr_585 = [] := by decide +kernel
theorem instr_585_external : externalFaults statuteIndex instr_585 = [("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Indian Army Act, 1911"), ("body:8", "the Constitution of the Islamic Republic of Pakistan"), ("body:8A", "the Constitution"), ("body:8C", "the Constitution of the Islamic Republic of Pakistan"), ("body:9A", "Pakistan Army (Amdt.) Act, 1976"), ("body:15", "the Constitution of the Islamic Republic of Pakistan"), ("body:15A", "Omitted by the Pakistan Army (Amdt.) Act, 1976"), ("body:109", "Evidence Act, 1872"), ("body:156", "Lunacy Act, 1912"), ("body:164", "Lunacy Act, 1912"), ("body:176", "the Constitution of the Islamic Republic of Pakistan"), ("body:176A", "the Constitution of the Islamic Republic of Pakistan"), ("body:176D", "Pakistan Army (Amendment) Act, 2023")] := by decide +kernel
theorem instr_585_defrefs : defRefFaults instr_585 = [] := by decide +kernel

-- ORD-XVII-1965: Pakistan Atomic Energy Commission Ordinance (PAEC), 1965
def instr_586_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "def:Atomic energy", "def:Commission", "def:special nuclear material"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "3B", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "expl", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] }]
def instr_586_defs : List String :=
  ["Atomic energy", "Commission", "special nuclear material"]
def instr_586_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:10", "23", 23)]
def instr_586_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-LIII-1952", 608), ("body:21", "ACT-XXI-1860", 819), ("body:23", "ACT-XXI-1860", 819)]
def instr_586_defRefs : List (String × String × Nat) :=
  []
def instr_586 : Instr :=
  { code := "ORD-XVII-1965",
    title := "Pakistan Atomic Energy Commission Ordinance (PAEC), 1965",
    year := 1965,
    sections := instr_586_sections,
    defs := instr_586_defs,
    internalRefs := instr_586_internalRefs,
    externalRefs := instr_586_externalRefs,
    defRefs := instr_586_defRefs }
theorem instr_586_internal : internalFaults instr_586 = [] := by decide +kernel
theorem instr_586_omitted : omittedRefFaults instr_586 = [] := by decide +kernel
theorem instr_586_external : externalFaults statuteIndex instr_586 = [] := by decide +kernel
theorem instr_586_defrefs : defRefFaults instr_586 = [] := by decide +kernel

-- ACT-I-1992: Pakistan Bait-ul-Maal Act, 1991
def instr_587_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(cb)", "cl:(d)", "cl:(e)", "def:Bait-ul-Mal", "def:Board", "def:employee", "def:Managing Director", "def:Member", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_587_defs : List String :=
  ["Bait-ul-Mal", "Board", "employee", "Managing Director", "Member", "Prescribed"]
def instr_587_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "5", 4), ("body:2", "15", 17), ("body:20", "18", 20)]
def instr_587_externalRefs : List (String × String × Nat) :=
  [("body:3", "Income Tax Ordinance, 1979", 962), ("body:21", "ACT-XLV-1860", 652)]
def instr_587_defRefs : List (String × String × Nat) :=
  []
def instr_587 : Instr :=
  { code := "ACT-I-1992",
    title := "Pakistan Bait-ul-Maal Act, 1991",
    year := 1991,
    sections := instr_587_sections,
    defs := instr_587_defs,
    internalRefs := instr_587_internalRefs,
    externalRefs := instr_587_externalRefs,
    defRefs := instr_587_defRefs }
theorem instr_587_internal : internalFaults instr_587 = [] := by decide +kernel
theorem instr_587_omitted : omittedRefFaults instr_587 = [] := by decide +kernel
theorem instr_587_external : externalFaults statuteIndex instr_587 = [("body:3", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_587_defrefs : defRefFaults instr_587 = [] := by decide +kernel

-- ORD-V-1947: Pakistan Banking (Prevention of Default and Evasion of labilities) Ordinance, 1947
def instr_588_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Bank", "def:Manager"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_588_defs : List String :=
  ["Bank", "Manager"]
def instr_588_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "4", 3), ("body:6", "4", 3), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5), ("body:8", "4", 3), ("body:8", "4", 3), ("body:8", "5", 4), ("body:8", "6", 5), ("body:9", "5", 4), ("body:9", "6", 5), ("body:9", "5", 4), ("body:9", "6", 5)]
def instr_588_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Companies Act, 1913", 962)]
def instr_588_defRefs : List (String × String × Nat) :=
  []
def instr_588 : Instr :=
  { code := "ORD-V-1947",
    title := "Pakistan Banking (Prevention of Default and Evasion of labilities) Ordinance, 1947",
    year := 1947,
    sections := instr_588_sections,
    defs := instr_588_defs,
    internalRefs := instr_588_internalRefs,
    externalRefs := instr_588_externalRefs,
    defRefs := instr_588_defRefs }
theorem instr_588_internal : internalFaults instr_588 = [] := by decide +kernel
theorem instr_588_omitted : omittedRefFaults instr_588 = [] := by decide +kernel
theorem instr_588_external : externalFaults statuteIndex instr_588 = [("body:2", "Indian Companies Act, 1913")] := by decide +kernel
theorem instr_588_defrefs : defRefFaults instr_588 = [] := by decide +kernel

-- ACT-XIII-1992: Pakistan Banking and Finance Services Commission Act, 1992
def instr_589_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Commission", "def:financial institution", "def:Member", "def:recruitment", "def:rules", "def:schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] }]
def instr_589_defs : List String :=
  ["Commission", "financial institution", "Member", "recruitment", "rules", "schedule"]
def instr_589_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "14", 13)]
def instr_589_externalRefs : List (String × String × Nat) :=
  []
def instr_589_defRefs : List (String × String × Nat) :=
  []
def instr_589 : Instr :=
  { code := "ACT-XIII-1992",
    title := "Pakistan Banking and Finance Services Commission Act, 1992",
    year := 1992,
    sections := instr_589_sections,
    defs := instr_589_defs,
    internalRefs := instr_589_internalRefs,
    externalRefs := instr_589_externalRefs,
    defRefs := instr_589_defRefs }
theorem instr_589_internal : internalFaults instr_589 = [] := by decide +kernel
theorem instr_589_omitted : omittedRefFaults instr_589 = [] := by decide +kernel
theorem instr_589_external : externalFaults statuteIndex instr_589 = [] := by decide +kernel
theorem instr_589_defrefs : defRefFaults instr_589 = [] := by decide +kernel

-- ORD-XLIII-1959: Pakistan Boy Scouts Association Ordinance, 1959
def instr_590_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_590_defs : List String :=
  []
def instr_590_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3)]
def instr_590_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-XXI-1860", 819)]
def instr_590_defRefs : List (String × String × Nat) :=
  []
def instr_590 : Instr :=
  { code := "ORD-XLIII-1959",
    title := "Pakistan Boy Scouts Association Ordinance, 1959",
    year := 1959,
    sections := instr_590_sections,
    defs := instr_590_defs,
    internalRefs := instr_590_internalRefs,
    externalRefs := instr_590_externalRefs,
    defRefs := instr_590_defRefs }
theorem instr_590_internal : internalFaults instr_590 = [] := by decide +kernel
theorem instr_590_omitted : omittedRefFaults instr_590 = [] := by decide +kernel
theorem instr_590_external : externalFaults statuteIndex instr_590 = [("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_590_defrefs : defRefFaults instr_590 = [] := by decide +kernel

-- ACT-XXXII-1973: Pakistan Broadcasting Corporation Act, 1973
def instr_591_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(fb)", "cl:(g)", "def:Board", "def:Chairman", "def:Corporation", "def:division concerned", "def:Member", "def:regulation", "def:rule", "def:SOE Act", "def:station"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(1B)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_591_defs : List String :=
  ["Board", "Chairman", "Corporation", "division concerned", "Member", "regulation", "rule", "SOE Act", "station"]
def instr_591_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:12", "3", 2)]
def instr_591_externalRefs : List (String × String × Nat) :=
  [("body:2", "State-Owned Enterprises (Ġovernance and Operations) Act, 2023", 962), ("body:3A", "ACT-VII-2023", 836), ("body:12", "Pakistan Broadcasting Corporation (Amendment) Act, 1996", 962), ("body:13", "ACT-XVII-1933", 953), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_591_defRefs : List (String × String × Nat) :=
  []
def instr_591 : Instr :=
  { code := "ACT-XXXII-1973",
    title := "Pakistan Broadcasting Corporation Act, 1973",
    year := 1973,
    sections := instr_591_sections,
    defs := instr_591_defs,
    internalRefs := instr_591_internalRefs,
    externalRefs := instr_591_externalRefs,
    defRefs := instr_591_defRefs }
theorem instr_591_internal : internalFaults instr_591 = [] := by decide +kernel
theorem instr_591_omitted : omittedRefFaults instr_591 = [] := by decide +kernel
theorem instr_591_external : externalFaults statuteIndex instr_591 = [("body:2", "State-Owned Enterprises (Ġovernance and Operations) Act, 2023"), ("body:12", "Pakistan Broadcasting Corporation (Amendment) Act, 1996"), ("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_591_defrefs : defRefFaults instr_591 = [] := by decide +kernel

-- ACT-II-1951: Pakistan Citizenship Act, 1951
def instr_592_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:alien", "def:Indo-Pakistan sub-continent", "def:minor", "def:prescribed", "def:Commonwealth citizen", "def:British protected person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14B", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "16A", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_592_defs : List String :=
  ["alien", "Indo-Pakistan sub-continent", "minor", "prescribed", "Commonwealth citizen", "British protected person"]
def instr_592_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:7", "3", 2), ("body:7", "4", 3), ("body:7", "6", 5), ("body:10", "3", 2), ("body:10", "4", 3), ("body:10", "5", 4), ("body:10", "6", 5), ("body:10", "7", 6), ("body:10", "14", 13), ("body:14A", "14", 13)]
def instr_592_externalRefs : List (String × String × Nat) :=
  [("body:2", "Government of India Act, 1935", 962), ("body:2", "ACT-IX-1875", 439), ("body:2", "British Nationality Act, 1948", 962), ("body:2", "British Nationality Act, 1948", 962), ("body:3", "ACT-XXXIX-1925", 838), ("body:5", "Pakistan Citizenship (Amendment) Ordinance, 2000", 962), ("body:9", "Naturalisation Act, 1926", 962), ("body:16", "Naturalisation Act, 1926", 962), ("body:16", "the Constitution", 962), ("body:16A", "Pakistan Citizenship (Amendment) Ordinance, 1978", 962), ("body:21", "ACT-XLV-1860", 652)]
def instr_592_defRefs : List (String × String × Nat) :=
  []
def instr_592 : Instr :=
  { code := "ACT-II-1951",
    title := "Pakistan Citizenship Act, 1951",
    year := 1951,
    sections := instr_592_sections,
    defs := instr_592_defs,
    internalRefs := instr_592_internalRefs,
    externalRefs := instr_592_externalRefs,
    defRefs := instr_592_defRefs }
theorem instr_592_internal : internalFaults instr_592 = [] := by decide +kernel
theorem instr_592_omitted : omittedRefFaults instr_592 = [] := by decide +kernel
theorem instr_592_external : externalFaults statuteIndex instr_592 = [("body:2", "Government of India Act, 1935"), ("body:2", "British Nationality Act, 1948"), ("body:2", "British Nationality Act, 1948"), ("body:5", "Pakistan Citizenship (Amendment) Ordinance, 2000"), ("body:9", "Naturalisation Act, 1926"), ("body:16", "Naturalisation Act, 1926"), ("body:16", "the Constitution"), ("body:16A", "Pakistan Citizenship (Amendment) Ordinance, 1978")] := by decide +kernel
theorem instr_592_defrefs : defRefFaults instr_592 = [] := by decide +kernel

-- ACT-XLIX-2023: Pakistan Civil Aviation Act, 2023
def instr_593_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(bb)", "cl:(cc)", "cl:(dd)", "cl:(ee)", "cl:(ff)", "cl:(gg)", "cl:(hh)", "cl:(jj)", "cl:(kk)", "ss:(1)", "cl:(ll)", "cl:(mm)", "cl:(nn)", "cl:(oo)", "cl:(pp)", "cl:(qq)", "def:Act", "def:aeronautical product", "def:Air Navigation Order", "def:air navigation service", "def:air service", "def:aircraft", "def:airport", "def:airport manager", "def:Airports Security Force", "def:Authority", "def:authorized person", "def:aviation document", "def:aviation facility", "def:aviation security", "def:aviation service", "def:Board", "def:civil aviation", "def:Collector", "def:Convention", "def:crew", "def:Director General", "def:Federal Government", "def:Federal Investigation Agency", "def:ICAO", "def:inspector", "def:medical assessor", "def:member of a committee", "def:member", "def:meteorological services", "def:Minister", "def:operator", "def:Pakistan Airport Authority", "def:pilot-in-command", "def:prescribed", "def:Prime Minister", "def:private member", "def:privilege", "def:regulations", "def:rules", "def:Secretary of the Board", "def:Secretary", "def:service provider"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(k)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "ss:(6)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(7)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "cl:(c)", "ss:(3)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(c)", "ss:(7)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "103", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "104", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "cl:(c)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "145", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "146", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_593_defs : List String :=
  ["Act", "aeronautical product", "Air Navigation Order", "air navigation service", "air service", "aircraft", "airport", "airport manager", "Airports Security Force", "Authority", "authorized person", "aviation document", "aviation facility", "aviation security", "aviation service", "Board", "civil aviation", "Collector", "Convention", "crew", "Director General", "Federal Government", "Federal Investigation Agency", "ICAO", "inspector", "medical assessor", "member of a committee", "member", "meteorological services", "Minister", "operator", "Pakistan Airport Authority", "pilot-in-command", "prescribed", "Prime Minister", "private member", "privilege", "regulations", "rules", "Secretary of the Board", "Secretary", "service provider"]
def instr_593_internalRefs : List (String × String × Nat) :=
  [("body:2", "148", 147), ("body:2", "93", 92), ("body:2", "93", 92), ("body:2", "93", 92), ("body:2", "6", 5), ("body:10", "14", 13), ("body:14", "30", 29), ("body:14", "8", 7), ("body:14", "9", 8), ("body:15", "97", 96), ("body:15", "98", 97), ("body:15", "99", 98), ("body:15", "100", 99), ("body:15", "101", 100), ("body:15", "125", 124), ("body:21", "20", 19), ("body:35", "37", 36), ("body:36", "89", 88), ("body:36", "37", 36), ("body:41", "36", 35), ("body:41", "97", 96), ("body:42", "41", 40), ("body:50", "47", 46), ("body:55", "56", 55), ("body:58", "125", 124), ("body:64", "89", 88), ("body:66", "64", 63), ("body:67", "64", 63), ("body:70", "69", 68), ("body:70", "89", 88), ("body:73", "70", 69), ("body:75", "70", 69), ("body:77", "70", 69), ("body:77", "73", 72), ("body:96", "126", 125), ("body:111", "109", 108), ("body:111", "110", 109), ("body:111", "125", 124), ("body:121", "79", 78), ("body:128", "116", 115), ("body:128", "117", 116), ("body:131", "116", 115), ("body:131", "117", 116), ("body:132", "116", 115), ("body:132", "118", 117), ("body:132", "119", 118), ("body:132", "121", 120), ("body:133", "116", 115), ("body:133", "117", 116), ("body:133", "118", 117), ("body:133", "119", 118), ("body:134", "116", 115), ("body:134", "118", 117), ("body:134", "119", 118), ("body:139", "142", 141), ("body:139", "143", 142)]
def instr_593_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XVII-1927", 429), ("body:2", "ACT-LXXVII-1975", 16), ("body:2", "ACT-VIII-1975", 251), ("body:2", "Pakistan Airport Authority Act, 2023", 962), ("body:3", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:17", "ACT-XLV-1860", 652), ("body:18", "ACT-I-1894", 409), ("body:34", "Income Tax Act, 2001", 962), ("body:77", "ACT-I-1894", 409), ("body:77", "ACT-I-1894", 409), ("body:77", "ACT-I-1894", 409), ("body:91", "Pakistan Airport Authority Act, 2023", 962), ("body:140", "Relations Act, 2012", 962), ("body:151", "ACT-LXXVII-1975", 16), ("body:151", "ACT-VIII-1975", 251), ("body:152", "ACT-XLV-2023", 580), ("body:152", "ORD-XXXII-1960", 98), ("body:152", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:153", "ORD-XXXII-1960", 98), ("body:153", "Pakistan Civil Aviation Ordinance, 1982", 962)]
def instr_593_defRefs : List (String × String × Nat) :=
  []
def instr_593 : Instr :=
  { code := "ACT-XLIX-2023",
    title := "Pakistan Civil Aviation Act, 2023",
    year := 2023,
    sections := instr_593_sections,
    defs := instr_593_defs,
    internalRefs := instr_593_internalRefs,
    externalRefs := instr_593_externalRefs,
    defRefs := instr_593_defRefs }
theorem instr_593_internal : internalFaults instr_593 = [] := by decide +kernel
theorem instr_593_omitted : omittedRefFaults instr_593 = [] := by decide +kernel
theorem instr_593_external : externalFaults statuteIndex instr_593 = [("body:2", "Pakistan Airport Authority Act, 2023"), ("body:3", "Pakistan Civil Aviation Ordinance, 1982"), ("body:34", "Income Tax Act, 2001"), ("body:91", "Pakistan Airport Authority Act, 2023"), ("body:140", "Relations Act, 2012"), ("body:152", "Pakistan Civil Aviation Ordinance, 1982"), ("body:153", "Pakistan Civil Aviation Ordinance, 1982")] := by decide +kernel
theorem instr_593_defrefs : defRefFaults instr_593 = [] := by decide +kernel

-- ORD-XXX-1982: Pakistan Civil Aviation Authority Ordinance, 1982
def instr_594_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "def:aerodrome", "def:airport", "def:Authority", "def:Board", "def:Chairman", "def:Director-General", "def:licence", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(4)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "prov", "ss:(10)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] }]
def instr_594_defs : List String :=
  ["aerodrome", "airport", "Authority", "Board", "Chairman", "Director-General", "licence", "member"]
def instr_594_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "7", 6), ("body:5", "11", 10), ("body:9", "5", 4), ("body:21", "18", 17)]
def instr_594_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-I-1894", 409), ("body:11", "ORD-LIV-1965", 250), ("body:13", "ACT-XLV-1860", 652), ("body:16", "ACT-XIX-1974", 51), ("body:19", "ACT-IX-1914", 436), ("body:22", "Wealth Tax Act, 1963", 962), ("body:22", "Income-tax Ordinance, 1979", 962), ("body:23", "Industrial Relations Ordinance, 1969", 962)]
def instr_594_defRefs : List (String × String × Nat) :=
  []
def instr_594 : Instr :=
  { code := "ORD-XXX-1982",
    title := "Pakistan Civil Aviation Authority Ordinance, 1982",
    year := 1982,
    sections := instr_594_sections,
    defs := instr_594_defs,
    internalRefs := instr_594_internalRefs,
    externalRefs := instr_594_externalRefs,
    defRefs := instr_594_defRefs }
theorem instr_594_internal : internalFaults instr_594 = [] := by decide +kernel
theorem instr_594_omitted : omittedRefFaults instr_594 = [] := by decide +kernel
theorem instr_594_external : externalFaults statuteIndex instr_594 = [("body:22", "Wealth Tax Act, 1963"), ("body:22", "Income-tax Ordinance, 1979"), ("body:23", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_594_defrefs : defRefFaults instr_594 = [] := by decide +kernel

-- ACT-X-2017: Pakistan Climate Change Act, 2017
def instr_595_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "def:adaptation", "def:Authority", "def:Council", "def:climate change", "def:Fund", "def:Government", "def:greenhouse gas", "def:mitigation", "def:prescribed", "def:regulations", "def:rules", "def:Schedule", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] }]
def instr_595_defs : List String :=
  ["adaptation", "Authority", "Council", "climate change", "Fund", "Government", "greenhouse gas", "mitigation", "prescribed", "regulations", "rules", "Schedule", "Tribunal"]
def instr_595_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "3", 2), ("body:2", "12", 11), ("body:11", "7", 6), ("body:13", "12", 11)]
def instr_595_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIV-1997", 607), ("body:2", "ACT-XXXIV-1997", 607), ("body:3", "ACT-XXIV-2010", 505)]
def instr_595_defRefs : List (String × String × Nat) :=
  []
def instr_595 : Instr :=
  { code := "ACT-X-2017",
    title := "Pakistan Climate Change Act, 2017",
    year := 2017,
    sections := instr_595_sections,
    defs := instr_595_defs,
    internalRefs := instr_595_internalRefs,
    externalRefs := instr_595_externalRefs,
    defRefs := instr_595_defRefs }
theorem instr_595_internal : internalFaults instr_595 = [] := by decide +kernel
theorem instr_595_omitted : omittedRefFaults instr_595 = [] := by decide +kernel
theorem instr_595_external : externalFaults statuteIndex instr_595 = [] := by decide +kernel
theorem instr_595_defrefs : defRefFaults instr_595 = [] := by decide +kernel

-- ACT-XVIII-1973: Pakistan Coast Guards Act, 1973
def instr_596_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := true, subs := [] }]
def instr_596_defs : List String :=
  []
def instr_596_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "4", 3), ("body:2", "4", 3), ("body:2", "3", 2), ("body:2", "4", 3), ("body:5", "4", 3), ("body:18", "4", 3)]
def instr_596_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XXXIX-1952", 584), ("body:8", "ACT-XXXIX-1952", 584), ("body:14", "ACT-IV-1969", 150), ("body:14", "ACT-V-1861", 689), ("body:14", "ACT-V-1898", 109), ("body:15", "ACT-IV-1969", 150)]
def instr_596_defRefs : List (String × String × Nat) :=
  []
def instr_596 : Instr :=
  { code := "ACT-XVIII-1973",
    title := "Pakistan Coast Guards Act, 1973",
    year := 1973,
    sections := instr_596_sections,
    defs := instr_596_defs,
    internalRefs := instr_596_internalRefs,
    externalRefs := instr_596_externalRefs,
    defRefs := instr_596_defRefs }
theorem instr_596_internal : internalFaults instr_596 = [] := by decide +kernel
theorem instr_596_omitted : omittedRefFaults instr_596 = [] := by decide +kernel
theorem instr_596_external : externalFaults statuteIndex instr_596 = [] := by decide +kernel
theorem instr_596_defrefs : defRefFaults instr_596 = [] := by decide +kernel

-- ACT-III-1906: Pakistan Coinage Act,1906
def instr_597_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:the Mint", "def:prescribed", "def:remedy", "def:standard weight"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := true, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)"] },
   { ctx := "body", label := "14", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "15A", omitted := false, subs := [] },
   { ctx := "body", label := "15AA", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(b)", "cl:(a)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] }]
def instr_597_defs : List String :=
  ["the Mint", "prescribed", "remedy", "standard weight"]
def instr_597_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5), ("body:13", "6", 5), ("body:15A", "13", 12), ("body:17", "16", 17), ("body:17", "16", 17), ("body:18", "16", 17), ("body:18", "16", 17), ("body:19", "16", 17), ("body:19", "16", 17), ("body:19", "18", 19), ("body:19", "17", 18), ("body:21", "16", 17), ("body:21", "20", 21), ("body:21", "17", 18)]
def instr_597_externalRefs : List (String × String × Nat) :=
  []
def instr_597_defRefs : List (String × String × Nat) :=
  []
def instr_597 : Instr :=
  { code := "ACT-III-1906",
    title := "Pakistan Coinage Act,1906",
    year := 1906,
    sections := instr_597_sections,
    defs := instr_597_defs,
    internalRefs := instr_597_internalRefs,
    externalRefs := instr_597_externalRefs,
    defRefs := instr_597_defRefs }
theorem instr_597_internal : internalFaults instr_597 = [] := by decide +kernel
theorem instr_597_omitted : omittedRefFaults instr_597 = [] := by decide +kernel
theorem instr_597_external : externalFaults statuteIndex instr_597 = [] := by decide +kernel
theorem instr_597_defrefs : defRefFaults instr_597 = [] := by decide +kernel

-- ORD-XX-1962: Pakistan College of Physicians and Surgeons Ordinance, I962
def instr_598_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:College", "def:Council", "def:Fellow", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_598_defs : List String :=
  ["College", "Council", "Fellow", "prescribed"]
def instr_598_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "19", 18), ("body:4", "3", 2), ("body:4", "9", 8)]
def instr_598_externalRefs : List (String × String × Nat) :=
  [("body:17", "ACT-XLV-1860", 652)]
def instr_598_defRefs : List (String × String × Nat) :=
  []
def instr_598 : Instr :=
  { code := "ORD-XX-1962",
    title := "Pakistan College of Physicians and Surgeons Ordinance, I962",
    year := 1962,
    sections := instr_598_sections,
    defs := instr_598_defs,
    internalRefs := instr_598_internalRefs,
    externalRefs := instr_598_externalRefs,
    defRefs := instr_598_defRefs }
theorem instr_598_internal : internalFaults instr_598 = [] := by decide +kernel
theorem instr_598_omitted : omittedRefFaults instr_598 = [] := by decide +kernel
theorem instr_598_external : externalFaults statuteIndex instr_598 = [] := by decide +kernel
theorem instr_598_defrefs : defRefFaults instr_598 = [] := by decide +kernel

-- ACT-IX-2017: Pakistan Commissions of Inquiry Act, 2017
def instr_599_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Commission", "def:Chairperson", "def:CrPC", "def:PPC", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_599_defs : List String :=
  ["Commission", "Chairperson", "CrPC", "PPC", "rules"]
def instr_599_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_599_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:4", "ACT-V-1908", 108), ("body:4", "ACT-V-1908", 108), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109), ("body:10", "ACT-V-1908", 108), ("body:19", "Pakistan Commissions of Inquiry Act, 1956", 962), ("body:19", "Pakistan Commissions of Inquiry Act, 1956", 962), ("body:19", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_599_defRefs : List (String × String × Nat) :=
  []
def instr_599 : Instr :=
  { code := "ACT-IX-2017",
    title := "Pakistan Commissions of Inquiry Act, 2017",
    year := 2017,
    sections := instr_599_sections,
    defs := instr_599_defs,
    internalRefs := instr_599_internalRefs,
    externalRefs := instr_599_externalRefs,
    defRefs := instr_599_defRefs }
theorem instr_599_internal : internalFaults instr_599 = [] := by decide +kernel
theorem instr_599_omitted : omittedRefFaults instr_599 = [] := by decide +kernel
theorem instr_599_external : externalFaults statuteIndex instr_599 = [("body:19", "Pakistan Commissions of Inquiry Act, 1956"), ("body:19", "Pakistan Commissions of Inquiry Act, 1956"), ("body:19", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_599_defrefs : defRefFaults instr_599 = [] := by decide +kernel

-- ACT-XIV-2017: Pakistan Council for Science and Technology Act, 2017
def instr_600_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:Board", "def:Chairperson", "def:Council", "def:Executive Committee", "def:expert committee", "def:member", "def:prescribed", "def:President", "def:regulations", "def:Resolution", "def:Vice-President"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov"] }]
def instr_600_defs : List String :=
  ["Board", "Chairperson", "Council", "Executive Committee", "expert committee", "member", "prescribed", "President", "regulations", "Resolution", "Vice-President"]
def instr_600_internalRefs : List (String × String × Nat) :=
  [("body:2", "11", 10), ("body:2", "14", 13), ("body:2", "22", 21), ("body:15", "22", 21)]
def instr_600_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-LXXI-1973", 102), ("body:23", "ORD-XLIX-2001", 333)]
def instr_600_defRefs : List (String × String × Nat) :=
  []
def instr_600 : Instr :=
  { code := "ACT-XIV-2017",
    title := "Pakistan Council for Science and Technology Act, 2017",
    year := 2017,
    sections := instr_600_sections,
    defs := instr_600_defs,
    internalRefs := instr_600_internalRefs,
    externalRefs := instr_600_externalRefs,
    defRefs := instr_600_defRefs }
theorem instr_600_internal : internalFaults instr_600 = [] := by decide +kernel
theorem instr_600_omitted : omittedRefFaults instr_600 = [] := by decide +kernel
theorem instr_600_external : externalFaults statuteIndex instr_600 = [] := by decide +kernel
theorem instr_600_defrefs : defRefFaults instr_600 = [] := by decide +kernel

-- ORD-IX-1983: Pakistan Council of Architects and Town Planners Ordinance, 1983
def instr_601_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:architect", "def:architectural and town planning public organisation", "def:bye-law", "def:Chairman", "def:Council", "def:Executive Committee", "def:institution", "def:member", "def:prescribed", "def:professional architectural work", "def:professional town planning work", "def:Register", "def:Registrar", "def:University", "def:Vice Chairman"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "expl", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "12", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch2", label := "16", omitted := false, subs := [] },
   { ctx := "sch2", label := "17", omitted := false, subs := [] },
   { ctx := "sch2", label := "18", omitted := false, subs := [] },
   { ctx := "sch2", label := "19", omitted := false, subs := [] },
   { ctx := "sch2", label := "20", omitted := false, subs := [] },
   { ctx := "sch2", label := "21", omitted := false, subs := [] },
   { ctx := "sch2", label := "22", omitted := false, subs := [] },
   { ctx := "sch2", label := "23", omitted := false, subs := [] },
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "26", omitted := false, subs := [] },
   { ctx := "sch2", label := "27", omitted := false, subs := [] },
   { ctx := "sch2", label := "28", omitted := false, subs := [] },
   { ctx := "sch2", label := "29", omitted := false, subs := [] },
   { ctx := "sch2", label := "30", omitted := false, subs := [] },
   { ctx := "sch2", label := "31", omitted := false, subs := [] },
   { ctx := "sch2", label := "32", omitted := false, subs := [] },
   { ctx := "sch2", label := "33", omitted := false, subs := [] },
   { ctx := "sch2", label := "34", omitted := false, subs := [] },
   { ctx := "sch2", label := "35", omitted := false, subs := [] },
   { ctx := "sch2", label := "36", omitted := false, subs := [] },
   { ctx := "sch2", label := "37", omitted := false, subs := [] },
   { ctx := "sch2", label := "38", omitted := false, subs := [] },
   { ctx := "sch2", label := "39", omitted := false, subs := [] },
   { ctx := "sch2", label := "40", omitted := false, subs := [] },
   { ctx := "sch2", label := "41", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "partII/14", omitted := false, subs := [] }]
def instr_601_defs : List String :=
  ["architect", "architectural and town planning public organisation", "bye-law", "Chairman", "Council", "Executive Committee", "institution", "member", "prescribed", "professional architectural work", "professional town planning work", "Register", "Registrar", "University", "Vice Chairman"]
def instr_601_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "16", 15), ("body:4", "3", 2), ("body:7", "3", 2), ("body:9", "3", 2), ("body:16", "28", 27), ("body:18", "17", 16), ("body:19", "22", 21), ("body:23", "22", 21), ("body:26", "22", 21), ("body:29", "26", 25), ("body:30", "19", 18), ("body:30", "20", 19), ("body:30", "21", 20), ("body:30", "22", 21), ("body:30", "23", 22), ("body:30", "24", 23), ("body:30", "26", 25), ("body:30", "27", 26), ("body:30", "28", 27), ("body:30", "29", 28), ("body:31", "28", 27)]
def instr_601_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-V-1908", 108), ("body:24", "ACT-XLV-1860", 652), ("body:24", "ACT-V-1898", 109), ("body:24", "Evidence Act, 1872", 962), ("body:25", "ORD-X-1961", 87), ("body:32", "ACT-V-1908", 108)]
def instr_601_defRefs : List (String × String × Nat) :=
  []
def instr_601 : Instr :=
  { code := "ORD-IX-1983",
    title := "Pakistan Council of Architects and Town Planners Ordinance, 1983",
    year := 1983,
    sections := instr_601_sections,
    defs := instr_601_defs,
    internalRefs := instr_601_internalRefs,
    externalRefs := instr_601_externalRefs,
    defRefs := instr_601_defRefs }
theorem instr_601_internal : internalFaults instr_601 = [] := by decide +kernel
theorem instr_601_omitted : omittedRefFaults instr_601 = [] := by decide +kernel
theorem instr_601_external : externalFaults statuteIndex instr_601 = [("body:24", "Evidence Act, 1872")] := by decide +kernel
theorem instr_601_defrefs : defRefFaults instr_601 = [] := by decide +kernel

-- ACT-I-2007: Pakistan Council of Research in Water Resources Act, 2007
def instr_602_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:Board", "def:Chairman", "def:Council", "def:Executive Committee", "def:Member", "def:prescribed", "def:President", "def:regulations", "def:rules", "def:Secretary", "def:Technical Advisory Committee", "def:water resources"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] }]
def instr_602_defs : List String :=
  ["Board", "Chairman", "Council", "Executive Committee", "Member", "prescribed", "President", "regulations", "rules", "Secretary", "Technical Advisory Committee", "water resources"]
def instr_602_internalRefs : List (String × String × Nat) :=
  [("body:3", "25", 24), ("body:8", "6", 5), ("body:12", "8", 7), ("body:15", "25", 24)]
def instr_602_externalRefs : List (String × String × Nat) :=
  [("body:26", "ORD-XLIX-2001", 333), ("body:27", "Industrial Relations Ordinance, 2002", 962)]
def instr_602_defRefs : List (String × String × Nat) :=
  []
def instr_602 : Instr :=
  { code := "ACT-I-2007",
    title := "Pakistan Council of Research in Water Resources Act, 2007",
    year := 2007,
    sections := instr_602_sections,
    defs := instr_602_defs,
    internalRefs := instr_602_internalRefs,
    externalRefs := instr_602_externalRefs,
    defRefs := instr_602_defRefs }
theorem instr_602_internal : internalFaults instr_602 = [] := by decide +kernel
theorem instr_602_omitted : omittedRefFaults instr_602 = [] := by decide +kernel
theorem instr_602_external : externalFaults statuteIndex instr_602 = [("body:27", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_602_defrefs : defRefFaults instr_602 = [] := by decide +kernel

-- ACT-XXX-1973: Pakistan Council of Scientific and Industrial Research Act, 1973
def instr_603_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "def:Chairman", "def:Council", "def:Governing Body", "def:institute", "def:member", "def:prescribed", "def:registered Council"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] }]
def instr_603_defs : List String :=
  ["Chairman", "Council", "Governing Body", "institute", "member", "prescribed", "registered Council"]
def instr_603_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:10", "22", 22)]
def instr_603_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819), ("body:3A", "Industrial Relations Ordinance, 1969", 962), ("body:22", "ACT-XXI-1860", 819)]
def instr_603_defRefs : List (String × String × Nat) :=
  []
def instr_603 : Instr :=
  { code := "ACT-XXX-1973",
    title := "Pakistan Council of Scientific and Industrial Research Act, 1973",
    year := 1973,
    sections := instr_603_sections,
    defs := instr_603_defs,
    internalRefs := instr_603_internalRefs,
    externalRefs := instr_603_externalRefs,
    defRefs := instr_603_defRefs }
theorem instr_603_internal : internalFaults instr_603 = [] := by decide +kernel
theorem instr_603_omitted : omittedRefFaults instr_603 = [] := by decide +kernel
theorem instr_603_external : externalFaults statuteIndex instr_603 = [("body:3A", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_603_defrefs : defRefFaults instr_603 = [] := by decide +kernel

-- ACT-XL-1958: Pakistan Criminal Law Amendment Act, 1958
def instr_604_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:appropriate Government", "def:public servant", "def:Special Judge"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := true, subs := [] }]
def instr_604_defs : List String :=
  ["appropriate Government", "public servant", "Special Judge"]
def instr_604_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3), ("body:6", "4", 3), ("body:6", "4", 3), ("body:6", "5", 4)]
def instr_604_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:3", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-XLV-1860", 652), ("body:6", "ACT-II-1947", 706), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:7", "ACT-XLV-1860", 652), ("body:7", "ACT-XLV-1860", 652), ("body:7", "ACT-XLV-1860", 652), ("body:10", "ACT-V-1898", 109), ("body:10", "ACT-V-1898", 109), ("body:11", "ACT-V-1898", 109), ("body:12", "ACT-V-1898", 109)]
def instr_604_defRefs : List (String × String × Nat) :=
  []
def instr_604 : Instr :=
  { code := "ACT-XL-1958",
    title := "Pakistan Criminal Law Amendment Act, 1958",
    year := 1958,
    sections := instr_604_sections,
    defs := instr_604_defs,
    internalRefs := instr_604_internalRefs,
    externalRefs := instr_604_externalRefs,
    defRefs := instr_604_defRefs }
theorem instr_604_internal : internalFaults instr_604 = [] := by decide +kernel
theorem instr_604_omitted : omittedRefFaults instr_604 = [] := by decide +kernel
theorem instr_604_external : externalFaults statuteIndex instr_604 = [] := by decide +kernel
theorem instr_604_defrefs : defRefFaults instr_604 = [] := by decide +kernel

-- ACT-XXIX-1950: Pakistan Currency Act, 1950
def instr_605_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:Pakistan one-rupee note"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_605_defs : List String :=
  ["Pakistan one-rupee note"]
def instr_605_internalRefs : List (String × String × Nat) :=
  []
def instr_605_externalRefs : List (String × String × Nat) :=
  [("body:1", "Pakistan Currency Ordinance, 1948", 962), ("body:4", "ACT-XLV-1860", 652)]
def instr_605_defRefs : List (String × String × Nat) :=
  []
def instr_605 : Instr :=
  { code := "ACT-XXIX-1950",
    title := "Pakistan Currency Act, 1950",
    year := 1950,
    sections := instr_605_sections,
    defs := instr_605_defs,
    internalRefs := instr_605_internalRefs,
    externalRefs := instr_605_externalRefs,
    defRefs := instr_605_defRefs }
theorem instr_605_internal : internalFaults instr_605 = [] := by decide +kernel
theorem instr_605_omitted : omittedRefFaults instr_605 = [] := by decide +kernel
theorem instr_605_external : externalFaults statuteIndex instr_605 = [("body:1", "Pakistan Currency Ordinance, 1948")] := by decide +kernel
theorem instr_605_defrefs : defRefFaults instr_605 = [] := by decide +kernel

-- ORD-XIII-2002: Pakistan Electronic Media Regulatory Authority Ordinance (PEMRA), 2002
def instr_606_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "cl:(ha)", "cl:(haa)", "cl:(hb)", "cl:(hc)", "cl:(hd)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(ka)", "cl:(kb)", "cl:(l)", "cl:(la)", "cl:(laa)", "cl:(m)", "cl:(n)", "cl:(na)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(ta)", "cl:(u)", "cl:(ua)", "scl:(v)", "cl:(va)", "cl:(w)", "def:advertisement", "def:Authority", "def:broadcast media", "def:broadcast station", "def:broadcaster", "def:Cable TV", "def:Chairman", "def:Chairperson", "def:channel", "def:channel provider", "def:copyright", "def:disinformation", "def:distribution service", "def:DTH", "def:electronic media", "def:electronic media employee", "def:foreign company", "def:frequency", "def:FAB", "def:illegal operation", "def:LMDS", "def:media enterprise", "def:misinformation", "def:MMDS", "def:licence", "def:licensee", "def:newspaper", "def:member", "def:national broadcaster", "def:PTA", "def:person", "def:prescribed", "def:programme", "def:regulations", "def:rules", "def:severe violation", "def:teleport", "def:timely payment of dues", "def:uplinking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(2A)", "prov", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "20B", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "ss:(4)", "ss:(5)", "prov", "expl", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "29A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29B", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "30B", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33A", omitted := false, subs := [] },
   { ctx := "body", label := "33B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "39A", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] }]
def instr_606_defs : List String :=
  ["advertisement", "Authority", "broadcast media", "broadcast station", "broadcaster", "Cable TV", "Chairman", "Chairperson", "channel", "channel provider", "copyright", "disinformation", "distribution service", "DTH", "electronic media", "electronic media employee", "foreign company", "frequency", "FAB", "illegal operation", "LMDS", "media enterprise", "misinformation", "MMDS", "licence", "licensee", "newspaper", "member", "national broadcaster", "PTA", "person", "prescribed", "programme", "regulations", "rules", "severe violation", "teleport", "timely payment of dues", "uplinking"]
def instr_606_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:34A", "33", 38)]
def instr_606_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXXIV-1962", 128), ("body:2", "Pakistan Telecommunication (Reorganization) Act, 1996", 962), ("body:2", "ORD-XCVIII-2002", 704), ("body:2", "Pakistan Telecommunication (Reorganisation) Act, 1996", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:12", "ACT-XLV-1860", 652), ("body:16", "ORD-X-1961", 87), ("body:20", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:32", "the Constitution", 962), ("body:35", "ACT-V-1898", 109)]
def instr_606_defRefs : List (String × String × Nat) :=
  []
def instr_606 : Instr :=
  { code := "ORD-XIII-2002",
    title := "Pakistan Electronic Media Regulatory Authority Ordinance (PEMRA), 2002",
    year := 2002,
    sections := instr_606_sections,
    defs := instr_606_defs,
    internalRefs := instr_606_internalRefs,
    externalRefs := instr_606_externalRefs,
    defRefs := instr_606_defRefs }
theorem instr_606_internal : internalFaults instr_606 = [] := by decide +kernel
theorem instr_606_omitted : omittedRefFaults instr_606 = [] := by decide +kernel
theorem instr_606_external : externalFaults statuteIndex instr_606 = [("body:2", "Pakistan Telecommunication (Reorganization) Act, 1996"), ("body:2", "Pakistan Telecommunication (Reorganisation) Act, 1996"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:20", "the Constitution of the Islamic Republic of Pakistan"), ("body:32", "the Constitution")] := by decide +kernel
theorem instr_606_defrefs : defRefFaults instr_606 = [] := by decide +kernel

-- ACT-V-1976: Pakistan Engineering Council Act (PEC), 1975
def instr_607_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:Accreditation Committee", "def:accredited engineering qualification", "def:bye-laws", "def:Chairman", "def:Constructor", "def:consulting engineer", "def:continued professional development", "def:Council", "def:creativity", "def:engineering institution", "def:engineering products'", "def:engineering profession", "def:engineering public organization", "def:engineering services", "def:engineering university", "def:enrolment committee", "def:Governing Body", "def:learned societies", "def:Management Committee", "def:member", "def:Operator", "def:prescribed", "def:professional engineer", "def:professional engineering bodies'", "def:professional engineering work", "def:Register", "def:registered engineer", "def:registered", "def:Registrar", "def:Senior Vice-Chairman", "def:Think Tank", "def:Think Tank Committees", "def:University", "def:Subsidiary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(7A)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "25A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "29A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "30B", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := true, subs := [] }]
def instr_607_defs : List String :=
  ["Accreditation Committee", "accredited engineering qualification", "bye-laws", "Chairman", "Constructor", "consulting engineer", "continued professional development", "Council", "creativity", "engineering institution", "engineering products'", "engineering profession", "engineering public organization", "engineering services", "engineering university", "enrolment committee", "Governing Body", "learned societies", "Management Committee", "member", "Operator", "prescribed", "professional engineer", "professional engineering bodies'", "professional engineering work", "Register", "registered engineer", "registered", "Registrar", "Senior Vice-Chairman", "Think Tank", "Think Tank Committees", "University", "Subsidiary"]
def instr_607_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 15), ("body:2", "3", 2), ("body:2", "17", 18), ("body:2", "16", 17), ("body:7", "3", 2), ("body:18", "17", 18), ("body:19", "17", 18), ("body:19", "22", 23), ("body:20", "22", 23), ("body:28", "27", 29), ("body:28", "27", 29), ("body:29", "27", 29)]
def instr_607_externalRefs : List (String × String × Nat) :=
  [("body:20", "PO-X-1984", 755), ("body:23", "ACT-V-1908", 108), ("body:23", "ACT-XLV-1860", 652), ("body:23", "ACT-V-1898", 109), ("body:23", "PO-X-1984", 755), ("body:24", "ORD-X-1961", 87), ("body:30", "ACT-V-1908", 108), ("body:30B", "Pakistan Engineering Council (Amendment) Act, 2009", 962)]
def instr_607_defRefs : List (String × String × Nat) :=
  []
def instr_607 : Instr :=
  { code := "ACT-V-1976",
    title := "Pakistan Engineering Council Act (PEC), 1975",
    year := 1975,
    sections := instr_607_sections,
    defs := instr_607_defs,
    internalRefs := instr_607_internalRefs,
    externalRefs := instr_607_externalRefs,
    defRefs := instr_607_defRefs }
theorem instr_607_internal : internalFaults instr_607 = [] := by decide +kernel
theorem instr_607_omitted : omittedRefFaults instr_607 = [] := by decide +kernel
theorem instr_607_external : externalFaults statuteIndex instr_607 = [("body:30B", "Pakistan Engineering Council (Amendment) Act, 2009")] := by decide +kernel
theorem instr_607_defrefs : defRefFaults instr_607 = [] := by decide +kernel

-- ACT-XXXIV-1997: Pakistan Environmental Protection Act, 1997
def instr_608_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "def:adverse environmental effect", "def:agricultural waste", "def:air pollutant", "def:biological diversity", "def:Council", "def:discharge", "def:ecosystem", "def:effluent", "def:emission standards", "def:environment", "def:environmental impact assessment", "def:Environmental Magistrate", "def:Environmental Tribunal", "def:factory", "def:Federal Agency", "def:Government Agency", "def:hazardous substance", "def:hazardous waste", "def:historic waters", "def:hospital waste", "def:industrial activity", "def:industrial waste", "def:initial environmental examination", "def:local authority", "def:local council", "def:motor vehicle", "def:municipal waste", "def:National Environmental Quality Standards", "def:noise", "def:nuclear waste", "def:person", "def:pollution", "def:prescribed", "def:project", "def:proponent", "def:Provincial Agency", "def:regulations", "def:rules", "def:sewage", "def:standards", "def:sustainable development", "def:vessel", "def:waste"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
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
def instr_608_defs : List String :=
  ["adverse environmental effect", "agricultural waste", "air pollutant", "biological diversity", "Council", "discharge", "ecosystem", "effluent", "emission standards", "environment", "environmental impact assessment", "Environmental Magistrate", "Environmental Tribunal", "factory", "Federal Agency", "Government Agency", "hazardous substance", "hazardous waste", "historic waters", "hospital waste", "industrial activity", "industrial waste", "initial environmental examination", "local authority", "local council", "motor vehicle", "municipal waste", "National Environmental Quality Standards", "noise", "nuclear waste", "person", "pollution", "prescribed", "project", "proponent", "Provincial Agency", "regulations", "rules", "sewage", "standards", "sustainable development", "vessel", "waste"]
def instr_608_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "24", 23), ("body:2", "20", 19), ("body:2", "5", 4), ("body:2", "6", 5), ("body:2", "4", 3), ("body:2", "8", 7), ("body:6", "12", 11), ("body:8", "26", 25), ("body:10", "9", 8), ("body:11", "6", 5), ("body:15", "6", 5), ("body:17", "11", 10), ("body:17", "12", 11), ("body:17", "13", 12), ("body:17", "16", 15), ("body:17", "11", 10), ("body:17", "15", 14), ("body:17", "14", 13), ("body:17", "15", 14), ("body:17", "11", 10), ("body:17", "13", 12), ("body:17", "14", 13), ("body:17", "16", 15), ("body:21", "17", 16), ("body:21", "17", 16), ("body:24", "17", 16), ("body:33", "12", 11)]
def instr_608_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "ORD-II-1971", 10), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:7", "ACT-V-1898", 109), ("body:18", "Companies Ordinance, 1984", 962), ("body:18", "ACT-XXI-1860", 819), ("body:18", "Cooperative Societies Act, 1925", 962), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-V-1908", 108), ("body:21", "ACT-V-1908", 108), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-XLV-1860", 652), ("body:21", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:34", "Pakistan Environmental Protection Ordinance, 1983", 962), ("body:34", "Pakistan Environmental Protection Ordinance, 1983", 962)]
def instr_608_defRefs : List (String × String × Nat) :=
  []
def instr_608 : Instr :=
  { code := "ACT-XXXIV-1997",
    title := "Pakistan Environmental Protection Act, 1997",
    year := 1997,
    sections := instr_608_sections,
    defs := instr_608_defs,
    internalRefs := instr_608_internalRefs,
    externalRefs := instr_608_externalRefs,
    defRefs := instr_608_defRefs }
theorem instr_608_internal : internalFaults instr_608 = [] := by decide +kernel
theorem instr_608_omitted : omittedRefFaults instr_608 = [] := by decide +kernel
theorem instr_608_external : externalFaults statuteIndex instr_608 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:18", "Companies Ordinance, 1984"), ("body:18", "Cooperative Societies Act, 1925"), ("body:34", "Pakistan Environmental Protection Ordinance, 1983"), ("body:34", "Pakistan Environmental Protection Ordinance, 1983")] := by decide +kernel
theorem instr_608_defrefs : defRefFaults instr_608 = [] := by decide +kernel

-- ACT-LIII-1952: Pakistan Essential Services (Maintenance) Act, 1952
def instr_609_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:employment"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "expl", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7A", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] }]
def instr_609_defs : List String :=
  ["employment"]
def instr_609_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "4", 3), ("body:5", "3", 2), ("body:6", "3", 2)]
def instr_609_externalRefs : List (String × String × Nat) :=
  [("body:6", "Pakistan Essential Services (Maintenance) (Amendment) Ordinance, 1978", 962), ("body:7", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:7A", "Industrial Disputes Ordinance, 1969", 962)]
def instr_609_defRefs : List (String × String × Nat) :=
  []
def instr_609 : Instr :=
  { code := "ACT-LIII-1952",
    title := "Pakistan Essential Services (Maintenance) Act, 1952",
    year := 1952,
    sections := instr_609_sections,
    defs := instr_609_defs,
    internalRefs := instr_609_internalRefs,
    externalRefs := instr_609_externalRefs,
    defRefs := instr_609_defRefs }
theorem instr_609_internal : internalFaults instr_609 = [] := by decide +kernel
theorem instr_609_omitted : omittedRefFaults instr_609 = [] := by decide +kernel
theorem instr_609_external : externalFaults statuteIndex instr_609 = [("body:6", "Pakistan Essential Services (Maintenance) (Amendment) Ordinance, 1978"), ("body:7A", "Industrial Disputes Ordinance, 1969")] := by decide +kernel
theorem instr_609_defrefs : defRefFaults instr_609 = [] := by decide +kernel

-- ACT-XXXV-1997: Pakistan Fish Inspection and Quality Control Act, 1997
def instr_610_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:certificate of quality and origin", "def:Director-General", "def:export", "def:fish", "def:fish exporter", "def:fish inspection", "def:fish processing", "def:Fishery Officer", "def:Fishery product", "def:Inspection Committee", "def:prescribed", "def:processing plant", "def:quality control", "def:registration", "def:registration authority", "def:rules", "def:unwholesome"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] }]
def instr_610_defs : List String :=
  ["certificate of quality and origin", "Director-General", "export", "fish", "fish exporter", "fish inspection", "fish processing", "Fishery Officer", "Fishery product", "Inspection Committee", "prescribed", "processing plant", "quality control", "registration", "registration authority", "rules", "unwholesome"]
def instr_610_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:6", "3", 2)]
def instr_610_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-V-1898", 109)]
def instr_610_defRefs : List (String × String × Nat) :=
  []
def instr_610 : Instr :=
  { code := "ACT-XXXV-1997",
    title := "Pakistan Fish Inspection and Quality Control Act, 1997",
    year := 1997,
    sections := instr_610_sections,
    defs := instr_610_defs,
    internalRefs := instr_610_internalRefs,
    externalRefs := instr_610_externalRefs,
    defRefs := instr_610_defRefs }
theorem instr_610_internal : internalFaults instr_610 = [] := by decide +kernel
theorem instr_610_omitted : omittedRefFaults instr_610 = [] := by decide +kernel
theorem instr_610_external : externalFaults statuteIndex instr_610 = [] := by decide +kernel
theorem instr_610_defrefs : defRefFaults instr_610 = [] := by decide +kernel

-- ACT-XLIII-2023: Pakistan General Cosmetics Act, 2023
def instr_611_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:Analyst", "def:Association", "def:Authority", "def:Counterfeit cosmetic", "def:Division concerned", "def:expiry date", "def:free sale certificate", "def:general cosmetic", "def:Government", "def:inspector", "def:label", "def:manufacturing date", "def:Prescribed", "def:president", "def:PSQCA", "def:Rules", "def:standards and quality certificate", "def:substandard cosmetics"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_611_defs : List String :=
  ["Analyst", "Association", "Authority", "Counterfeit cosmetic", "Division concerned", "expiry date", "free sale certificate", "general cosmetic", "Government", "inspector", "label", "manufacturing date", "Prescribed", "president", "PSQCA", "Rules", "standards and quality certificate", "substandard cosmetics"]
def instr_611_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_611_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-III-2013", 864), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:2", "ACT-VI-1996", 663), ("body:2", "ACT-VI-1996", 663), ("body:2", "ACT-VI-1996", 663), ("body:9", "ACT-XLV-1860", 652), ("body:9", "ACT-XLV-1860", 652), ("body:12", "ACT-XLV-1860", 652), ("body:16", "ACT-XLV-1860", 652)]
def instr_611_defRefs : List (String × String × Nat) :=
  []
def instr_611 : Instr :=
  { code := "ACT-XLIII-2023",
    title := "Pakistan General Cosmetics Act, 2023",
    year := 2023,
    sections := instr_611_sections,
    defs := instr_611_defs,
    internalRefs := instr_611_internalRefs,
    externalRefs := instr_611_externalRefs,
    defRefs := instr_611_defRefs }
theorem instr_611_internal : internalFaults instr_611 = [] := by decide +kernel
theorem instr_611_omitted : omittedRefFaults instr_611 = [] := by decide +kernel
theorem instr_611_external : externalFaults statuteIndex instr_611 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012")] := by decide +kernel
theorem instr_611_defrefs : defRefFaults instr_611 = [] := by decide +kernel

-- ORD-XLIV-1960: Pakistan Girl Guides Association Ordinance, 1960
def instr_612_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_612_defs : List String :=
  []
def instr_612_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3)]
def instr_612_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 819), ("body:3", "The Constitution", 962), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-XXI-1860", 819)]
def instr_612_defRefs : List (String × String × Nat) :=
  []
def instr_612 : Instr :=
  { code := "ORD-XLIV-1960",
    title := "Pakistan Girl Guides Association Ordinance, 1960",
    year := 1960,
    sections := instr_612_sections,
    defs := instr_612_defs,
    internalRefs := instr_612_internalRefs,
    externalRefs := instr_612_externalRefs,
    defRefs := instr_612_defRefs }
theorem instr_612_internal : internalFaults instr_612 = [] := by decide +kernel
theorem instr_612_omitted : omittedRefFaults instr_612 = [] := by decide +kernel
theorem instr_612_external : externalFaults statuteIndex instr_612 = [("body:3", "The Constitution"), ("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_612_defrefs : defRefFaults instr_612 = [] := by decide +kernel

-- ACT-XI-2023: Pakistan Global Institute Act, 2023
def instr_613_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:Chairperson", "def:college", "def:constituent college", "def:Commission", "def:Dean", "def:Department", "def:Faculty", "def:Government", "def:prescribed", "def:Principal", "def:Representation Committee", "def:Review Panel", "def:Schedule", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate", "def:teachers", "def:Institute", "def:Patron"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] }]
def instr_613_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Chairperson", "college", "constituent college", "Commission", "Dean", "Department", "Faculty", "Government", "prescribed", "Principal", "Representation Committee", "Review Panel", "Schedule", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Institute", "Patron"]
def instr_613_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "26", 25), ("body:2", "14", 13), ("body:3", "18", 17), ("body:14", "11", 10), ("body:19", "11", 10), ("body:19", "26", 25), ("body:20", "28", 27), ("body:20", "29", 28), ("body:21", "25", 24), ("body:23", "25", 24), ("body:28", "7", 6), ("body:31", "27", 26), ("body:31", "28", 27)]
def instr_613_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:36", "ACT-XIX-1925", 734)]
def instr_613_defRefs : List (String × String × Nat) :=
  []
def instr_613 : Instr :=
  { code := "ACT-XI-2023",
    title := "Pakistan Global Institute Act, 2023",
    year := 2023,
    sections := instr_613_sections,
    defs := instr_613_defs,
    internalRefs := instr_613_internalRefs,
    externalRefs := instr_613_externalRefs,
    defRefs := instr_613_defRefs }
theorem instr_613_internal : internalFaults instr_613 = [] := by decide +kernel
theorem instr_613_omitted : omittedRefFaults instr_613 = [] := by decide +kernel
theorem instr_613_external : externalFaults statuteIndex instr_613 = [] := by decide +kernel
theorem instr_613_defrefs : defRefFaults instr_613 = [] := by decide +kernel

-- ACT-VIII-2016: Pakistan Halal Authority Act, 2016
def instr_614_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Accredited Halal Certification Body", "def:article", "def:Authority", "def:Board", "def:chairperson", "def:Director General", "def:Government", "def:Halal", "def:Halal Certificate", "def:Halal Certification", "def:Halal logo", "def:Halal Standard", "def:member", "def:National Accreditation Body", "def:National Standards Body", "def:OIC Guidelines", "def:prescribed", "def:process", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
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
   { ctx := "sch1", label := "17", omitted := false, subs := [] }]
def instr_614_defs : List String :=
  ["Accredited Halal Certification Body", "article", "Authority", "Board", "chairperson", "Director General", "Government", "Halal", "Halal Certificate", "Halal Certification", "Halal logo", "Halal Standard", "member", "National Accreditation Body", "National Standards Body", "OIC Guidelines", "prescribed", "process", "regulations", "rules"]
def instr_614_internalRefs : List (String × String × Nat) :=
  [("body:1", "17", 16), ("body:1", "18", 17), ("body:1", "19", 18), ("body:1", "20", 19), ("body:2", "3", 2), ("body:2", "5", 4), ("body:16", "14", 13), ("body:16", "15", 14), ("body:16", "14", 13), ("body:16", "15", 14), ("body:20", "14", 13), ("body:20", "15", 14), ("body:20", "16", 15), ("body:20", "17", 16), ("body:20", "18", 17), ("body:20", "19", 18), ("body:21", "22", 21), ("body:21", "22", 21), ("body:21", "22", 21), ("body:22", "14", 13), ("body:22", "15", 14), ("body:22", "16", 15), ("body:22", "17", 16), ("body:22", "18", 17), ("body:22", "19", 18), ("body:24", "21", 20)]
def instr_614_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-V-1898", 109), ("body:26", "ACT-XLV-1860", 652)]
def instr_614_defRefs : List (String × String × Nat) :=
  []
def instr_614 : Instr :=
  { code := "ACT-VIII-2016",
    title := "Pakistan Halal Authority Act, 2016",
    year := 2016,
    sections := instr_614_sections,
    defs := instr_614_defs,
    internalRefs := instr_614_internalRefs,
    externalRefs := instr_614_externalRefs,
    defRefs := instr_614_defRefs }
theorem instr_614_internal : internalFaults instr_614 = [] := by decide +kernel
theorem instr_614_omitted : omittedRefFaults instr_614 = [] := by decide +kernel
theorem instr_614_external : externalFaults statuteIndex instr_614 = [] := by decide +kernel
theorem instr_614_defrefs : defRefFaults instr_614 = [] := by decide +kernel

-- ACT-LXXXI-1976: Pakistan Hotels and Restaurants Act, 1976
def instr_615_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "scl:(i)", "scl:(ii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:apprentice", "def:Committee", "def:Controller", "def:customer", "def:fair rates", "def:guest", "def:hotel", "def:manager", "def:owner", "def:prescribed", "def:public rooms", "def:restaurant", "def:service", "def:tourist"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(1)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(ii)", "scl:(iii)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_615_defs : List String :=
  ["apprentice", "Committee", "Controller", "customer", "fair rates", "guest", "hotel", "manager", "owner", "prescribed", "public rooms", "restaurant", "service", "tourist"]
def instr_615_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2), ("body:2", "10", 9), ("body:7", "5", 4), ("body:8", "5", 4), ("body:22", "5", 4), ("body:22", "19", 18), ("body:22", "21", 20), ("body:29", "5", 4)]
def instr_615_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 652), ("body:30", "ACT-XXII-1867", 797), ("body:30", "ACT-LXV-1950", 400), ("body:31", "Pakistan Hotels and Restaurants Ordinance, 1976", 962)]
def instr_615_defRefs : List (String × String × Nat) :=
  []
def instr_615 : Instr :=
  { code := "ACT-LXXXI-1976",
    title := "Pakistan Hotels and Restaurants Act, 1976",
    year := 1976,
    sections := instr_615_sections,
    defs := instr_615_defs,
    internalRefs := instr_615_internalRefs,
    externalRefs := instr_615_externalRefs,
    defRefs := instr_615_defRefs }
theorem instr_615_internal : internalFaults instr_615 = [] := by decide +kernel
theorem instr_615_omitted : omittedRefFaults instr_615 = [] := by decide +kernel
theorem instr_615_external : externalFaults statuteIndex instr_615 = [("body:31", "Pakistan Hotels and Restaurants Ordinance, 1976")] := by decide +kernel
theorem instr_615_defrefs : defRefFaults instr_615 = [] := by decide +kernel

-- ORD-LII-1984: Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984
def instr_616_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Corporation", "def:Company", "def:Managed Company", "def:project", "def:subsidiary"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] }]
def instr_616_defs : List String :=
  ["Corporation", "Company", "Managed Company", "project", "subsidiary"]
def instr_616_internalRefs : List (String × String × Nat) :=
  [("body:7", "4", 3)]
def instr_616_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:7", "Development Corporation Ordinance, 1962", 962)]
def instr_616_defRefs : List (String × String × Nat) :=
  []
def instr_616 : Instr :=
  { code := "ORD-LII-1984",
    title := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984",
    year := 1984,
    sections := instr_616_sections,
    defs := instr_616_defs,
    internalRefs := instr_616_internalRefs,
    externalRefs := instr_616_externalRefs,
    defRefs := instr_616_defRefs }
theorem instr_616_internal : internalFaults instr_616 = [] := by decide +kernel
theorem instr_616_omitted : omittedRefFaults instr_616 = [] := by decide +kernel
theorem instr_616_external : externalFaults statuteIndex instr_616 = [("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:7", "Development Corporation Ordinance, 1962")] := by decide +kernel
theorem instr_616_defrefs : defRefFaults instr_616 = [] := by decide +kernel

-- ACT-XXVIII-1974: Pakistan Industrial Development Corporation (Transfer of Projects and Companies) Act, 1974
def instr_617_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "cl:(f)", "def:corporation", "def:managed company", "def:principal Corporation", "def:project", "def:security"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := true, subs := [] }]
def instr_617_defs : List String :=
  ["corporation", "managed company", "principal Corporation", "project", "security"]
def instr_617_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:5", "4", 3), ("body:7", "6", 5), ("body:7", "6", 5), ("body:8", "6", 5), ("body:8", "6", 5)]
def instr_617_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Economic Reforms Order, 1972", 962), ("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962", 962), ("body:4", "Companies Act, 1913", 962)]
def instr_617_defRefs : List (String × String × Nat) :=
  []
def instr_617 : Instr :=
  { code := "ACT-XXVIII-1974",
    title := "Pakistan Industrial Development Corporation (Transfer of Projects and Companies) Act, 1974",
    year := 1974,
    sections := instr_617_sections,
    defs := instr_617_defs,
    internalRefs := instr_617_internalRefs,
    externalRefs := instr_617_externalRefs,
    defRefs := instr_617_defRefs }
theorem instr_617_internal : internalFaults instr_617 = [] := by decide +kernel
theorem instr_617_omitted : omittedRefFaults instr_617 = [] := by decide +kernel
theorem instr_617_external : externalFaults statuteIndex instr_617 = [("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:2", "Economic Reforms Order, 1972"), ("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962"), ("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_617_defrefs : defRefFaults instr_617 = [] := by decide +kernel

-- ACT-LII-2026: Pakistan Infrastructure Development and Assets Management Authority Act, 2026
def instr_618_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(r)", "cl:(s)", "def:assets", "def:Authority", "def:Chairperson", "def:construction", "def:division concerned", "def:Government", "def:infrastructure", "def:local government", "def:local laws", "def:member", "def:person", "def:prescribed", "def:project", "def:private sector participant", "def:public private partnership", "def:regulations", "def:road", "def:rules", "def:works"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)", "cl:(l)", "cl:(li)", "cl:(liii)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "prov", "ss:(11)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] }]
def instr_618_defs : List String :=
  ["assets", "Authority", "Chairperson", "construction", "division concerned", "Government", "infrastructure", "local government", "local laws", "member", "person", "prescribed", "project", "private sector participant", "public private partnership", "regulations", "road", "rules", "works"]
def instr_618_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3)]
def instr_618_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-2019-2", 743), ("body:12", "the Constitution", 962), ("body:13", "the Constitution", 962), ("body:13", "ORD-X-1961", 87), ("body:19", "ACT-V-1898", 109), ("body:19", "ACT-V-1898", 109), ("body:19", "ACT-V-1898", 109), ("body:25", "ACT-I-1894", 409), ("body:35", "ACT-XLV-1860", 652)]
def instr_618_defRefs : List (String × String × Nat) :=
  []
def instr_618 : Instr :=
  { code := "ACT-LII-2026",
    title := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026",
    year := 2026,
    sections := instr_618_sections,
    defs := instr_618_defs,
    internalRefs := instr_618_internalRefs,
    externalRefs := instr_618_externalRefs,
    defRefs := instr_618_defRefs }
theorem instr_618_internal : internalFaults instr_618 = [] := by decide +kernel
theorem instr_618_omitted : omittedRefFaults instr_618 = [] := by decide +kernel
theorem instr_618_external : externalFaults statuteIndex instr_618 = [("body:12", "the Constitution"), ("body:13", "the Constitution")] := by decide +kernel
theorem instr_618_defrefs : defRefFaults instr_618 = [] := by decide +kernel

-- ACT-III-2008: Pakistan Institute for Parliamentary Services Act, 2008
def instr_619_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Board", "def:Constitution", "def:Executive Director", "def:Federal Government", "def:Institute", "def:Member", "def:National Assembly", "def:Parliament", "def:Parliamentarian", "def:Parliamentary functionaries", "def:Prescribed", "def:President", "def:Provincial Assembly", "def:Rules", "def:Senate"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_619_defs : List String :=
  ["Board", "Constitution", "Executive Director", "Federal Government", "Institute", "Member", "National Assembly", "Parliament", "Parliamentarian", "Parliamentary functionaries", "Prescribed", "President", "Provincial Assembly", "Rules", "Senate"]
def instr_619_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:7", "5", 4), ("body:8", "6", 5)]
def instr_619_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:20", "ORD-XLIX-2001", 333), ("body:21", "Industrial Relations Ordinance, 2002", 962)]
def instr_619_defRefs : List (String × String × Nat) :=
  []
def instr_619 : Instr :=
  { code := "ACT-III-2008",
    title := "Pakistan Institute for Parliamentary Services Act, 2008",
    year := 2008,
    sections := instr_619_sections,
    defs := instr_619_defs,
    internalRefs := instr_619_internalRefs,
    externalRefs := instr_619_externalRefs,
    defRefs := instr_619_defRefs }
theorem instr_619_internal : internalFaults instr_619 = [] := by decide +kernel
theorem instr_619_omitted : omittedRefFaults instr_619 = [] := by decide +kernel
theorem instr_619_external : externalFaults statuteIndex instr_619 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:21", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_619_defrefs : defRefFaults instr_619 = [] := by decide +kernel

-- ACT-VIII-2010: Pakistan Institute of Development Economics Act, 2010
def instr_620_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:Commission", "def:Committee", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Institute", "def:Institute Teacher", "def:Patron", "def:prescribed", "def:Registrar", "def:Representation Committees", "def:Review Panel", "def:Senate", "def:Rules", "def:Syndicate", "def:teachers"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] }]
def instr_620_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Commission", "Committee", "Dean", "department", "Director", "Faculty", "Institute", "Institute Teacher", "Patron", "prescribed", "Registrar", "Representation Committees", "Review Panel", "Senate", "Rules", "Syndicate", "teachers"]
def instr_620_internalRefs : List (String × String × Nat) :=
  [("body:2", "22", 21), ("body:2", "16", 15), ("body:2", "24", 23), ("body:2", "25", 24), ("body:2", "24", 23), ("body:2", "9", 8), ("body:9", "18", 17), ("body:12", "12", 11), ("body:17", "24", 23), ("body:18", "26", 25), ("body:18", "27", 26), ("body:20", "24", 23), ("body:24", "17", 16), ("body:24", "20", 19), ("body:24", "22", 21), ("body:27", "6", 5), ("body:40", "17", 16), ("body:40", "17", 16)]
def instr_620_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:6", "ORD-LIII-2002", 311), ("body:21", "ACT-II-1882", 882), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 734)]
def instr_620_defRefs : List (String × String × Nat) :=
  []
def instr_620 : Instr :=
  { code := "ACT-VIII-2010",
    title := "Pakistan Institute of Development Economics Act, 2010",
    year := 2010,
    sections := instr_620_sections,
    defs := instr_620_defs,
    internalRefs := instr_620_internalRefs,
    externalRefs := instr_620_externalRefs,
    defRefs := instr_620_defRefs }
theorem instr_620_internal : internalFaults instr_620 = [] := by decide +kernel
theorem instr_620_omitted : omittedRefFaults instr_620 = [] := by decide +kernel
theorem instr_620_external : externalFaults statuteIndex instr_620 = [("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_620_defrefs : defRefFaults instr_620 = [] := by decide +kernel

-- ORD-X-2000: Pakistan Institute of Engineering and Applied Science Ordinance, 2000
def instr_621_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Board", "def:Chairman", "def:Chancellor", "def:Commission", "def:Institute", "def:prescribed", "def:Pro-Rector", "def:Rector", "def:Rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] }]
def instr_621_defs : List String :=
  ["Board", "Chairman", "Chancellor", "Commission", "Institute", "prescribed", "Pro-Rector", "Rector", "Rules"]
def instr_621_internalRefs : List (String × String × Nat) :=
  [("body:2", "9", 8), ("body:2", "8", 7), ("body:2", "7", 6)]
def instr_621_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-1965", 585), ("body:16", "ORD-X-1961", 87)]
def instr_621_defRefs : List (String × String × Nat) :=
  []
def instr_621 : Instr :=
  { code := "ORD-X-2000",
    title := "Pakistan Institute of Engineering and Applied Science Ordinance, 2000",
    year := 2000,
    sections := instr_621_sections,
    defs := instr_621_defs,
    internalRefs := instr_621_internalRefs,
    externalRefs := instr_621_externalRefs,
    defRefs := instr_621_defRefs }
theorem instr_621_internal : internalFaults instr_621 = [] := by decide +kernel
theorem instr_621_omitted : omittedRefFaults instr_621 = [] := by decide +kernel
theorem instr_621_external : externalFaults statuteIndex instr_621 = [] := by decide +kernel
theorem instr_621_defrefs : defRefFaults instr_621 = [] := by decide +kernel

-- ACT-X-2011: Pakistan Institute of Fashion and Design Act, 2011
def instr_622_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:College", "def:Commission", "def:Dean", "def:Department", "def:Deputy Chairperson", "def:Faculty", "def:Government", "def:Institute", "def:Institute teacher", "def:prescribed", "def:Principal", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate", "def:teachers", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov", "ss:(1)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)"] }]
def instr_622_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "Dean", "Department", "Deputy Chairperson", "Faculty", "Government", "Institute", "Institute teacher", "prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_622_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "3", 2), ("body:2", "23", 22), ("body:2", "8", 7), ("body:2", "11", 10), ("body:3", "15", 14), ("body:8", "18", 17), ("body:16", "23", 22), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "9", 8), ("body:23", "21", 20), ("body:26", "6", 5), ("body:38", "25", 24), ("body:38", "26", 25)]
def instr_622_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882), ("body:33", "ACT-XIX-1925", 734)]
def instr_622_defRefs : List (String × String × Nat) :=
  []
def instr_622 : Instr :=
  { code := "ACT-X-2011",
    title := "Pakistan Institute of Fashion and Design Act, 2011",
    year := 2011,
    sections := instr_622_sections,
    defs := instr_622_defs,
    internalRefs := instr_622_internalRefs,
    externalRefs := instr_622_externalRefs,
    defRefs := instr_622_defRefs }
theorem instr_622_internal : internalFaults instr_622 = [] := by decide +kernel
theorem instr_622_omitted : omittedRefFaults instr_622 = [] := by decide +kernel
theorem instr_622_external : externalFaults statuteIndex instr_622 = [] := by decide +kernel
theorem instr_622_defrefs : defRefFaults instr_622 = [] := by decide +kernel

-- ORD-VII-1980: Pakistan Institute of International Affairs (Administration) Ordinance, 1980
def instr_623_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Administrator", "def:Institute", "def:Managing Committee"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_623_defs : List String :=
  ["Administrator", "Institute", "Managing Committee"]
def instr_623_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:2", "5", 4)]
def instr_623_externalRefs : List (String × String × Nat) :=
  []
def instr_623_defRefs : List (String × String × Nat) :=
  []
def instr_623 : Instr :=
  { code := "ORD-VII-1980",
    title := "Pakistan Institute of International Affairs (Administration) Ordinance, 1980",
    year := 1980,
    sections := instr_623_sections,
    defs := instr_623_defs,
    internalRefs := instr_623_internalRefs,
    externalRefs := instr_623_externalRefs,
    defRefs := instr_623_defRefs }
theorem instr_623_internal : internalFaults instr_623 = [] := by decide +kernel
theorem instr_623_omitted : omittedRefFaults instr_623 = [] := by decide +kernel
theorem instr_623_external : externalFaults statuteIndex instr_623 = [] := by decide +kernel
theorem instr_623_defrefs : defRefFaults instr_623 = [] := by decide +kernel

-- ACT-I-2023: Pakistan Institute of Medical Sciences (PIMS) Act, 2023
def instr_624_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Division concerned", "def:Government", "def:hospital", "def:prescribed", "def:super specialty"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] }]
def instr_624_defs : List String :=
  ["Division concerned", "Government", "hospital", "prescribed", "super specialty"]
def instr_624_internalRefs : List (String × String × Nat) :=
  []
def instr_624_externalRefs : List (String × String × Nat) :=
  [("body:1", "Federal Medical Teaching Institutes Act, 2021", 962), ("body:2", "ACT-LXXI-1973", 102), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:5", "Act and the Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Federal Medical Teaching Institutes Act, 2021", 962), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Pakistan Institute of Medical Sciences Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962)]
def instr_624_defRefs : List (String × String × Nat) :=
  []
def instr_624 : Instr :=
  { code := "ACT-I-2023",
    title := "Pakistan Institute of Medical Sciences (PIMS) Act, 2023",
    year := 2023,
    sections := instr_624_sections,
    defs := instr_624_defs,
    internalRefs := instr_624_internalRefs,
    externalRefs := instr_624_externalRefs,
    defRefs := instr_624_defRefs }
theorem instr_624_internal : internalFaults instr_624 = [] := by decide +kernel
theorem instr_624_omitted : omittedRefFaults instr_624 = [] := by decide +kernel
theorem instr_624_external : externalFaults statuteIndex instr_624 = [("body:1", "Federal Medical Teaching Institutes Act, 2021"), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:5", "Act and the Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Federal Medical Teaching Institutes Act, 2021"), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Pakistan Institute of Medical Sciences Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018")] := by decide +kernel
theorem instr_624_defrefs : defRefFaults instr_624 = [] := by decide +kernel

-- ACT-XXII-2023: Pakistan Institute of Research and Registration of Quality Assurance Act, 2023
def instr_625_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:College", "def:Commission", "def:Company", "def:Dean", "def:Department", "def:Director", "def:Institute Teacher", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:Prescribed", "def:Principal", "def:Professor Emeritus", "def:Registrar", "def:Representation Committees", "def:Review Panel", "def:Schedule", "def:Search Committee", "def:Rules", "def:Syndicate", "def:Teacher", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "ss:(4)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] }]
def instr_625_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Company", "Dean", "Department", "Director", "Institute Teacher", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Principal", "Professor Emeritus", "Registrar", "Representation Committees", "Review Panel", "Schedule", "Search Committee", "Rules", "Syndicate", "Teacher", "Vice-Chancellor"]
def instr_625_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "28", 27), ("body:19", "28", 27), ("body:20", "27", 26), ("body:20", "28", 27), ("body:21", "28", 27), ("body:28", "21", 20), ("body:28", "26", 25), ("body:31", "6", 5), ("body:44", "19", 18)]
def instr_625_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882), ("body:39", "ACT-XIX-1925", 734)]
def instr_625_defRefs : List (String × String × Nat) :=
  []
def instr_625 : Instr :=
  { code := "ACT-XXII-2023",
    title := "Pakistan Institute of Research and Registration of Quality Assurance Act, 2023",
    year := 2023,
    sections := instr_625_sections,
    defs := instr_625_defs,
    internalRefs := instr_625_internalRefs,
    externalRefs := instr_625_externalRefs,
    defRefs := instr_625_defRefs }
theorem instr_625_internal : internalFaults instr_625 = [] := by decide +kernel
theorem instr_625_omitted : omittedRefFaults instr_625 = [] := by decide +kernel
theorem instr_625_external : externalFaults statuteIndex instr_625 = [] := by decide +kernel
theorem instr_625_defrefs : defRefFaults instr_625 = [] := by decide +kernel

-- ORD-XXXVI-2000: Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000
def instr_626_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Company", "def:Corporation", "def:effective date", "def:shareholder"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_626_defs : List String :=
  ["Company", "Corporation", "effective date", "shareholder"]
def instr_626_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_626_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Pakistan Insurance Corporation Act, 1952", 962), ("body:3", "Pakistan Insurance Corporation Act, 1952", 962), ("body:3", "Insurance Ordinance, 2000", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:7", "Pakistan Insurance Corporation Act, 1952", 962)]
def instr_626_defRefs : List (String × String × Nat) :=
  []
def instr_626 : Instr :=
  { code := "ORD-XXXVI-2000",
    title := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000",
    year := 2000,
    sections := instr_626_sections,
    defs := instr_626_defs,
    internalRefs := instr_626_internalRefs,
    externalRefs := instr_626_externalRefs,
    defRefs := instr_626_defRefs }
theorem instr_626_internal : internalFaults instr_626 = [] := by decide +kernel
theorem instr_626_omitted : omittedRefFaults instr_626 = [] := by decide +kernel
theorem instr_626_external : externalFaults statuteIndex instr_626 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Pakistan Insurance Corporation Act, 1952"), ("body:3", "Pakistan Insurance Corporation Act, 1952"), ("body:3", "Insurance Ordinance, 2000"), ("body:3", "Companies Ordinance, 1984"), ("body:7", "Pakistan Insurance Corporation Act, 1952")] := by decide +kernel
theorem instr_626_defrefs : defRefFaults instr_626 = [] := by decide +kernel

-- ACT-II-2008: Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order (Repeal) Act, 2008
def instr_627_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] }]
def instr_627_defs : List String :=
  []
def instr_627_internalRefs : List (String × String × Nat) :=
  []
def instr_627_externalRefs : List (String × String × Nat) :=
  [("body:2", "Repeal of the Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order, 2001", 962), ("body:2", "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order 2001", 962), ("body:2", "ACT-X-1897", 287)]
def instr_627_defRefs : List (String × String × Nat) :=
  []
def instr_627 : Instr :=
  { code := "ACT-II-2008",
    title := "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order (Repeal) Act, 2008",
    year := 2008,
    sections := instr_627_sections,
    defs := instr_627_defs,
    internalRefs := instr_627_internalRefs,
    externalRefs := instr_627_externalRefs,
    defRefs := instr_627_defRefs }
theorem instr_627_internal : internalFaults instr_627 = [] := by decide +kernel
theorem instr_627_omitted : omittedRefFaults instr_627 = [] := by decide +kernel
theorem instr_627_external : externalFaults statuteIndex instr_627 = [("body:2", "Repeal of the Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order, 2001"), ("body:2", "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order 2001")] := by decide +kernel
theorem instr_627_defrefs : defRefFaults instr_627 = [] := by decide +kernel

-- ACT-XXXVIII-2026: Pakistan International Airlines Corporation (Conversion) (Repeal) Act, 2026
def instr_628_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_628_defs : List String :=
  []
def instr_628_internalRefs : List (String × String × Nat) :=
  []
def instr_628_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016", 962), ("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016", 962), ("body:2", "ACT-X-1897", 287)]
def instr_628_defRefs : List (String × String × Nat) :=
  []
def instr_628 : Instr :=
  { code := "ACT-XXXVIII-2026",
    title := "Pakistan International Airlines Corporation (Conversion) (Repeal) Act, 2026",
    year := 2026,
    sections := instr_628_sections,
    defs := instr_628_defs,
    internalRefs := instr_628_internalRefs,
    externalRefs := instr_628_externalRefs,
    defRefs := instr_628_defRefs }
theorem instr_628_internal : internalFaults instr_628 = [] := by decide +kernel
theorem instr_628_omitted : omittedRefFaults instr_628 = [] := by decide +kernel
theorem instr_628_external : externalFaults statuteIndex instr_628 = [("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016"), ("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016")] := by decide +kernel
theorem instr_628_defrefs : defRefFaults instr_628 = [] := by decide +kernel

-- ORD-III-2026: Pakistan International Airlines Corporation (Conversion) (Repeal) Ordinance, 2026
def instr_629_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_629_defs : List String :=
  []
def instr_629_internalRefs : List (String × String × Nat) :=
  []
def instr_629_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016", 962), ("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016", 962), ("body:2", "ACT-X-1897", 287)]
def instr_629_defRefs : List (String × String × Nat) :=
  []
def instr_629 : Instr :=
  { code := "ORD-III-2026",
    title := "Pakistan International Airlines Corporation (Conversion) (Repeal) Ordinance, 2026",
    year := 2026,
    sections := instr_629_sections,
    defs := instr_629_defs,
    internalRefs := instr_629_internalRefs,
    externalRefs := instr_629_externalRefs,
    defRefs := instr_629_defRefs }
theorem instr_629_internal : internalFaults instr_629 = [] := by decide +kernel
theorem instr_629_omitted : omittedRefFaults instr_629 = [] := by decide +kernel
theorem instr_629_external : externalFaults statuteIndex instr_629 = [("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016"), ("body:2", "Pakistan International Airlines Corporation (Conversion) Act, 2016")] := by decide +kernel
theorem instr_629_defrefs : defRefFaults instr_629 = [] := by decide +kernel

-- ACT-XV-2016: Pakistan International Airlines Corporation - PIA (Conversion) Act, 2016
def instr_630_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:arrangement", "def:assets", "def:Company", "def:Companies Ordinance", "def:Company request", "def:commencing date", "def:Corporation", "def:liabilities", "def:order", "def:PIAC Act", "def:proceedings", "def:relevant entity", "def:specified assets", "def:undertakings", "def:validity period"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "scl:(iii)", "scl:(iv)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] }]
def instr_630_defs : List String :=
  ["arrangement", "assets", "Company", "Companies Ordinance", "Company request", "commencing date", "Corporation", "liabilities", "order", "PIAC Act", "proceedings", "relevant entity", "specified assets", "undertakings", "validity period"]
def instr_630_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "4", 3), ("body:2", "4", 3)]
def instr_630_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Pakistan International Airlines Corporation Act, 1956", 962), ("body:4", "ORD-XXII-2002", 751), ("body:8", "ORD-XLIX-2001", 333)]
def instr_630_defRefs : List (String × String × Nat) :=
  []
def instr_630 : Instr :=
  { code := "ACT-XV-2016",
    title := "Pakistan International Airlines Corporation - PIA (Conversion) Act, 2016",
    year := 2016,
    sections := instr_630_sections,
    defs := instr_630_defs,
    internalRefs := instr_630_internalRefs,
    externalRefs := instr_630_externalRefs,
    defRefs := instr_630_defRefs }
theorem instr_630_internal : internalFaults instr_630 = [] := by decide +kernel
theorem instr_630_omitted : omittedRefFaults instr_630 = [] := by decide +kernel
theorem instr_630_external : externalFaults statuteIndex instr_630 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Pakistan International Airlines Corporation Act, 1956")] := by decide +kernel
theorem instr_630_defrefs : defRefFaults instr_630 = [] := by decide +kernel

-- ACT-XXXVI-1953: Pakistan Junior Cadet Corps Act, 1953
def instr_631_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:cadet", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "prov", "scl:(ii)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_631_defs : List String :=
  ["cadet", "prescribed"]
def instr_631_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:3", "4", 3), ("body:5", "4", 3), ("body:6", "4", 3), ("body:8", "7", 6), ("body:9", "7", 6), ("body:10", "4", 3), ("body:12", "4", 3)]
def instr_631_externalRefs : List (String × String × Nat) :=
  [("body:6", "Government of India Act, 1935", 962), ("body:6", "the Constitution", 962), ("body:8", "ACT-XXXIX-1952", 584)]
def instr_631_defRefs : List (String × String × Nat) :=
  []
def instr_631 : Instr :=
  { code := "ACT-XXXVI-1953",
    title := "Pakistan Junior Cadet Corps Act, 1953",
    year := 1953,
    sections := instr_631_sections,
    defs := instr_631_defs,
    internalRefs := instr_631_internalRefs,
    externalRefs := instr_631_externalRefs,
    defRefs := instr_631_defRefs }
theorem instr_631_internal : internalFaults instr_631 = [] := by decide +kernel
theorem instr_631_omitted : omittedRefFaults instr_631 = [] := by decide +kernel
theorem instr_631_external : externalFaults statuteIndex instr_631 = [("body:6", "Government of India Act, 1935"), ("body:6", "the Constitution")] := by decide +kernel
theorem instr_631_defrefs : defRefFaults instr_631 = [] := by decide +kernel

-- ACT-XXV-2025: Pakistan Land Port Authority Act, 2025
def instr_632_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "def:Administrative Division", "def:Adjudication Board", "def:Authority", "def:border control", "def:border crossing point", "def:Controller", "def:goods", "def:Governing Council", "def:Government Agencies", "def:infrastructure", "def:land", "def:land port", "def:land customs station", "def:land port operations", "def:land port operator", "def:Managing Director", "def:Member", "def:Management Board", "def:Person", "def:prescribed", "def:President", "def:Regulations", "def:Rules", "def:Secretary", "def:Service Provider"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "ss:(4)", "cl:(e)", "cl:(f)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] }]
def instr_632_defs : List String :=
  ["Administrative Division", "Adjudication Board", "Authority", "border control", "border crossing point", "Controller", "goods", "Governing Council", "Government Agencies", "infrastructure", "land", "land port", "land customs station", "land port operations", "land port operator", "Managing Director", "Member", "Management Board", "Person", "prescribed", "President", "Regulations", "Rules", "Secretary", "Service Provider"]
def instr_632_internalRefs : List (String × String × Nat) :=
  [("body:2", "38", 38), ("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "18", 17), ("body:2", "10", 9), ("body:2", "20", 19), ("body:19", "3", 2), ("body:24", "23", 23), ("body:30", "29", 29), ("body:31", "32", 32)]
def instr_632_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-IV-1969", 150), ("body:13", "ACT-XLV-1860", 652), ("body:18", "ACT-IV-1969", 150), ("body:23", "ACT-IV-1969", 150), ("body:23", "ACT-VIII-2017", 750), ("body:23", "ORD-XXII-2002", 751), ("body:26", "ACT-V-1898", 109), ("body:38", "ACT-V-1908", 108), ("body:42", "ACT-I-1894", 409), ("body:46", "Industrial Relations Ordinance, 1969", 962), ("body:46", "ACT-X-2012", 338)]
def instr_632_defRefs : List (String × String × Nat) :=
  []
def instr_632 : Instr :=
  { code := "ACT-XXV-2025",
    title := "Pakistan Land Port Authority Act, 2025",
    year := 2025,
    sections := instr_632_sections,
    defs := instr_632_defs,
    internalRefs := instr_632_internalRefs,
    externalRefs := instr_632_externalRefs,
    defRefs := instr_632_defRefs }
theorem instr_632_internal : internalFaults instr_632 = [] := by decide +kernel
theorem instr_632_omitted : omittedRefFaults instr_632 = [] := by decide +kernel
theorem instr_632_external : externalFaults statuteIndex instr_632 = [("body:46", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_632_defrefs : defRefFaults instr_632 = [] := by decide +kernel

-- ORD-XL-2001: Pakistan Madrasah Education (Establishment and Affiliation of Model Dini Madaris) Board Ordinance, 2001
def instr_633_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Academic council", "def:affiliated dini madaris", "def:Board", "def:Controlling Authority", "def:Dini Madaris", "def:Federal Government", "def:general education system", "def:member", "def:Model Madrassah or Model Darul-Uloom", "def:Nazim or Sadr", "def:prescribed", "def:qualifications", "def:regulations", "def:rules", "def:students", "def:syllabii"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_633_defs : List String :=
  ["Academic council", "affiliated dini madaris", "Board", "Controlling Authority", "Dini Madaris", "Federal Government", "general education system", "member", "Model Madrassah or Model Darul-Uloom", "Nazim or Sadr", "prescribed", "qualifications", "regulations", "rules", "students", "syllabii"]
def instr_633_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:2", "3", 2), ("body:11", "12", 11)]
def instr_633_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 652), ("body:18", "ORD-X-1961", 87)]
def instr_633_defRefs : List (String × String × Nat) :=
  []
def instr_633 : Instr :=
  { code := "ORD-XL-2001",
    title := "Pakistan Madrasah Education (Establishment and Affiliation of Model Dini Madaris) Board Ordinance, 2001",
    year := 2001,
    sections := instr_633_sections,
    defs := instr_633_defs,
    internalRefs := instr_633_internalRefs,
    externalRefs := instr_633_externalRefs,
    defRefs := instr_633_defRefs }
theorem instr_633_internal : internalFaults instr_633 = [] := by decide +kernel
theorem instr_633_omitted : omittedRefFaults instr_633 = [] := by decide +kernel
theorem instr_633_external : externalFaults statuteIndex instr_633 = [] := by decide +kernel
theorem instr_633_defrefs : defRefFaults instr_633 = [] := by decide +kernel

-- ORD-XXII-1980: Pakistan Maritime Shipping (Transfer of Managed Establishments) Ordinance, 1980
def instr_634_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "def:rule", "def:financial institutions", "def:Act"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "cl:(c)", "expl", "scl:(iii)", "ss:(3)"] }]
def instr_634_defs : List String :=
  ["rule", "financial institutions", "Act"]
def instr_634_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:6", "5", 4), ("body:6", "4", 3), ("body:7", "6", 5), ("body:8", "6", 5), ("body:9", "6", 5), ("body:10", "6", 5), ("sch1:3", "4", 3), ("sch1:3", "4", 3)]
def instr_634_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974", 962), ("body:5", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("sch1:1", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974", 962)]
def instr_634_defRefs : List (String × String × Nat) :=
  []
def instr_634 : Instr :=
  { code := "ORD-XXII-1980",
    title := "Pakistan Maritime Shipping (Transfer of Managed Establishments) Ordinance, 1980",
    year := 1980,
    sections := instr_634_sections,
    defs := instr_634_defs,
    internalRefs := instr_634_internalRefs,
    externalRefs := instr_634_externalRefs,
    defRefs := instr_634_defRefs }
theorem instr_634_internal : internalFaults instr_634 = [] := by decide +kernel
theorem instr_634_omitted : omittedRefFaults instr_634 = [] := by decide +kernel
theorem instr_634_external : externalFaults statuteIndex instr_634 = [("body:2", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974"), ("body:5", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("sch1:1", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974")] := by decide +kernel
theorem instr_634_defrefs : defRefFaults instr_634 = [] := by decide +kernel

-- ACT-XVIII-2023: Pakistan Maritime Zones Act, 2023
def instr_635_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "def:baseline", "def:convention", "def:Federal government", "def:maritime zones", "def:NM", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(3)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "15", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_635_defs : List String :=
  ["baseline", "convention", "Federal government", "maritime zones", "NM", "prescribed"]
def instr_635_internalRefs : List (String × String × Nat) :=
  [("body:8", "9", 8), ("body:9", "3", 2), ("body:12", "3", 2), ("body:12", "11", 10), ("body:17", "14", 13), ("body:17", "15", 14), ("body:17", "27", 26), ("body:17", "27", 26), ("body:18", "14", 13), ("body:18", "15", 14), ("body:22", "27", 26), ("body:25", "23", 22), ("body:26", "23", 22), ("body:30", "27", 26), ("body:31", "27", 26)]
def instr_635_externalRefs : List (String × String × Nat) :=
  [("body:22", "Pakistan Maritime Sectirity Agency Act, 1994", 962), ("body:23", "ACT-V-1898", 109), ("body:25", "ACT-V-1898", 109), ("body:34", "Territorial Waters and Maritime Zones Act, 1976", 962)]
def instr_635_defRefs : List (String × String × Nat) :=
  []
def instr_635 : Instr :=
  { code := "ACT-XVIII-2023",
    title := "Pakistan Maritime Zones Act, 2023",
    year := 2023,
    sections := instr_635_sections,
    defs := instr_635_defs,
    internalRefs := instr_635_internalRefs,
    externalRefs := instr_635_externalRefs,
    defRefs := instr_635_defRefs }
theorem instr_635_internal : internalFaults instr_635 = [] := by decide +kernel
theorem instr_635_omitted : omittedRefFaults instr_635 = [] := by decide +kernel
theorem instr_635_external : externalFaults statuteIndex instr_635 = [("body:22", "Pakistan Maritime Sectirity Agency Act, 1994"), ("body:34", "Territorial Waters and Maritime Zones Act, 1976")] := by decide +kernel
theorem instr_635_defrefs : defRefFaults instr_635 = [] := by decide +kernel

-- ACT-IV-2023: Pakistan Medical and Dental Council Act, 2022
def instr_636_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "def:approved hospital or institution", "def:council", "def:continuous professional development", "def:committee", "def:continuous professional development opportunity provider", "def:dental institution", "def:division concerned", "def:full registration", "def:house job or foundation year or internship", "def:medical institution", "def:medicine", "def:MDCAT", "def:NEB", "def:NRE", "def:Pakistan university", "def:President", "def:provisional registration", "def:prescribed", "def:recognized medical qualification", "def:recognized dental qualification", "def:recognized additional medical or dental qualification", "def:register", "def:registered medical practitioner", "def:registered dental practitioner", "def:regulations and rules", "def:registerable qualifications", "def:specialists boards"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(3)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(l)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] }]
def instr_636_defs : List String :=
  ["approved hospital or institution", "council", "continuous professional development", "committee", "continuous professional development opportunity provider", "dental institution", "division concerned", "full registration", "house job or foundation year or internship", "medical institution", "medicine", "MDCAT", "NEB", "NRE", "Pakistan university", "President", "provisional registration", "prescribed", "recognized medical qualification", "recognized dental qualification", "recognized additional medical or dental qualification", "register", "registered medical practitioner", "registered dental practitioner", "regulations and rules", "registerable qualifications", "specialists boards"]
def instr_636_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:2", "19", 18), ("body:2", "18", 17), ("body:2", "36", 35), ("body:2", "37", 36), ("body:2", "36", 35), ("body:2", "37", 36), ("body:3", "5", 4), ("body:5", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:6", "3", 2), ("body:11", "10", 9), ("body:11", "10", 9), ("body:11", "10", 9), ("body:26", "24", 23), ("body:26", "30", 29), ("body:35", "21", 20), ("body:35", "22", 21), ("body:35", "25", 24), ("body:35", "26", 25), ("body:35", "29", 28), ("body:35", "33", 32), ("body:38", "36", 35), ("body:38", "37", 36), ("body:47", "44", 43), ("body:47", "9", 8), ("body:48", "21", 20)]
def instr_636_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-XIX-2017", 113), ("body:35", "ACT-XIX-2017", 113), ("body:35", "ACT-XXI-1860", 819), ("body:35", "ACT-II-1912", 105), ("body:38", "PO-X-1984", 755), ("body:41", "ACT-XXXIV-2020", 457), ("body:41", "ACT-V-1898", 109), ("body:41", "ACT-XXXIV-2020", 457), ("body:44", "ACT-V-1908", 108), ("body:45", "ACT-XLV-1860", 652), ("body:49", "ACT-V-1908", 108), ("body:51", "ACT-X-1897", 287), ("body:51", "ACT-XXXIII-2020", 636), ("body:51", "Pakistan Medical and Dental Council Ordinance, 1962", 962)]
def instr_636_defRefs : List (String × String × Nat) :=
  []
def instr_636 : Instr :=
  { code := "ACT-IV-2023",
    title := "Pakistan Medical and Dental Council Act, 2022",
    year := 2022,
    sections := instr_636_sections,
    defs := instr_636_defs,
    internalRefs := instr_636_internalRefs,
    externalRefs := instr_636_externalRefs,
    defRefs := instr_636_defRefs }
theorem instr_636_internal : internalFaults instr_636 = [] := by decide +kernel
theorem instr_636_omitted : omittedRefFaults instr_636 = [] := by decide +kernel
theorem instr_636_external : externalFaults statuteIndex instr_636 = [("body:51", "Pakistan Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_636_defrefs : defRefFaults instr_636 = [] := by decide +kernel

-- ACT-XXXIII-2020: Pakistan Medical Commission Act, 2020
def instr_637_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "ss:(2)", "def:Authority", "def:Board", "def:Chairman", "def:Commission", "def:Commission of inquiry", "def:Council", "def:disciplinary committee", "def:Division", "def:full licence", "def:Higher Education Commission", "def:medical and dental institution", "def:MDCAT", "def:NEB", "def:NLE", "def:President", "def:provisional licence", "def:regulations", "def:rules", "def:temporary licence", "def:Tribunal", "def:Vice-President"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(3)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(h)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "prov", "ss:(13)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_637_defs : List String :=
  ["Authority", "Board", "Chairman", "Commission", "Commission of inquiry", "Council", "disciplinary committee", "Division", "full licence", "Higher Education Commission", "medical and dental institution", "MDCAT", "NEB", "NLE", "President", "provisional licence", "regulations", "rules", "temporary licence", "Tribunal", "Vice-President"]
def instr_637_internalRefs : List (String × String × Nat) :=
  [("body:2", "10", 9), ("body:2", "3", 2), ("body:2", "42", 41), ("body:2", "20", 19), ("body:3", "15", 14), ("body:6", "4", 3), ("body:11", "10", 9), ("body:11", "10", 9), ("body:11", "10", 9), ("body:27", "20", 19), ("body:29", "28", 27), ("body:31", "23", 22), ("body:31", "25", 24), ("body:31", "26", 25), ("body:31", "28", 27), ("body:32", "34", 33), ("body:41", "42", 41), ("body:49", "8", 7)]
def instr_637_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:2", "ACT-XXXIV-2020", 457), ("body:19", "ACT-XIX-2017", 113), ("body:32", "ACT-V-1908", 108), ("body:33", "Qanun-e-Shahdat Order, 1984", 962), ("body:35", "ACT-XIX-2017", 113), ("body:35", "ACT-XXI-1860", 819), ("body:35", "ACT-VII-1925", 811), ("body:35", "ACT-II-1882", 882), ("body:42", "ACT-V-1908", 108), ("body:44", "ACT-XLV-1860", 652), ("body:46", "ACT-X-2012", 338), ("body:48", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:50", "ACT-X-1897", 287), ("body:50", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:50", "Ordinance and the Pakistan Medical and Dental Council Ordinance, 2019", 962), ("body:50", "Pakistan Medical Commission Ordinance 2019", 962), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019", 962), ("body:50", "Pakistan Medical Commission Ordinance, 2019", 962)]
def instr_637_defRefs : List (String × String × Nat) :=
  []
def instr_637 : Instr :=
  { code := "ACT-XXXIII-2020",
    title := "Pakistan Medical Commission Act, 2020",
    year := 2020,
    sections := instr_637_sections,
    defs := instr_637_defs,
    internalRefs := instr_637_internalRefs,
    externalRefs := instr_637_externalRefs,
    defRefs := instr_637_defRefs }
theorem instr_637_internal : internalFaults instr_637 = [] := by decide +kernel
theorem instr_637_omitted : omittedRefFaults instr_637 = [] := by decide +kernel
theorem instr_637_external : externalFaults statuteIndex instr_637 = [("body:33", "Qanun-e-Shahdat Order, 1984"), ("body:48", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:50", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:50", "Ordinance and the Pakistan Medical and Dental Council Ordinance, 2019"), ("body:50", "Pakistan Medical Commission Ordinance 2019"), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019"), ("body:50", "Pakistan Medical Commission Ordinance, 2019")] := by decide +kernel
theorem instr_637_defrefs : defRefFaults instr_637 = [] := by decide +kernel

end PkLaw.Gen
