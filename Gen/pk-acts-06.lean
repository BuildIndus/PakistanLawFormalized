-- shard-weight: 89577 heavy=false
-- Generated shard pk-acts-06 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXXIII-2017, ACT-IX-1910, ORD-XXVIII-1965, ORD-LI-2002, ACT-VI-1879, ORD-XVIII-1979, ACT-I-1974, ACT-XIV-1976, ORD-XXII-1962, ACT-XXIV-1938, ACT-XIX-1951, ACT-V-1991, ORD-I-1943, ORD-I-1969, ORD-XXXIV-1977, ACT-X-1991, ACT-XII-2020, ACT-XLIX-2026, ACT-XXI-2016, ORD-X-1948, ACT-LXXIX-1976, ACT-XXVIII-2024, ACT-XXVI-2018, ORD-XXXV-2000, PO-I-1983, PK-UNDATED-ESTACODE, ACT-XIV-1975, ACT-XIII-1975, ORD-XI-1983, ACT-XII-1966, ACT-XVI-1863, ACT-VIII-1967, ACT-XXXII-1975, ORD-IX-1979, ORD-XLVI-1981, ACT-VI-1908, ACT-IV-1884, ACT-V-2004, ACT-VI-1999, ORD-IV-1980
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

-- ACT-XXXIII-2017: Elections Act, 2017
def instr_198_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(ia)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "prov", "cl:(c)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "def:aalim'", "def:accredited", "def:applicable local government law", "def:Article", "def:Assembly", "def:asset", "def:bye-election", "def:candidate", "def:Code", "def:Commission", "def:Commissioner", "def:constituency", "def:Constitution", "def:contesting candidate", "def:election agent", "def:election expenses", "def:electoral area", "def:election observer", "def:election official", "def:Election Programme", "def:electoral roll", "def:Form", "def:Government", "def:government dues and utility expenses", "def:loan", "def:local government", "def:Member", "def:National Database and Registration Authority", "def:political party", "def:population", "def:prescribed", "def:Presiding Officer", "def:provisional", "def:Registration Officer", "def:returned candidate", "def:Revising Authority", "def:Rules", "def:section", "def:tax", "def:technocrat", "def:validly nominated candidate", "def:voter"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "48A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "ss:(8)", "ss:(9)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "72B", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "cl:(g)", "cl:(h)", "cl:(j)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "prov", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(8)"] },
   { ctx := "body", label := "104A", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "146", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "148", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "156", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "157", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "160", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "167", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "expl"] },
   { ctx := "body", label := "169", omitted := false, subs := [] },
   { ctx := "body", label := "170", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "171", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "173", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "expl"] },
   { ctx := "body", label := "176", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)"] },
   { ctx := "body", label := "177", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)"] },
   { ctx := "body", label := "178", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := [] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "185", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "186", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "187", omitted := false, subs := [] },
   { ctx := "body", label := "188", omitted := false, subs := [] },
   { ctx := "body", label := "189", omitted := false, subs := [] },
   { ctx := "body", label := "190", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "190A", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "192", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "193", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "194", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "195", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "196", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "197", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "198", omitted := false, subs := [] },
   { ctx := "body", label := "199", omitted := false, subs := [] },
   { ctx := "body", label := "200", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "201", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "202", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "203", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "204", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "205", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "206", omitted := false, subs := [] },
   { ctx := "body", label := "207", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "208", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "209", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "210", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "211", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "212", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "213", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "214", omitted := false, subs := [] },
   { ctx := "body", label := "215", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "216", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "217", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl"] },
   { ctx := "body", label := "218", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "219", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "220", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "221", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "222", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "223", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "224", omitted := false, subs := [] },
   { ctx := "body", label := "225", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "226", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "227", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "228", omitted := false, subs := [] },
   { ctx := "body", label := "229", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "230", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "231", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "232", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "233", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "234", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "235", omitted := false, subs := [] },
   { ctx := "body", label := "236", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "237", omitted := false, subs := [] },
   { ctx := "body", label := "238", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "239", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "240", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "241", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["cl:(date)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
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
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "scl:(iii)", "cl:(d)", "cl:(e)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "scl:(ix)"] },
   { ctx := "sch3", label := "partA", omitted := false, subs := [] },
   { ctx := "sch3", label := "partA/a", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch3", label := "partB", omitted := false, subs := [] },
   { ctx := "sch3", label := "partB/a", omitted := false, subs := ["cl:(b)"] },
   { ctx := "sch3", label := "partC", omitted := false, subs := [] },
   { ctx := "sch4", label := "partY", omitted := false, subs := ["scl:(iii)", "scl:(iv)"] }]
def instr_198_defs : List String :=
  ["aalim'", "accredited", "applicable local government law", "Article", "Assembly", "asset", "bye-election", "candidate", "Code", "Commission", "Commissioner", "constituency", "Constitution", "contesting candidate", "election agent", "election expenses", "electoral area", "election observer", "election official", "Election Programme", "electoral roll", "Form", "Government", "government dues and utility expenses", "loan", "local government", "Member", "National Database and Registration Authority", "political party", "population", "prescribed", "Presiding Officer", "provisional", "Registration Officer", "returned candidate", "Revising Authority", "Rules", "section", "tax", "technocrat", "validly nominated candidate", "voter"]
def instr_198_internalRefs : List (String × String × Nat) :=
  [("body:2", "61", 61), ("body:2", "111", 113), ("body:3", "6", 5), ("body:6", "3", 2), ("body:9", "98", 99), ("body:13", "90", 91), ("body:13", "90", 91), ("body:13", "90", 91), ("body:14", "16", 15), ("body:22", "21", 20), ("body:26", "27", 26), ("body:28", "26", 25), ("body:30", "28", 27), ("body:31", "35", 34), ("body:31", "37", 36), ("body:32", "30", 29), ("body:32", "34", 33), ("body:33", "30", 29), ("body:34", "33", 32), ("body:35", "34", 33), ("body:36", "24", 23), ("body:36", "35", 34), ("body:37", "39", 38), ("body:39", "38", 37), ("body:39", "38", 37), ("body:40", "39", 38), ("body:41", "79", 80), ("body:44", "34", 33), ("body:44", "37", 36), ("body:44", "40", 39), ("body:44", "43", 42), ("body:48", "47", 46), ("body:52", "50", 50), ("body:52", "51", 51), ("body:55", "54", 54), ("body:55", "188", 190), ("body:55", "184", 186), ("body:62", "60", 60), ("body:62", "60", 60), ("body:62", "60", 60), ("body:62", "61", 61), ("body:68", "67", 67), ("body:72", "65", 65), ("body:72B", "72A", 273), ("body:72B", "72A", 273), ("body:73", "61", 61), ("body:75", "65", 65), ("body:75", "72", 72), ("body:75", "63", 63), ("body:80", "71", 71), ("body:81", "93", 94), ("body:81", "94", 95), ("body:81", "103", 104), ("body:85", "84", 85), ("body:86", "90", 91), ("body:88", "70", 70), ("body:90", "54", 54), ("body:93", "27", 26), ("body:95", "90", 91), ("body:98", "134", 136), ("body:100", "99", 100), ("body:102", "57", 57), ("body:104", "62", 62), ("body:112", "110", 112), ("body:112", "110", 112), ("body:112", "111", 113), ("body:116", "111", 113), ("body:118", "115", 117), ("body:123", "134", 136), ("body:128", "107", 109), ("body:132", "95", 96), ("body:133", "132", 134), ("body:135", "134", 136), ("body:136", "132", 134), ("body:136", "134", 136), ("body:138", "137", 139), ("body:139", "143", 145), ("body:142", "140", 142), ("body:145", "142", 144), ("body:145", "143", 145), ("body:145", "144", 146), ("body:146", "145", 147), ("body:153", "142", 144), ("body:154", "155", 157), ("body:158", "184", 186), ("body:158", "188", 190), ("body:158", "55", 55), ("body:160", "154", 156), ("body:165", "157", 159), ("body:166", "154", 156), ("body:167", "132", 134), ("body:172", "55", 55), ("body:175", "180", 182), ("body:175", "181", 183), ("body:175", "182", 184), ("body:175", "134", 136), ("body:184", "186", 188), ("body:188", "184", 186), ("body:188", "186", 188), ("body:188", "187", 189), ("body:190", "193", 196), ("body:191", "188", 190), ("body:191", "189", 191), ("body:191", "195", 198), ("body:193", "174", 176), ("body:194", "177", 179), ("body:194", "176", 178), ("body:202", "201", 204), ("body:202", "209", 212), ("body:202", "210", 213), ("body:213", "212", 215), ("body:213", "212", 215), ("body:215", "202", 205), ("body:215", "206", 209), ("body:215", "209", 212), ("body:215", "210", 213), ("body:215", "202", 205), ("body:215", "206", 209), ("body:215", "209", 212), ("body:215", "210", 213), ("body:215", "209", 212), ("body:215", "210", 213), ("body:215", "209", 212), ("body:215", "210", 213), ("body:218", "208", 211), ("body:218", "209", 212), ("body:218", "210", 213)]
def instr_198_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Electoral Rolls Act 1974", 962), ("body:2", "ORD-VIII-2000", 502), ("body:10", "ORD-V-2003", 121), ("body:17", "the Constitution", 962), ("body:25", "ORD-VIII-2000", 502), ("body:25", "ORD-VIII-2000", 502), ("body:37", "ORD-VIII-2000", 502), ("body:48A", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:57", "the Constitution", 962), ("body:58", "the Constitution", 962), ("body:60", "ORD-XIX-1961", 557), ("body:60", "ACT-X-1873", 558), ("body:65", "ORD-XIX-1961", 557), ("body:65", "ACT-X-1873", 558), ("body:72", "ORD-XIX-1961", 557), ("body:72", "ACT-X-1873", 558), ("body:72B", "Elections (Amendment) Ordinance, 2021", 962), ("body:72B", "the Constitution", 962), ("body:94", "ACT-II-1951", 591), ("body:94", "ORD-VIII-2000", 502), ("body:115", "ORD-XIX-1961", 557), ("body:115", "ACT-X-1873", 558), ("body:126", "ACT-V-1908", 108), ("body:141", "ACT-V-1908", 108), ("body:144", "ACT-V-1908", 108), ("body:148", "ACT-V-1908", 108), ("body:148", "PO-X-1984", 755), ("body:148", "ACT-XLV-1860", 652), ("body:192", "ACT-XLV-1860", 652), ("body:196", "ACT-XLV-1860", 652), ("body:196", "ACT-XLV-1860", 652), ("body:200", "the Constitution", 962), ("body:230", "ACT-VIII-2017", 750), ("body:230", "ACT-XXX-2022", 350), ("body:230", "ORD-LII-2000", 721), ("body:231", "ACT-VII-2023", 836), ("body:231", "ACT-XIX-2017", 113), ("body:232", "the Constitution", 962), ("body:232", "the Constitution", 962), ("body:232", "the Constitution", 962), ("body:241", "Electoral Rolls Act, 1974", 962), ("body:241", "ACT-XXXIV-1974", 166), ("body:241", "Senate (Election) Act, 1975", 962), ("body:241", "Representation of the People Act, 1976", 962), ("body:241", "Election Commission Order, 2002", 962), ("body:241", "Conduct of General Elections Order, 2002", 962), ("body:241", "Political Parties Order, 2002", 962), ("body:241", "Allocation of Symbols Order, 2002", 962), ("sch1:1", "the Constitution", 962), ("sch1:1", "the Constitution", 962)]
def instr_198_defRefs : List (String × String × Nat) :=
  []
def instr_198 : Instr :=
  { code := "ACT-XXXIII-2017",
    title := "Elections Act, 2017",
    year := 2017,
    sections := instr_198_sections,
    defs := instr_198_defs,
    internalRefs := instr_198_internalRefs,
    externalRefs := instr_198_externalRefs,
    defRefs := instr_198_defRefs }
theorem instr_198_internal : internalFaults instr_198 = [("body:72B", "72A"), ("body:72B", "72A")] := by decide +kernel
theorem instr_198_omitted : omittedRefFaults instr_198 = [] := by decide +kernel
theorem instr_198_external : externalFaults statuteIndex instr_198 = [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Electoral Rolls Act 1974"), ("body:17", "the Constitution"), ("body:48A", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:57", "the Constitution"), ("body:58", "the Constitution"), ("body:72B", "Elections (Amendment) Ordinance, 2021"), ("body:72B", "the Constitution"), ("body:200", "the Constitution"), ("body:232", "the Constitution"), ("body:232", "the Constitution"), ("body:232", "the Constitution"), ("body:241", "Electoral Rolls Act, 1974"), ("body:241", "Senate (Election) Act, 1975"), ("body:241", "Representation of the People Act, 1976"), ("body:241", "Election Commission Order, 2002"), ("body:241", "Conduct of General Elections Order, 2002"), ("body:241", "Political Parties Order, 2002"), ("body:241", "Allocation of Symbols Order, 2002"), ("sch1:1", "the Constitution"), ("sch1:1", "the Constitution")] := by decide +kernel
theorem instr_198_defrefs : defRefFaults instr_198 = [] := by decide +kernel

-- ACT-IX-1910: Electricity Act, 1910
def instr_199_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "scl:(ii)", "cl:(m)", "cl:(n)", "def:aerial line", "def:area of supply", "def:consumer", "def:daily fine", "def:distributing main", "def:electric supply line", "def:energy", "def:licensee", "def:main", "def:prescribed", "def:public lamp", "def:service line", "def:street", "def:works"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "prov", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19A", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(5A)", "ss:(6)", "ss:(7)", "expl"] },
   { ctx := "body", label := "26A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "29A", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "expl"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(e)", "cl:(d)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "39A", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "50A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "54A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54B", omitted := false, subs := [] },
   { ctx := "body", label := "54C", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(5)", "prov"] },
   { ctx := "sch1", label := "26", omitted := false, subs := ["prov", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_199_defs : List String :=
  ["aerial line", "area of supply", "consumer", "daily fine", "distributing main", "electric supply line", "energy", "licensee", "main", "prescribed", "public lamp", "service line", "street", "works"]
def instr_199_internalRefs : List (String × String × Nat) :=
  [("body:3", "10", 9), ("body:3", "5", 4), ("body:3", "7", 6), ("body:3", "5", 4), ("body:3", "7", 6), ("body:4", "3", 2), ("body:5", "4", 3), ("body:6", "4", 3), ("body:8", "7", 6), ("body:8", "5", 4), ("body:10", "5", 4), ("body:10", "7", 6), ("body:10", "8", 7), ("body:15", "34", 36), ("body:18", "13", 12), ("body:19", "12", 11), ("body:21", "23", 23), ("body:21", "26", 26), ("body:26A", "23", 23), ("body:29", "28", 29), ("body:29", "12", 11), ("body:29", "19", 18), ("body:29", "12", 11), ("body:29", "19", 18), ("body:29", "12", 11), ("body:29", "19", 18), ("body:29A", "18", 17), ("body:36A", "37", 40), ("body:38", "37", 40), ("body:41", "28", 29), ("body:42", "27", 28), ("body:42", "51", 56), ("body:42", "34", 36), ("body:43", "30", 32), ("body:44", "26", 26), ("body:47", "39", 42), ("body:47", "46", 50), ("body:47", "13", 12), ("body:47", "14", 13), ("body:47", "15", 14), ("body:47", "17", 16), ("body:47", "32", 34), ("body:48", "39", 42), ("body:48", "47", 51), ("body:49", "39", 42), ("body:49", "40", 44), ("body:49", "44", 48), ("body:49", "45", 49), ("body:49", "46", 50), ("body:51", "12", 11), ("body:51", "16", 15), ("body:51", "18", 17), ("body:51", "19", 18), ("body:54", "4", 3), ("body:54", "5", 4), ("body:54", "6", 5), ("body:54", "14", 13), ("body:54", "16", 15), ("body:54", "18", 17), ("body:54", "26", 26), ("body:54C", "24", 24), ("body:55", "13", 12), ("body:55", "18", 17), ("body:55", "34", 36), ("sch1:1", "26", 68)]
def instr_199_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIII-1885", 856), ("body:29A", "ACT-IX-1890", 762), ("body:30", "ACT-XXV-1934", 240), ("body:30", "ACT-IV-1923", 469), ("body:30", "ACT-IX-1890", 762), ("body:38", "ACT-X-1897", 287), ("body:50A", "ACT-V-1898", 109), ("body:51", "Telegraph Act, 1885", 962), ("body:54C", "Electricity (Amendment) Ordinance, 1979", 962), ("body:57", "ACT-I-1894", 409), ("body:57", "ACT-I-1894", 409), ("body:57", "ACT-I-1894", 409), ("body:58", "Indian Electricity Act, 1903", 962)]
def instr_199_defRefs : List (String × String × Nat) :=
  []
def instr_199 : Instr :=
  { code := "ACT-IX-1910",
    title := "Electricity Act, 1910",
    year := 1910,
    sections := instr_199_sections,
    defs := instr_199_defs,
    internalRefs := instr_199_internalRefs,
    externalRefs := instr_199_externalRefs,
    defRefs := instr_199_defRefs }
theorem instr_199_internal : internalFaults instr_199 = [] := by decide +kernel
theorem instr_199_omitted : omittedRefFaults instr_199 = [] := by decide +kernel
theorem instr_199_external : externalFaults statuteIndex instr_199 = [("body:51", "Telegraph Act, 1885"), ("body:54C", "Electricity (Amendment) Ordinance, 1979"), ("body:58", "Indian Electricity Act, 1903")] := by decide +kernel
theorem instr_199_defrefs : defRefFaults instr_199 = [] := by decide +kernel

-- ORD-XXVIII-1965: Electricity Control Ordinance, 1965
def instr_200_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_200_defs : List String :=
  []
def instr_200_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:4", "2", 1)]
def instr_200_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-IX-1910", 198)]
def instr_200_defRefs : List (String × String × Nat) :=
  []
def instr_200 : Instr :=
  { code := "ORD-XXVIII-1965",
    title := "Electricity Control Ordinance, 1965",
    year := 1965,
    sections := instr_200_sections,
    defs := instr_200_defs,
    internalRefs := instr_200_internalRefs,
    externalRefs := instr_200_externalRefs,
    defRefs := instr_200_defRefs }
theorem instr_200_internal : internalFaults instr_200 = [] := by decide +kernel
theorem instr_200_omitted : omittedRefFaults instr_200 = [] := by decide +kernel
theorem instr_200_external : externalFaults statuteIndex instr_200 = [] := by decide +kernel
theorem instr_200_defrefs : defRefFaults instr_200 = [] := by decide +kernel

-- ORD-LI-2002: Electronic Transactions Ordinance, 2002
def instr_201_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "scl:(iii)", "scl:(iv)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "def:accreditation certificate", "def:Accredited Certification Service Provider", "def:addressee", "def:advanced electronic signature", "def:appropriate authority", "def:authenticity", "def:automated", "def:certificate", "def:Certification Council", "def:certification practice statement", "def:cryptography services", "def:electronic", "def:electronic document", "def:electronic signature", "def:information", "def:information system", "def:integrity", "def:intermediary", "def:network service provider", "def:originator", "def:person", "def:prescribed", "def:repository", "def:security procedure", "def:subscriber", "def:transaction", "def:valid accreditation certificate"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "46A", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "78A", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] }]
def instr_201_defs : List String :=
  ["accreditation certificate", "Accredited Certification Service Provider", "addressee", "advanced electronic signature", "appropriate authority", "authenticity", "automated", "certificate", "Certification Council", "certification practice statement", "cryptography services", "electronic", "electronic document", "electronic signature", "information", "information system", "integrity", "intermediary", "network service provider", "originator", "person", "prescribed", "repository", "security procedure", "subscriber", "transaction", "valid accreditation certificate"]
def instr_201_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 18), ("body:2", "23", 23), ("body:17", "24", 24)]
def instr_201_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:10", "ACT-II-1899", 829), ("body:22", "Pakistan Telecommunication (Re-organisation) Act, 1996", 962), ("body:22", "Pakistan Telecommunication (Re-organisation) Act, 1996", 962), ("body:28", "Pakistan Telecommunication (Re- organisation) Act, 1996", 962), ("body:29", "PO-X-1984", 755), ("body:31", "ACT-VII-1882", 699), ("body:31", "ACT-II-1882", 882), ("sch1:1", "PO-X-1984", 755)]
def instr_201_defRefs : List (String × String × Nat) :=
  [("sch1:1", "certificate", 7)]
def instr_201 : Instr :=
  { code := "ORD-LI-2002",
    title := "Electronic Transactions Ordinance, 2002",
    year := 2002,
    sections := instr_201_sections,
    defs := instr_201_defs,
    internalRefs := instr_201_internalRefs,
    externalRefs := instr_201_externalRefs,
    defRefs := instr_201_defRefs }
theorem instr_201_internal : internalFaults instr_201 = [] := by decide +kernel
theorem instr_201_omitted : omittedRefFaults instr_201 = [] := by decide +kernel
theorem instr_201_external : externalFaults statuteIndex instr_201 = [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:22", "Pakistan Telecommunication (Re-organisation) Act, 1996"), ("body:22", "Pakistan Telecommunication (Re-organisation) Act, 1996"), ("body:28", "Pakistan Telecommunication (Re- organisation) Act, 1996")] := by decide +kernel
theorem instr_201_defrefs : defRefFaults instr_201 = [] := by decide +kernel

-- ACT-VI-1879: Elephants' Preservation Act, 1879
def instr_202_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)"] }]
def instr_202_defs : List String :=
  []
def instr_202_internalRefs : List (String × String × Nat) :=
  [("body:7", "3", 2), ("body:10", "3", 2), ("body:10", "3", 2), ("body:10", "3", 2)]
def instr_202_externalRefs : List (String × String × Nat) :=
  [("body:10", "Repealing and Amending Act, 1930", 962)]
def instr_202_defRefs : List (String × String × Nat) :=
  []
def instr_202 : Instr :=
  { code := "ACT-VI-1879",
    title := "Elephants' Preservation Act, 1879",
    year := 1879,
    sections := instr_202_sections,
    defs := instr_202_defs,
    internalRefs := instr_202_internalRefs,
    externalRefs := instr_202_externalRefs,
    defRefs := instr_202_defRefs }
theorem instr_202_internal : internalFaults instr_202 = [] := by decide +kernel
theorem instr_202_omitted : omittedRefFaults instr_202 = [] := by decide +kernel
theorem instr_202_external : externalFaults statuteIndex instr_202 = [("body:10", "Repealing and Amending Act, 1930")] := by decide +kernel
theorem instr_202_defrefs : defRefFaults instr_202 = [] := by decide +kernel

-- ORD-XVIII-1979: Emigration Ordinance, 1979
def instr_203_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(ja)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "def:Bureau", "def:conveyance", "def:Corporation", "def:departure", "def:Director-General", "def:emigrant", "def:emigration", "def:foreign service agreement", "def:Overseas Employment Promoter", "def:Overseas Pakistani", "def:prescribed", "def:Protector of Emigrants", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "4B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(2A)", "ss:(3)", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "24A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] }]
def instr_203_defs : List String :=
  ["Bureau", "conveyance", "Corporation", "departure", "Director-General", "emigrant", "emigration", "foreign service agreement", "Overseas Employment Promoter", "Overseas Pakistani", "prescribed", "Protector of Emigrants", "rules"]
def instr_203_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "12", 13), ("body:2", "5", 6), ("body:14", "12", 13), ("body:14", "12", 13), ("body:16", "14", 15), ("body:17", "12", 13), ("body:17", "15", 16), ("body:17", "9", 10), ("body:21", "17", 18), ("body:21", "20", 21)]
def instr_203_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 652), ("body:5", "ACT-XLV-1860", 652), ("body:11", "ACT-IV-1969", 150), ("body:12", "Emigration Act, 1922", 962), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:24", "ACT-V-1898", 109), ("body:26", "Emigration Act, 1922", 962), ("body:27", "Merchant Shipping Act, 1923", 962), ("body:27", "ORD-XXXII-1960", 98)]
def instr_203_defRefs : List (String × String × Nat) :=
  []
def instr_203 : Instr :=
  { code := "ORD-XVIII-1979",
    title := "Emigration Ordinance, 1979",
    year := 1979,
    sections := instr_203_sections,
    defs := instr_203_defs,
    internalRefs := instr_203_internalRefs,
    externalRefs := instr_203_externalRefs,
    defRefs := instr_203_defRefs }
theorem instr_203_internal : internalFaults instr_203 = [] := by decide +kernel
theorem instr_203_omitted : omittedRefFaults instr_203 = [] := by decide +kernel
theorem instr_203_external : externalFaults statuteIndex instr_203 = [("body:12", "Emigration Act, 1922"), ("body:26", "Emigration Act, 1922"), ("body:27", "Merchant Shipping Act, 1923")] := by decide +kernel
theorem instr_203_defrefs : defRefFaults instr_203 = [] := by decide +kernel

-- ACT-I-1974: Employees Cost of Living (Relief) Act, 1974
def instr_204_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(e)", "def:cost of living allowance", "def:employee", "def:undertaking", "def:wages"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] }]
def instr_204_defs : List String :=
  ["cost of living allowance", "employee", "undertaking", "wages"]
def instr_204_internalRefs : List (String × String × Nat) :=
  [("body:3A", "3", 2), ("body:3A", "3", 2), ("body:5", "3", 2), ("body:8", "3", 2)]
def instr_204_externalRefs : List (String × String × Nat) :=
  [("body:2", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 941), ("body:2", "West Pakistan Industrial and Commercial Employment (Standing Orders) Ordinance, 1968", 962), ("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-IV-1923", 469), ("body:2", "ORD-XXVIII-1961", 788), ("body:2", "ACT-LVIII-1973", 551), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1980", 962), ("body:3", "ACT-LVIII-1973", 551), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1981", 962), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:3", "Industrial Relations Ordinance, 1969", 962), ("body:5", "Employees' Cost of Living (Relief) Act, 1973", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:5", "Employees Cost of Living Allowance (Relief) Act, 1973", 962), ("body:5", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:6", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 941), ("body:6", "ACT-IV-1936", 678), ("body:7", "ACT-VIII-1923", 958), ("body:7", "ACT-IV-1936", 678), ("body:7", "ACT-XII-1968", 114), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:8", "Employees' Cost of Living (Relief) Ordinance, 1973", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1975", 962), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974", 962)]
def instr_204_defRefs : List (String × String × Nat) :=
  []
def instr_204 : Instr :=
  { code := "ACT-I-1974",
    title := "Employees Cost of Living (Relief) Act, 1974",
    year := 1974,
    sections := instr_204_sections,
    defs := instr_204_defs,
    internalRefs := instr_204_internalRefs,
    externalRefs := instr_204_externalRefs,
    defRefs := instr_204_defRefs }
theorem instr_204_internal : internalFaults instr_204 = [] := by decide +kernel
theorem instr_204_omitted : omittedRefFaults instr_204 = [] := by decide +kernel
theorem instr_204_external : externalFaults statuteIndex instr_204 = [("body:2", "West Pakistan Industrial and Commercial Employment (Standing Orders) Ordinance, 1968"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1980"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1981"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:3", "Industrial Relations Ordinance, 1969"), ("body:5", "Employees' Cost of Living (Relief) Act, 1973"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Act, 1974"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:5", "Employees Cost of Living Allowance (Relief) Act, 1973"), ("body:5", "Employees' Cost of Living (Relief) (Amendment) Act, 1974"), ("body:5", "Employees Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:7", "Industrial Relations Ordinance, 1969"), ("body:8", "Employees' Cost of Living (Relief) Ordinance, 1973"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Ordinance, 1975"), ("body:8", "Employees' Cost of Living (Relief) (Amendment) Act, 1974")] := by decide +kernel
theorem instr_204_defrefs : defRefFaults instr_204 = [] := by decide +kernel

-- ACT-XIV-1976: Employees' Old-Age Benefits Act, 1976
def instr_205_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "cl:(ia)", "scl:(ii)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(bb)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "cl:(e)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(oa)", "cl:(p)", "cl:(q)", "def:benefits", "def:Board", "def:contribution", "def:employee", "def:employment injury", "def:establishment", "def:fund", "def:industry", "def:institution", "def:insured person", "def:insurable employment", "def:invalidity", "def:member", "def:prescribed", "def:regulations", "def:rules", "def:wages"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "9B", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "12A", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(2A)", "ss:(2B)", "ss:(2C)", "cl:(c)", "ss:(2D)", "ss:(2E)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "22B", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(3A)", "ss:(3B)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(f)", "prov", "cl:(g)"] },
   { ctx := "body", label := "48", omitted := true, subs := [] }]
def instr_205_defs : List String :=
  ["benefits", "Board", "contribution", "employee", "employment injury", "establishment", "fund", "industry", "institution", "insured person", "insurable employment", "invalidity", "member", "prescribed", "regulations", "rules", "wages"]
def instr_205_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "4", 3), ("body:2", "5", 4), ("body:5", "4", 3), ("body:12", "10", 12), ("body:12", "9", 9), ("body:13", "9", 9), ("body:14", "11", 13), ("body:22", "9B", 11), ("body:22", "9", 9), ("body:22A", "9B", 11), ("body:22A", "9", 9), ("body:23", "9B", 11), ("body:23", "9", 9), ("body:23", "22", 26), ("body:34", "33", 39), ("body:35", "33", 39), ("body:35", "34", 40), ("body:44", "13", 17)]
def instr_205_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VI-1968", 336), ("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-IV-1923", 469), ("body:2", "ORD-XX-1969", 471), ("body:24", "ORD-X-1965", 735), ("body:28", "ORD-X-1965", 735), ("body:42", "ACT-XLV-1860", 652), ("body:47", "ACT-XXV-1934", 240)]
def instr_205_defRefs : List (String × String × Nat) :=
  []
def instr_205 : Instr :=
  { code := "ACT-XIV-1976",
    title := "Employees' Old-Age Benefits Act, 1976",
    year := 1976,
    sections := instr_205_sections,
    defs := instr_205_defs,
    internalRefs := instr_205_internalRefs,
    externalRefs := instr_205_externalRefs,
    defRefs := instr_205_defRefs }
theorem instr_205_internal : internalFaults instr_205 = [] := by decide +kernel
theorem instr_205_omitted : omittedRefFaults instr_205 = [] := by decide +kernel
theorem instr_205_external : externalFaults statuteIndex instr_205 = [] := by decide +kernel
theorem instr_205_defrefs : defRefFaults instr_205 = [] := by decide +kernel

-- ORD-XXII-1962: Employees' Social Insurance Ordinance, 1962
def instr_206_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "def:appointed day", "def:appropriate Government", "def:casual employment", "def:confinement", "def:contribution", "def:dependant", "def:Director-General", "def:disablement", "def:employee", "def:employer", "def:employment injury", "def:establishment", "def:Governing Body", "def:Institution", "def:insurance area", "def:insured person", "def:Medical Advisory Council", "def:member", "def:rescribed", "def:regulations", "def:rules", "def:sickness", "def:wages", "def:week"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] }]
def instr_206_defs : List String :=
  ["appointed day", "appropriate Government", "casual employment", "confinement", "contribution", "dependant", "Director-General", "disablement", "employee", "employer", "employment injury", "establishment", "Governing Body", "Institution", "insurance area", "insured person", "Medical Advisory Council", "member", "rescribed", "regulations", "rules", "sickness", "wages", "week"]
def instr_206_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:11", "5", 4), ("body:20", "9", 8), ("body:21", "72", 71), ("body:23", "22", 21), ("body:39", "37", 36), ("body:45", "46", 45), ("body:45", "46", 45), ("body:52", "36", 35), ("body:52", "37", 36), ("body:52", "40", 39), ("body:57", "18", 17), ("body:58", "56", 55), ("body:59", "56", 55), ("body:59", "60", 59), ("body:59", "18", 17), ("body:61", "56", 55), ("body:72", "21", 20), ("body:79", "24", 23), ("body:79", "71", 70), ("body:80", "46", 45)]
def instr_206_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 240), ("body:63", "ACT-V-1898", 109), ("body:65", "ACT-IX-1908", 431), ("body:76", "ACT-XLV-1860", 652), ("body:81", "ACT-VIII-1923", 958), ("body:81", "ACT-XXIV-1938", 206), ("body:81", "ACT-XIX-1941", 470), ("body:81", "ACT-VIII-1923", 958)]
def instr_206_defRefs : List (String × String × Nat) :=
  []
def instr_206 : Instr :=
  { code := "ORD-XXII-1962",
    title := "Employees' Social Insurance Ordinance, 1962",
    year := 1962,
    sections := instr_206_sections,
    defs := instr_206_defs,
    internalRefs := instr_206_internalRefs,
    externalRefs := instr_206_externalRefs,
    defRefs := instr_206_defRefs }
theorem instr_206_internal : internalFaults instr_206 = [] := by decide +kernel
theorem instr_206_omitted : omittedRefFaults instr_206 = [] := by decide +kernel
theorem instr_206_external : externalFaults statuteIndex instr_206 = [] := by decide +kernel
theorem instr_206_defrefs : defRefFaults instr_206 = [] := by decide +kernel

-- ACT-XXIV-1938: Employer's Liability Act, 1938
def instr_207_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:workman", "def:employer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_207_defs : List String :=
  ["workman", "employer"]
def instr_207_internalRefs : List (String × String × Nat) :=
  []
def instr_207_externalRefs : List (String × String × Nat) :=
  []
def instr_207_defRefs : List (String × String × Nat) :=
  []
def instr_207 : Instr :=
  { code := "ACT-XXIV-1938",
    title := "Employer's Liability Act, 1938",
    year := 1938,
    sections := instr_207_sections,
    defs := instr_207_defs,
    internalRefs := instr_207_internalRefs,
    externalRefs := instr_207_externalRefs,
    defRefs := instr_207_defRefs }
theorem instr_207_internal : internalFaults instr_207 = [] := by decide +kernel
theorem instr_207_omitted : omittedRefFaults instr_207 = [] := by decide +kernel
theorem instr_207_external : externalFaults statuteIndex instr_207 = [] := by decide +kernel
theorem instr_207_defrefs : defRefFaults instr_207 = [] := by decide +kernel

-- ACT-XIX-1951: Employment (Record of Services) Act, 1951
def instr_208_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:employee", "def:employer", "def:Labour Commissioner", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] }]
def instr_208_defs : List String :=
  ["employee", "employer", "Labour Commissioner", "prescribed"]
def instr_208_internalRefs : List (String × String × Nat) :=
  []
def instr_208_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 678)]
def instr_208_defRefs : List (String × String × Nat) :=
  []
def instr_208 : Instr :=
  { code := "ACT-XIX-1951",
    title := "Employment (Record of Services) Act, 1951",
    year := 1951,
    sections := instr_208_sections,
    defs := instr_208_defs,
    internalRefs := instr_208_internalRefs,
    externalRefs := instr_208_externalRefs,
    defRefs := instr_208_defRefs }
theorem instr_208_internal : internalFaults instr_208 = [] := by decide +kernel
theorem instr_208_omitted : omittedRefFaults instr_208 = [] := by decide +kernel
theorem instr_208_external : externalFaults statuteIndex instr_208 = [] := by decide +kernel
theorem instr_208_defrefs : defRefFaults instr_208 = [] := by decide +kernel

-- ACT-V-1991: Employment of Children Act, 1991
def instr_209_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "prov", "def:adolescent", "def:appropriate Government", "def:child", "def:day", "def:establishment", "def:factory", "def:Inspector", "def:port authority", "def:prescribed", "def:week", "def:workshop", "def:mine"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/24", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/26", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/32", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/33", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/34", omitted := false, subs := [] }]
def instr_209_defs : List String :=
  ["adolescent", "appropriate Government", "child", "day", "establishment", "factory", "Inspector", "port authority", "prescribed", "week", "workshop", "mine"]
def instr_209_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:6", "3", 2), ("body:9", "7", 6), ("body:9", "8", 7), ("body:9", "9", 8), ("body:12", "3", 2), ("body:12", "14", 13), ("body:12", "3", 2), ("body:12", "14", 13), ("body:14", "3", 2), ("body:14", "3", 2), ("body:14", "9", 8), ("body:14", "11", 10), ("body:15", "14", 13), ("body:19", "15", 14), ("body:19", "2", 1)]
def instr_209_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 469), ("body:15", "ACT-IV-1923", 469), ("body:15", "ACT-XXV-1934", 240), ("body:15", "Shops and Establishments Ordinance 1969", 962), ("body:17", "ACT-XLV-1860", 652), ("body:19", "ACT-IV-1923", 469), ("body:19", "ACT-XXV-1934", 240), ("body:19", "Sindh Children Act, 1955", 962), ("body:19", "Shops and Establishments Ordinance, 1969", 962), ("body:19", "Punjab Children Ordinance, 1983", 962), ("body:21", "Employment of Children Act, 1938", 962)]
def instr_209_defRefs : List (String × String × Nat) :=
  []
def instr_209 : Instr :=
  { code := "ACT-V-1991",
    title := "Employment of Children Act, 1991",
    year := 1991,
    sections := instr_209_sections,
    defs := instr_209_defs,
    internalRefs := instr_209_internalRefs,
    externalRefs := instr_209_externalRefs,
    defRefs := instr_209_defRefs }
theorem instr_209_internal : internalFaults instr_209 = [] := by decide +kernel
theorem instr_209_omitted : omittedRefFaults instr_209 = [] := by decide +kernel
theorem instr_209_external : externalFaults statuteIndex instr_209 = [("body:15", "Shops and Establishments Ordinance 1969"), ("body:19", "Sindh Children Act, 1955"), ("body:19", "Shops and Establishments Ordinance, 1969"), ("body:19", "Punjab Children Ordinance, 1983"), ("body:21", "Employment of Children Act, 1938")] := by decide +kernel
theorem instr_209_defrefs : defRefFaults instr_209 = [] := by decide +kernel

-- ORD-I-1943: Enemy Agents Ordinance, 1943
def instr_210_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:enemy", "def:enemy agent"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_210_defs : List String :=
  ["enemy", "enemy agent"]
def instr_210_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "3", 2), ("body:10", "9", 8), ("body:11", "9", 8), ("body:11", "9", 8), ("body:14A", "16", 16), ("body:14A", "16", 16)]
def instr_210_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 109), ("body:5", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:9", "ACT-V-1898", 109), ("body:12", "Evidence Act, 1872", 962), ("body:13", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:14A", "ACT-V-1898", 109), ("body:15", "ACT-V-1898", 109)]
def instr_210_defRefs : List (String × String × Nat) :=
  []
def instr_210 : Instr :=
  { code := "ORD-I-1943",
    title := "Enemy Agents Ordinance, 1943",
    year := 1943,
    sections := instr_210_sections,
    defs := instr_210_defs,
    internalRefs := instr_210_internalRefs,
    externalRefs := instr_210_externalRefs,
    defRefs := instr_210_defRefs }
theorem instr_210_internal : internalFaults instr_210 = [] := by decide +kernel
theorem instr_210_omitted : omittedRefFaults instr_210 = [] := by decide +kernel
theorem instr_210_external : externalFaults statuteIndex instr_210 = [("body:12", "Evidence Act, 1872")] := by decide +kernel
theorem instr_210_defrefs : defRefFaults instr_210 = [] := by decide +kernel

-- ORD-I-1969: Enemy Property (Continuance of Emergency Provisions) Ordinance, 1969
def instr_211_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "161", omitted := false, subs := [] },
   { ctx := "sch1", label := "162", omitted := false, subs := [] },
   { ctx := "sch1", label := "163", omitted := false, subs := [] },
   { ctx := "sch1", label := "164", omitted := false, subs := [] },
   { ctx := "sch1", label := "165", omitted := false, subs := [] },
   { ctx := "sch1", label := "166", omitted := false, subs := [] },
   { ctx := "sch1", label := "167", omitted := false, subs := [] },
   { ctx := "sch1", label := "168", omitted := false, subs := [] },
   { ctx := "sch1", label := "169", omitted := false, subs := [] },
   { ctx := "sch1", label := "170", omitted := false, subs := [] },
   { ctx := "sch1", label := "171", omitted := false, subs := [] },
   { ctx := "sch1", label := "172", omitted := false, subs := [] },
   { ctx := "sch1", label := "173", omitted := false, subs := [] },
   { ctx := "sch1", label := "174", omitted := false, subs := [] },
   { ctx := "sch1", label := "175", omitted := false, subs := [] },
   { ctx := "sch1", label := "176", omitted := false, subs := [] },
   { ctx := "sch1", label := "177", omitted := false, subs := [] },
   { ctx := "sch1", label := "178", omitted := false, subs := [] },
   { ctx := "sch1", label := "179", omitted := false, subs := [] },
   { ctx := "sch1", label := "180", omitted := false, subs := [] },
   { ctx := "sch1", label := "181", omitted := false, subs := [] },
   { ctx := "sch1", label := "182", omitted := false, subs := [] },
   { ctx := "sch1", label := "183", omitted := false, subs := [] },
   { ctx := "sch1", label := "183A", omitted := false, subs := [] },
   { ctx := "sch1", label := "185", omitted := false, subs := [] },
   { ctx := "sch1", label := "186", omitted := false, subs := [] },
   { ctx := "sch1", label := "187", omitted := false, subs := [] },
   { ctx := "sch1", label := "194", omitted := false, subs := [] },
   { ctx := "sch1", label := "195", omitted := false, subs := [] },
   { ctx := "sch1", label := "197", omitted := false, subs := [] },
   { ctx := "sch1", label := "205", omitted := false, subs := [] }]
def instr_211_defs : List String :=
  []
def instr_211_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:4", "2", 1), ("body:4", "2", 1), ("body:5", "2", 1), ("body:6", "2", 1), ("body:6", "2", 1)]
def instr_211_externalRefs : List (String × String × Nat) :=
  [("body:1", "Defence of Pakistan Ordinance, 1965", 962), ("body:1", "the Constitution", 962), ("body:2", "Defence of Pakistan Ordinance, 1965", 962), ("body:5", "Notwithstanding the Defence of Pakistan Ordinance, 1965", 962), ("body:5", "Evidence Act, 1872", 962)]
def instr_211_defRefs : List (String × String × Nat) :=
  []
def instr_211 : Instr :=
  { code := "ORD-I-1969",
    title := "Enemy Property (Continuance of Emergency Provisions) Ordinance, 1969",
    year := 1969,
    sections := instr_211_sections,
    defs := instr_211_defs,
    internalRefs := instr_211_internalRefs,
    externalRefs := instr_211_externalRefs,
    defRefs := instr_211_defRefs }
theorem instr_211_internal : internalFaults instr_211 = [] := by decide +kernel
theorem instr_211_omitted : omittedRefFaults instr_211 = [] := by decide +kernel
theorem instr_211_external : externalFaults statuteIndex instr_211 = [("body:1", "Defence of Pakistan Ordinance, 1965"), ("body:1", "the Constitution"), ("body:2", "Defence of Pakistan Ordinance, 1965"), ("body:5", "Notwithstanding the Defence of Pakistan Ordinance, 1965"), ("body:5", "Evidence Act, 1872")] := by decide +kernel
theorem instr_211_defrefs : defRefFaults instr_211 = [] := by decide +kernel

-- ORD-XXXIV-1977: Enemy Property (Continuance of Emergency Provisions) Ordinance, 1977
def instr_212_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_212_defs : List String :=
  []
def instr_212_internalRefs : List (String × String × Nat) :=
  []
def instr_212_externalRefs : List (String × String × Nat) :=
  []
def instr_212_defRefs : List (String × String × Nat) :=
  []
def instr_212 : Instr :=
  { code := "ORD-XXXIV-1977",
    title := "Enemy Property (Continuance of Emergency Provisions) Ordinance, 1977",
    year := 1977,
    sections := instr_212_sections,
    defs := instr_212_defs,
    internalRefs := instr_212_internalRefs,
    externalRefs := instr_212_externalRefs,
    defRefs := instr_212_defRefs }
theorem instr_212_internal : internalFaults instr_212 = [] := by decide +kernel
theorem instr_212_omitted : omittedRefFaults instr_212 = [] := by decide +kernel
theorem instr_212_external : externalFaults statuteIndex instr_212 = [] := by decide +kernel
theorem instr_212_defrefs : defRefFaults instr_212 = [] := by decide +kernel

-- ACT-X-1991: Enforcement of Shari'ah Act, 1991
def instr_213_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["expl", "def:Shari'ah"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_213_defs : List String :=
  ["Shari'ah"]
def instr_213_internalRefs : List (String × String × Nat) :=
  []
def instr_213_externalRefs : List (String × String × Nat) :=
  [("body:3", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:8", "the Constitution", 962), ("body:20", "the Constitution", 962), ("body:21", "the Constitution", 962)]
def instr_213_defRefs : List (String × String × Nat) :=
  []
def instr_213 : Instr :=
  { code := "ACT-X-1991",
    title := "Enforcement of Shari'ah Act, 1991",
    year := 1991,
    sections := instr_213_sections,
    defs := instr_213_defs,
    internalRefs := instr_213_internalRefs,
    externalRefs := instr_213_externalRefs,
    defRefs := instr_213_defRefs }
theorem instr_213_internal : internalFaults instr_213 = [] := by decide +kernel
theorem instr_213_omitted : omittedRefFaults instr_213 = [] := by decide +kernel
theorem instr_213_external : externalFaults statuteIndex instr_213 = [("body:3", "the Constitution"), ("body:4", "the Constitution"), ("body:8", "the Constitution"), ("body:20", "the Constitution"), ("body:21", "the Constitution")] := by decide +kernel
theorem instr_213_defrefs : defRefFaults instr_213 = [] := by decide +kernel

-- ACT-XII-2020: Enforcement of Women's Property Rights Act, 2020
def instr_214_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:complainant", "def:Government", "def:Ombudsman", "def:prescribed", "def:property", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_214_defs : List String :=
  ["complainant", "Government", "Ombudsman", "prescribed", "property", "rules"]
def instr_214_internalRefs : List (String × String × Nat) :=
  [("body:4", "5", 4), ("body:4", "5", 4), ("body:5", "4", 3), ("body:6", "4", 3), ("body:6", "5", 4), ("body:6", "4", 3), ("body:8", "5", 4)]
def instr_214_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-2010", 727), ("body:3", "ACT-IV-2010", 727), ("body:6", "ACT-V-1908", 108)]
def instr_214_defRefs : List (String × String × Nat) :=
  []
def instr_214 : Instr :=
  { code := "ACT-XII-2020",
    title := "Enforcement of Women's Property Rights Act, 2020",
    year := 2020,
    sections := instr_214_sections,
    defs := instr_214_defs,
    internalRefs := instr_214_internalRefs,
    externalRefs := instr_214_externalRefs,
    defRefs := instr_214_defRefs }
theorem instr_214_internal : internalFaults instr_214 = [] := by decide +kernel
theorem instr_214_omitted : omittedRefFaults instr_214 = [] := by decide +kernel
theorem instr_214_external : externalFaults statuteIndex instr_214 = [] := by decide +kernel
theorem instr_214_defrefs : defRefFaults instr_214 = [] := by decide +kernel

-- ACT-XLIX-2026: Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026
def instr_215_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:administration", "def:competent authority", "def:Convention", "def:division concerned", "def:environmentally sound management", "def:guidelines", "def:hazardous material", "def:national authority", "def:new ship", "def:recognized organization", "def:ship", "def:ship owner", "def:ship recycler", "def:ship recycling", "def:ship recycling facility"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(ii)", "scl:(iii)"] }]
def instr_215_defs : List String :=
  ["administration", "competent authority", "Convention", "division concerned", "environmentally sound management", "guidelines", "hazardous material", "national authority", "new ship", "recognized organization", "ship", "ship owner", "ship recycler", "ship recycling", "ship recycling facility"]
def instr_215_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_215_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 109)]
def instr_215_defRefs : List (String × String × Nat) :=
  []
def instr_215 : Instr :=
  { code := "ACT-XLIX-2026",
    title := "Environmentally Sound Management of Inventory of Hazardous Material on Ships Act, 2026",
    year := 2026,
    sections := instr_215_sections,
    defs := instr_215_defs,
    internalRefs := instr_215_internalRefs,
    externalRefs := instr_215_externalRefs,
    defRefs := instr_215_defRefs }
theorem instr_215_internal : internalFaults instr_215 = [] := by decide +kernel
theorem instr_215_omitted : omittedRefFaults instr_215 = [] := by decide +kernel
theorem instr_215_external : externalFaults statuteIndex instr_215 = [] := by decide +kernel
theorem instr_215_defrefs : defRefFaults instr_215 = [] := by decide +kernel

-- ACT-XXI-2016: Equity Participation Fund (Repeal) Act, 2016
def instr_216_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)"] }]
def instr_216_defs : List String :=
  []
def instr_216_internalRefs : List (String × String × Nat) :=
  []
def instr_216_externalRefs : List (String × String × Nat) :=
  [("body:2", "Equity Participation Fund Ordinance, 1970", 962)]
def instr_216_defRefs : List (String × String × Nat) :=
  []
def instr_216 : Instr :=
  { code := "ACT-XXI-2016",
    title := "Equity Participation Fund (Repeal) Act, 2016",
    year := 2016,
    sections := instr_216_sections,
    defs := instr_216_defs,
    internalRefs := instr_216_internalRefs,
    externalRefs := instr_216_externalRefs,
    defRefs := instr_216_defRefs }
theorem instr_216_internal : internalFaults instr_216 = [] := by decide +kernel
theorem instr_216_omitted : omittedRefFaults instr_216 = [] := by decide +kernel
theorem instr_216_external : externalFaults statuteIndex instr_216 = [("body:2", "Equity Participation Fund Ordinance, 1970")] := by decide +kernel
theorem instr_216_defrefs : defRefFaults instr_216 = [] := by decide +kernel

-- ORD-X-1948: Essential Personnel (Registration) Ordinance, 1948
def instr_217_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:essential personnel", "def:Employment Exchanges", "def:Manager of an Employment Exchange", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "expl", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "7A", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "20A", omitted := true, subs := [] },
   { ctx := "sch1", label := "20B", omitted := true, subs := [] },
   { ctx := "sch1", label := "20C", omitted := true, subs := [] },
   { ctx := "sch1", label := "20D", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "68A", omitted := true, subs := [] },
   { ctx := "sch1", label := "69", omitted := false, subs := [] },
   { ctx := "sch1", label := "70", omitted := false, subs := [] },
   { ctx := "sch1", label := "71", omitted := false, subs := [] },
   { ctx := "sch1", label := "72", omitted := false, subs := [] },
   { ctx := "sch1", label := "73", omitted := false, subs := [] },
   { ctx := "sch1", label := "74", omitted := false, subs := [] },
   { ctx := "sch1", label := "75", omitted := false, subs := [] },
   { ctx := "sch1", label := "76", omitted := false, subs := [] },
   { ctx := "sch1", label := "77", omitted := false, subs := [] },
   { ctx := "sch1", label := "79", omitted := false, subs := [] },
   { ctx := "sch1", label := "80", omitted := false, subs := [] },
   { ctx := "sch1", label := "81", omitted := false, subs := [] },
   { ctx := "sch1", label := "82", omitted := false, subs := [] },
   { ctx := "sch1", label := "83", omitted := false, subs := [] },
   { ctx := "sch1", label := "84", omitted := false, subs := [] },
   { ctx := "sch1", label := "85", omitted := false, subs := [] },
   { ctx := "sch1", label := "85A", omitted := true, subs := [] },
   { ctx := "sch1", label := "85B", omitted := true, subs := [] },
   { ctx := "sch1", label := "85C", omitted := true, subs := [] },
   { ctx := "sch1", label := "85D", omitted := true, subs := [] },
   { ctx := "sch1", label := "85E", omitted := true, subs := [] },
   { ctx := "sch1", label := "86", omitted := false, subs := [] },
   { ctx := "sch1", label := "87", omitted := false, subs := [] },
   { ctx := "sch1", label := "88", omitted := false, subs := [] },
   { ctx := "sch1", label := "89", omitted := false, subs := [] },
   { ctx := "sch1", label := "90", omitted := false, subs := [] },
   { ctx := "sch1", label := "91", omitted := false, subs := [] },
   { ctx := "sch1", label := "93", omitted := false, subs := [] },
   { ctx := "sch1", label := "94", omitted := false, subs := [] },
   { ctx := "sch1", label := "95", omitted := false, subs := [] },
   { ctx := "sch1", label := "96", omitted := false, subs := [] },
   { ctx := "sch1", label := "98", omitted := false, subs := [] },
   { ctx := "sch1", label := "99", omitted := false, subs := [] },
   { ctx := "sch1", label := "100", omitted := false, subs := [] },
   { ctx := "sch1", label := "101", omitted := false, subs := [] },
   { ctx := "sch1", label := "102", omitted := false, subs := [] },
   { ctx := "sch1", label := "103", omitted := false, subs := [] },
   { ctx := "sch1", label := "104", omitted := false, subs := [] },
   { ctx := "sch1", label := "105", omitted := false, subs := [] },
   { ctx := "sch1", label := "106", omitted := false, subs := [] },
   { ctx := "sch1", label := "108", omitted := false, subs := [] },
   { ctx := "sch1", label := "109", omitted := false, subs := [] },
   { ctx := "sch1", label := "110", omitted := false, subs := [] },
   { ctx := "sch1", label := "111", omitted := false, subs := [] },
   { ctx := "sch1", label := "112", omitted := false, subs := [] },
   { ctx := "sch1", label := "113", omitted := false, subs := [] },
   { ctx := "sch1", label := "114", omitted := false, subs := [] },
   { ctx := "sch1", label := "115", omitted := false, subs := [] },
   { ctx := "sch1", label := "116", omitted := false, subs := [] },
   { ctx := "sch1", label := "117", omitted := false, subs := [] },
   { ctx := "sch1", label := "118", omitted := false, subs := [] },
   { ctx := "sch1", label := "119", omitted := false, subs := [] },
   { ctx := "sch1", label := "120", omitted := false, subs := [] },
   { ctx := "sch1", label := "121", omitted := false, subs := [] },
   { ctx := "sch1", label := "122", omitted := false, subs := [] },
   { ctx := "sch1", label := "123", omitted := false, subs := [] },
   { ctx := "sch1", label := "124", omitted := false, subs := [] },
   { ctx := "sch1", label := "125", omitted := false, subs := [] },
   { ctx := "sch1", label := "126", omitted := false, subs := [] },
   { ctx := "sch1", label := "127", omitted := false, subs := [] },
   { ctx := "sch1", label := "128", omitted := false, subs := [] },
   { ctx := "sch1", label := "129", omitted := false, subs := [] },
   { ctx := "sch1", label := "130", omitted := false, subs := [] },
   { ctx := "sch1", label := "131", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := [] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "11", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "13", omitted := false, subs := [] },
   { ctx := "sch2", label := "14", omitted := false, subs := [] },
   { ctx := "sch2", label := "15", omitted := false, subs := [] },
   { ctx := "sch5", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] }]
def instr_217_defs : List String :=
  ["essential personnel", "Employment Exchanges", "Manager of an Employment Exchange", "Schedule"]
def instr_217_internalRefs : List (String × String × Nat) :=
  [("body:5", "5", 4), ("body:6", "3", 2), ("body:6", "7", 6), ("body:6", "3", 2), ("body:6", "3", 2)]
def instr_217_externalRefs : List (String × String × Nat) :=
  []
def instr_217_defRefs : List (String × String × Nat) :=
  []
def instr_217 : Instr :=
  { code := "ORD-X-1948",
    title := "Essential Personnel (Registration) Ordinance, 1948",
    year := 1948,
    sections := instr_217_sections,
    defs := instr_217_defs,
    internalRefs := instr_217_internalRefs,
    externalRefs := instr_217_externalRefs,
    defRefs := instr_217_defRefs }
theorem instr_217_internal : internalFaults instr_217 = [] := by decide +kernel
theorem instr_217_omitted : omittedRefFaults instr_217 = [] := by decide +kernel
theorem instr_217_external : externalFaults statuteIndex instr_217 = [] := by decide +kernel
theorem instr_217_defrefs : defRefFaults instr_217 = [] := by decide +kernel

-- ACT-LXXIX-1976: Esso Undertakings (Vesting) Act, 1976
def instr_218_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(e)", "cl:(f)", "def:commencing day", "def:Government company'", "def:Esso", "def:Esso undertakings", "def:Pak-Stanvac Petroleum Project", "def:Pakistan Refinery"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(vii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := true, subs := [] }]
def instr_218_defs : List String :=
  ["commencing day", "Government company'", "Esso", "Esso undertakings", "Pak-Stanvac Petroleum Project", "Pakistan Refinery"]
def instr_218_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:5", "10", 9), ("body:5", "4", 3), ("body:5", "6", 5), ("body:5", "7", 6), ("body:5", "10", 9), ("body:5", "11", 10), ("body:5", "12", 11), ("body:5", "13", 12), ("body:5", "15", 14), ("body:5", "17", 16), ("body:6", "2", 1), ("body:7", "4", 3), ("body:8", "5", 4), ("body:10", "5", 4), ("body:10", "5", 4), ("body:11", "10", 9), ("body:11", "10", 9), ("body:17", "2", 1), ("body:17", "9", 8), ("body:17", "10", 9), ("body:17", "2", 1), ("body:17", "9", 8), ("body:18", "4", 3), ("body:18", "2", 1)]
def instr_218_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:8", "Companies Act, 1913", 962), ("body:16", "ACT-V-1898", 109), ("body:17", "ACT-XX-1975", 0)]
def instr_218_defRefs : List (String × String × Nat) :=
  []
def instr_218 : Instr :=
  { code := "ACT-LXXIX-1976",
    title := "Esso Undertakings (Vesting) Act, 1976",
    year := 1976,
    sections := instr_218_sections,
    defs := instr_218_defs,
    internalRefs := instr_218_internalRefs,
    externalRefs := instr_218_externalRefs,
    defRefs := instr_218_defRefs }
theorem instr_218_internal : internalFaults instr_218 = [] := by decide +kernel
theorem instr_218_omitted : omittedRefFaults instr_218 = [] := by decide +kernel
theorem instr_218_external : externalFaults statuteIndex instr_218 = [("body:2", "Companies Act, 1913"), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:8", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:8", "Companies Act, 1913")] := by decide +kernel
theorem instr_218_defrefs : defRefFaults instr_218 = [] := by decide +kernel

-- ACT-XXVIII-2024: Establishment of Special Court (Overseas Pakistanis Property) Act, 2024
def instr_219_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "def:Code", "def:prescribed", "def:property", "def:rules", "def:special court"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_219_defs : List String :=
  ["Code", "prescribed", "property", "rules", "special court"]
def instr_219_internalRefs : List (String × String × Nat) :=
  [("body:15", "6", 5), ("body:18", "10", 9)]
def instr_219_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:2", "ACT-XVI-1908", 770), ("body:5", "ACT-V-2019-2", 743), ("body:16", "ACT-IX-1908", 431), ("body:17", "ACT-XLV-1860", 652), ("body:17", "ACT-V-1898", 109)]
def instr_219_defRefs : List (String × String × Nat) :=
  []
def instr_219 : Instr :=
  { code := "ACT-XXVIII-2024",
    title := "Establishment of Special Court (Overseas Pakistanis Property) Act, 2024",
    year := 2024,
    sections := instr_219_sections,
    defs := instr_219_defs,
    internalRefs := instr_219_internalRefs,
    externalRefs := instr_219_externalRefs,
    defRefs := instr_219_defRefs }
theorem instr_219_internal : internalFaults instr_219 = [] := by decide +kernel
theorem instr_219_omitted : omittedRefFaults instr_219 = [] := by decide +kernel
theorem instr_219_external : externalFaults statuteIndex instr_219 = [] := by decide +kernel
theorem instr_219_defrefs : defRefFaults instr_219 = [] := by decide +kernel

-- ACT-XXVI-2018: Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking (Repeal) Act, 2018 (Act No_XXVI of 2018)
def instr_220_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] }]
def instr_220_defs : List String :=
  []
def instr_220_internalRefs : List (String × String × Nat) :=
  []
def instr_220_externalRefs : List (String × String × Nat) :=
  [("body:2", "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking Act, 1977", 962)]
def instr_220_defRefs : List (String × String × Nat) :=
  []
def instr_220 : Instr :=
  { code := "ACT-XXVI-2018",
    title := "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking (Repeal) Act, 2018 (Act No_XXVI of 2018)",
    year := 2018,
    sections := instr_220_sections,
    defs := instr_220_defs,
    internalRefs := instr_220_internalRefs,
    externalRefs := instr_220_externalRefs,
    defRefs := instr_220_defRefs }
theorem instr_220_internal : internalFaults instr_220 = [] := by decide +kernel
theorem instr_220_omitted : omittedRefFaults instr_220 = [] := by decide +kernel
theorem instr_220_external : externalFaults statuteIndex instr_220 = [("body:2", "Establishment of the Federal Bank for Cooperatives and Regulation of Cooperative Banking Act, 1977")] := by decide +kernel
theorem instr_220_defrefs : defRefFaults instr_220 = [] := by decide +kernel

-- ORD-XXXV-2000: Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000
def instr_221_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(ii)", "scl:(iii)", "cl:(e)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "def:Federal Tax Ombudsman", "def:Inspection Team", "def:maladministration", "def:Office", "def:prescribed", "def:Relevant Legislation", "def:Revenue Division", "def:Staff Member", "def:Standing or Advisory Committee", "def:Tax Employee"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] }]
def instr_221_defs : List String :=
  ["Federal Tax Ombudsman", "Inspection Team", "maladministration", "Office", "prescribed", "Relevant Legislation", "Revenue Division", "Staff Member", "Standing or Advisory Committee", "Tax Employee"]
def instr_221_internalRefs : List (String × String × Nat) :=
  [("body:2", "17", 16), ("body:2", "8", 7), ("body:2", "20", 19), ("body:2", "18", 17), ("body:8", "20", 19), ("body:12", "11", 10), ("body:12", "12", 11), ("body:12", "16", 15), ("body:13", "9", 8), ("body:13", "16", 15), ("body:14", "9", 8), ("body:21", "14", 13)]
def instr_221_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XVI-1931", 740), ("body:2", "ACT-XXX-1939", 110), ("body:2", "Central Excises Act, 1944", 962), ("body:2", "Wealth Tax Act, 1963", 962), ("body:2", "ACT-IV-1969", 150), ("body:2", "ORD-XXXVI-1971", 957), ("body:2", "ACT-XXII-1977", 711), ("body:2", "(viii) the Income Tax Ordinance, 1979", 962), ("body:2", "(Anti-dumping and Countervailing Duties) Ordinance, 1983", 962), ("body:2", "Finance Act, 1989", 962), ("body:2", "ACT-VII-1990", 796), ("body:2", "Finance Act, 1991", 962), ("body:14", "ACT-V-1908", 108), ("body:15", "ACT-V-1898", 109), ("body:27", "ACT-XLV-1860", 652), ("body:37", "PO-I-1983", 221)]
def instr_221_defRefs : List (String × String × Nat) :=
  []
def instr_221 : Instr :=
  { code := "ORD-XXXV-2000",
    title := "Establishment of the Office of Federal Tax Ombudsman Ordinance, 2000",
    year := 2000,
    sections := instr_221_sections,
    defs := instr_221_defs,
    internalRefs := instr_221_internalRefs,
    externalRefs := instr_221_externalRefs,
    defRefs := instr_221_defRefs }
theorem instr_221_internal : internalFaults instr_221 = [] := by decide +kernel
theorem instr_221_omitted : omittedRefFaults instr_221 = [] := by decide +kernel
theorem instr_221_external : externalFaults statuteIndex instr_221 = [("body:2", "Central Excises Act, 1944"), ("body:2", "Wealth Tax Act, 1963"), ("body:2", "(viii) the Income Tax Ordinance, 1979"), ("body:2", "(Anti-dumping and Countervailing Duties) Ordinance, 1983"), ("body:2", "Finance Act, 1989"), ("body:2", "Finance Act, 1991")] := by decide +kernel
theorem instr_221_defrefs : defRefFaults instr_221 = [] := by decide +kernel

-- PO-I-1983: Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983
def instr_222_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "def:Agency", "def:Maladministration", "def:Mohtasib", "def:Office", "def:prescribed", "def:public servant", "def:staff"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(2A)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(l)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] }]
def instr_222_defs : List String :=
  ["Agency", "Maladministration", "Mohtasib", "Office", "prescribed", "public servant", "staff"]
def instr_222_internalRefs : List (String × String × Nat) :=
  []
def instr_222_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:14", "ACT-V-1908", 108), ("body:15", "ACT-V-1898", 109), ("body:27", "ACT-XLV-1860", 652)]
def instr_222_defRefs : List (String × String × Nat) :=
  []
def instr_222 : Instr :=
  { code := "PO-I-1983",
    title := "Establishment of the Office of Wafaqi Mohtasib (Ombudsman) Order, 1983",
    year := 1983,
    sections := instr_222_sections,
    defs := instr_222_defs,
    internalRefs := instr_222_internalRefs,
    externalRefs := instr_222_externalRefs,
    defRefs := instr_222_defRefs }
theorem instr_222_internal : internalFaults instr_222 = [] := by decide +kernel
theorem instr_222_omitted : omittedRefFaults instr_222 = [] := by decide +kernel
theorem instr_222_external : externalFaults statuteIndex instr_222 = [] := by decide +kernel
theorem instr_222_defrefs : defRefFaults instr_222 = [] := by decide +kernel

-- PK-UNDATED-ESTACODE: Estacode
def instr_223_sections : List Section :=
  [{ ctx := "ch1", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch1", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.6", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.9", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.12", omitted := false, subs := [] },
   { ctx := "ch2", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch2", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.6", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.7", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.8", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.9", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.10", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.11", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.12", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.13", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.14", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.15", omitted := false, subs := [] },
   { ctx := "ch2", label := "2.16", omitted := false, subs := [] },
   { ctx := "ch2", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.5", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.6", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.7", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.8", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.9", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.10", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.11", omitted := false, subs := [] },
   { ctx := "ch2", label := "4.12", omitted := false, subs := [] },
   { ctx := "ch2", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch2", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch2", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.7", omitted := false, subs := [] },
   { ctx := "ch3", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.8", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.10", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.11", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.12", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.13", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.14", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.9", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.10", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.12", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.14", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.16", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.17", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.21", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.22", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.24", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.25", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.27", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.28", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.29", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "1.6", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.6", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.7", omitted := false, subs := [] },
   { ctx := "ch3", label := "2.8", omitted := false, subs := [] },
   { ctx := "ch3", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.6", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.7", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.8", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.9", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.10", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.11", omitted := false, subs := [] },
   { ctx := "ch3", label := "4.12", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "5.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.6", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.7", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.8", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.9", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.10", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.11", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.12", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.13", omitted := false, subs := [] },
   { ctx := "ch3", label := "7.14", omitted := false, subs := [] },
   { ctx := "ch3", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.4", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.5", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.6", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.7", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.9", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.10", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.11", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.12", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.13", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.14", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.15", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.16", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.17", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.18", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.19", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.20", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.21", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.22", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.23", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.24", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.25", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.26", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.27", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.28", omitted := false, subs := [] },
   { ctx := "ch3", label := "9.29", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.9", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.13", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.10", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.11", omitted := false, subs := [] },
   { ctx := "ch4", label := "15.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "15.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "2.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "3.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "4.9", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.9", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.10", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.11", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.12", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.13", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.14", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.15", omitted := false, subs := [] },
   { ctx := "ch4", label := "5.16", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "6.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "7.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "10.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "11.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "12.9", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.4", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.5", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.6", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.7", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.8", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.9", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.10", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.11", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.12", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.13", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.14", omitted := false, subs := [] },
   { ctx := "ch4", label := "13.15", omitted := false, subs := [] },
   { ctx := "ch4", label := "14.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "14.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "14.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "15.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "15.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "15.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.2", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.3", omitted := false, subs := [] },
   { ctx := "ch4", label := "16.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.11", omitted := false, subs := [] },
   { ctx := "ch5", label := "1", omitted := false, subs := [] },
   { ctx := "ch5", label := "2", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.5", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.6", omitted := false, subs := [] },
   { ctx := "ch5", label := "3.7", omitted := false, subs := [] },
   { ctx := "ch5", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "6", omitted := false, subs := [] },
   { ctx := "ch5", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "9", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "10.5", omitted := false, subs := [] },
   { ctx := "ch5", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.4", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.5", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.6", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.7", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.8", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.9", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.10", omitted := false, subs := [] },
   { ctx := "ch5", label := "12.11", omitted := false, subs := [] },
   { ctx := "ch5", label := "13.1", omitted := false, subs := [] },
   { ctx := "ch5", label := "13.2", omitted := false, subs := [] },
   { ctx := "ch5", label := "14", omitted := false, subs := [] },
   { ctx := "ch5", label := "15", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.11", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.12", omitted := false, subs := [] },
   { ctx := "ch6", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.10", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.12", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.14", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.15", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.11", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "15.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "20.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "22.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.10", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.11", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.12", omitted := false, subs := [] },
   { ctx := "ch6", label := "1.13", omitted := false, subs := [] },
   { ctx := "ch6", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.10", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.11", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.12", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.13", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.14", omitted := false, subs := [] },
   { ctx := "ch6", label := "7.15", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.10", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.11", omitted := false, subs := [] },
   { ctx := "ch6", label := "8.12", omitted := false, subs := [] },
   { ctx := "ch6", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "10.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.8", omitted := false, subs := [] },
   { ctx := "ch6", label := "12.9", omitted := false, subs := [] },
   { ctx := "ch6", label := "13", omitted := false, subs := [] },
   { ctx := "ch6", label := "14.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "14.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "15.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "15.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "15.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "16.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "17.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "17.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "17.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "17.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "17.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "18.7", omitted := false, subs := [] },
   { ctx := "ch6", label := "19", omitted := false, subs := [] },
   { ctx := "ch6", label := "20.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "20.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "20.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.4", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.5", omitted := false, subs := [] },
   { ctx := "ch6", label := "21.6", omitted := false, subs := [] },
   { ctx := "ch6", label := "22.1", omitted := false, subs := [] },
   { ctx := "ch6", label := "22.2", omitted := false, subs := [] },
   { ctx := "ch6", label := "22.3", omitted := false, subs := [] },
   { ctx := "ch6", label := "22.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.11", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.13", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.6", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.7", omitted := false, subs := [] },
   { ctx := "ch7", label := "1.8", omitted := false, subs := [] },
   { ctx := "ch7", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "3", omitted := false, subs := [] },
   { ctx := "ch7", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "5", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "6.6", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.6", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.7", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.8", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.9", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.10", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.11", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.12", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.13", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.14", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.15", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.16", omitted := false, subs := [] },
   { ctx := "ch7", label := "7.17", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "8.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.5", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.6", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.7", omitted := false, subs := [] },
   { ctx := "ch7", label := "9.8", omitted := false, subs := [] },
   { ctx := "ch7", label := "10", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "11.4", omitted := false, subs := [] },
   { ctx := "ch7", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch7", label := "12.2", omitted := false, subs := [] },
   { ctx := "ch7", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch7", label := "13", omitted := false, subs := [] },
   { ctx := "ch7", label := "14", omitted := false, subs := [] },
   { ctx := "ch7", label := "15", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.7", omitted := false, subs := [] },
   { ctx := "ch8", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "13.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "16.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "17.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "20.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "22.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "24.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "27.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.6", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.7", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.9", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "31.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "32.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "2.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "3.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.6", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.7", omitted := false, subs := [] },
   { ctx := "ch8", label := "7.8", omitted := false, subs := [] },
   { ctx := "ch8", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "10.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "11.6", omitted := false, subs := [] },
   { ctx := "ch8", label := "12.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "12.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "12.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "13.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "13.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "14", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "15.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "16.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "16.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "17.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "17.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "18.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "18.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "19.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "20.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "20.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "20.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "21.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "21.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "22.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "22.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "22.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "24.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "24.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "25.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "25.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "25.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "26.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "27.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "27.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "27.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.5", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.6", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.7", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.8", omitted := false, subs := [] },
   { ctx := "ch8", label := "28.9", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "29.4", omitted := false, subs := [] },
   { ctx := "ch8", label := "30", omitted := false, subs := [] },
   { ctx := "ch8", label := "31.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "31.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "32.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "32.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "32.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "33.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "33.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "33.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "34", omitted := false, subs := [] },
   { ctx := "ch8", label := "35.1", omitted := false, subs := [] },
   { ctx := "ch8", label := "35.2", omitted := false, subs := [] },
   { ctx := "ch8", label := "35.3", omitted := false, subs := [] },
   { ctx := "ch8", label := "36", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "1.8", omitted := false, subs := [] },
   { ctx := "ch9", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "3.8", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "4.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "5.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "6.8", omitted := false, subs := [] },
   { ctx := "ch9", label := "7.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "7.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "7.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "8.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "8.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "8.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "9.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.1", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.2", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.3", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.4", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.5", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.6", omitted := false, subs := [] },
   { ctx := "ch9", label := "10.7", omitted := false, subs := [] },
   { ctx := "ch9", label := "11", omitted := false, subs := [] },
   { ctx := "ch10", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch10", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "6.3", omitted := false, subs := [] },
   { ctx := "ch10", label := "1.1", omitted := false, subs := [] },
   { ctx := "ch10", label := "1.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "1.3", omitted := false, subs := [] },
   { ctx := "ch10", label := "2.1", omitted := false, subs := [] },
   { ctx := "ch10", label := "2.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "2.3", omitted := false, subs := [] },
   { ctx := "ch10", label := "3", omitted := false, subs := [] },
   { ctx := "ch10", label := "4", omitted := false, subs := [] },
   { ctx := "ch10", label := "5.1", omitted := false, subs := [] },
   { ctx := "ch10", label := "5.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "5.3", omitted := false, subs := [] },
   { ctx := "ch10", label := "5.4", omitted := false, subs := [] },
   { ctx := "ch10", label := "6.1", omitted := false, subs := [] },
   { ctx := "ch10", label := "6.2", omitted := false, subs := [] },
   { ctx := "ch10", label := "6.3", omitted := false, subs := [] }]
def instr_223_defs : List String :=
  []
def instr_223_internalRefs : List (String × String × Nat) :=
  []
def instr_223_externalRefs_0 : List (String × String × Nat) :=
  [("ch1:1.1", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.1", "the Constitution", 962), ("ch1:1.2", "ORD-II-2001", 101), ("ch1:1.2", "ACT-LXXI-1973", 102), ("ch1:1.2", "ACT-LXXI-1973", 102), ("ch2:1.2", "the Constitution", 962), ("ch2:2.4", "ACT-LXXI-1973", 102), ("ch2:2.5", "the Constitution", 962), ("ch2:2.5", "the Constitution", 962), ("ch2:2.7", "Civil Servants Ordinance, 1973", 962), ("ch2:2.9", "Civil Servants Ordinance, 1973", 962), ("ch2:2.11", "ACT-LXXI-1973", 102), ("ch2:2.13", "ACT-LXXI-1973", 102), ("ch2:2.15", "ACT-LXXI-1973", 102), ("ch2:3.1", "ACT-LXXI-1973", 102), ("ch2:3.1", "ACT-LXXI-1973", 102), ("ch2:3.2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch2:4.10", "the Constitution", 962), ("ch3:1.5", "ACT-XIX-1974", 51), ("ch3:2.1", "ACT-LXXI-1973", 102), ("ch3:2.3", "ACT-LXXI-1973", 102), ("ch3:2.5", "ORD-XLV-1977", 257), ("ch3:4.4", "ACT-LXXI-1973", 102), ("ch3:4.6", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "ICT Rights of Persons with Disability Act, 2020", 962), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "the Constitution", 962), ("ch3:4.11", "ACT-XLV-1860", 652), ("ch3:4.11", "ACT-XXXIII-2017", 197), ("ch3:4.11", "ORD-XL-1981", 178), ("ch3:4.11", "Disable Persons (Employment and Rehabilitation) Ordinance, 1981", 962), ("ch3:4.11", "ORD-XL-1981", 178), ("ch3:4.11", "ORD-XL-1981", 178), ("ch3:4.11", "ORD-XL-1981", 178), ("ch3:6.1", "ORD-XLV-1977", 257), ("ch3:6.1", "ORD-XLV-1977", 257), ("ch3:6.1", "ACT-II-1951", 591), ("ch3:6.1", "ACT-II-1951", 591), ("ch3:6.1", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:6.2", "FPSC Ordinance, 1977", 962), ("ch3:6.2", "Public Service Commission Ordinance, 1977", 962), ("ch3:6.2", "Companies Act 1984", 962), ("ch3:6.2", "the Constitution", 962), ("ch3:6.2", "the Constitution", 962), ("ch3:6.4", "ACT-LXXI-1973", 102), ("ch3:6.4", "Public Service Commission Ordinance, 1977", 962), ("ch3:6.4", "ACT-LXXI-1973", 102), ("ch3:6.5", "ORD-XLV-1977", 257), ("ch3:6.5", "ORD-XLV-1977", 257), ("ch3:6.5", "ORD-XLV-1977", 257), ("ch3:6.5", "ACT-XLV-1860", 652), ("ch3:6.5", "ORD-XLV-1977", 257), ("ch3:6.5", "ORD-XLV-1977", 257), ("ch3:7.1", "Federal Public Service Commission Act, 1973", 962), ("ch3:7.1", "Laws (Continuance in Force) Order, 1977", 962), ("ch3:7.1", "Federal Public Service Commission (Amendment) Act, 2006", 962), ("ch3:7.1", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch3:7.1", "ORD-XLV-1977", 257), ("ch3:7.1", "ORD-XLV-1977", 257)]
def instr_223_externalRefs_1 : List (String × String × Nat) :=
  [("ch3:7.1", "FPSC (Amendment) Ordinance, 2007", 962), ("ch3:7.1", "the Constitution", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009", 962), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009", 962), ("ch3:7.1", "the Constitution", 962), ("ch3:7.2", "Federal Public Service Commission (Composition and Condition of Service) Regulations, 1978", 962), ("ch3:7.2", "ORD-XLV-1977", 257), ("ch3:7.2", "ORD-XLV-1977", 257), ("ch3:7.3", "ORD-XLV-1977", 257), ("ch3:7.3", "ACT-LXXI-1973", 102), ("ch3:7.4", "ORD-XLV-1977", 257), ("ch3:7.4", "ORD-XLV-1977", 257), ("ch3:7.5", "ORD-XLV-1977", 257), ("ch3:8.2", "ACT-LXXI-1973", 102), ("ch3:8.3", "ACT-LXXI-1973", 102), ("ch3:8.3", "ACT-LXXI-1973", 102), ("ch3:8.3", "Service (Special Powers) Ordinance 2000", 962), ("ch3:8.3", "Removal from Service (Special Powers) Ordinance 2000", 962), ("ch3:9.11", "ACT-LXXI-1973", 102), ("ch3:9.11", "ACT-LXXI-1973", 102), ("ch4:1.1", "ACT-LXXI-1973", 102), ("ch4:1.1", "ACT-XXV-1934", 240), ("ch4:1.1", "Workman's Compensation Act, 1923", 962), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "the Constitution", 962), ("ch4:1.1", "ACT-XII-1966", 226), ("ch4:1.1", "ACT-II-1969", 247), ("ch4:1.1", "ACT-LXX-1973", 805), ("ch4:1.1", "Civil Servants Ordinance, 1973", 962), ("ch4:1.2", "ACT-LXXI-1973", 102), ("ch4:1.2", "ACT-LXXI-1973", 102), ("ch4:1.4", "ACT-LXXI-1973", 102), ("ch4:2.1", "ACT-LXXI-1973", 102), ("ch4:2.2", "FPSC Ordinance, 1977", 962), ("ch4:2.2", "ACT-LXXI-1973", 102), ("ch4:2.3", "ACT-LXXI-1973", 102), ("ch4:4.1", "ACT-LXXI-1973", 102), ("ch4:5.1", "ACT-LXXI-1973", 102), ("ch4:5.3", "ACT-LXXI-1973", 102), ("ch4:9.1", "ACT-LXXI-1973", 102), ("ch5:1", "ACT-LXXI-1973", 102), ("ch5:4.1", "ACT-LXXI-1973", 102), ("ch5:4.1", "ACT-LXXI-1973", 102), ("ch6:1.10", "ACT-LXXI-1973", 102), ("ch6:2.1", "ACT-LXXI-1973", 102), ("ch6:3.1", "the Constitution", 962), ("ch6:7.1", "the Constitution", 962), ("ch6:8.4", "ACT-LXXI-1973", 102), ("ch6:9.1", "ACT-LXXI-1973", 102), ("ch6:12.3", "ACT-LXXI-1973", 102), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.3", "the Constitution", 962), ("ch6:12.5", "ACT-LXXI-1973", 102), ("ch6:12.5", "ACT-LXXI-1973", 102), ("ch6:12.5", "ACT-LXXI-1973", 102), ("ch6:12.5", "the Constitution", 962), ("ch6:12.5", "the Constitution", 962), ("ch6:12.5", "the Constitution", 962), ("ch6:12.5", "ACT-LXXI-1973", 102), ("ch6:12.5", "ACT-LXXI-1973", 102), ("ch7:1.1", "ACT-LXXI-1973", 102), ("ch7:1.1", "ACT-LXXI-1973", 102), ("ch7:1.2", "ACT-LXXI-1973", 102), ("ch7:1.2", "ACT-LXXI-1973", 102), ("ch7:1.2", "Civil Servants Ordinance, 1973", 962), ("ch7:1.2", "ACT-LXXI-1973", 102), ("ch7:1.3", "ACT-LXXI-1973", 102), ("ch7:1.6", "ACT-LXXI-1973", 102), ("ch7:1.6", "ACT-LXXI-1973", 102), ("ch7:1.6", "ACT-LXXI-1973", 102), ("ch7:2.3", "ACT-LXXI-1973", 102), ("ch7:2.3", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch7:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("ch7:3", "ACT-LXXI-1973", 102), ("ch7:3", "ORD-XVIII-1999", 484), ("ch7:3", "ORD-XVIII-1999", 484), ("ch7:3", "National Reconciliation Ordinance, 2007", 962), ("ch7:3", "ORD-XVIII-1999", 484), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:6.3", "ACT-LXXI-1973", 102), ("ch7:7.16", "ACT-LXXI-1973", 102), ("ch7:10", "ORD-XCIX-2002", 528), ("ch7:10", "ORD-XCIX-2002", 528), ("ch7:10", "National School of Public Policy Service Regulations, 2014", 962), ("ch7:12.3", "the Constitution", 962)]
def instr_223_externalRefs_2 : List (String × String × Nat) :=
  [("ch7:12.3", "the Constitution", 962), ("ch7:14", "ACT-LXXI-1973", 102), ("ch8:1.1", "the Constitution", 962), ("ch8:1.1", "Government of India Act, 1919", 962), ("ch8:1.1", "Government of India Act, 1935", 962), ("ch8:1.1", "Cooperative Societies Act, 1912", 962), ("ch8:1.1", "Cooperative Societies Act, 1912", 962), ("ch8:1.1", "Trade Union Act, 1926", 962), ("ch8:2.4", "the Constitution", 962), ("ch8:4.3", "ACT-VII-1947", 276), ("ch8:6.1", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("ch8:9.2", "ACT-XIX-1923", 565), ("ch8:12.2", "ACT-LIII-1952", 608), ("ch8:12.2", "ACT-LIII-1952", 608), ("ch8:12.2", "ACT-LIII-1952", 608), ("ch8:19.1", "the Constitution", 962), ("ch8:19.5", "Marriages (Prohibition of Wasteful Expenses) Act, 1997", 962), ("ch8:20.1", "ACT-V-1908", 108), ("ch8:20.1", "ACT-XLV-1860", 652), ("ch8:25.2", "ACT-LXXI-1973", 102), ("ch8:25.2", "ACT-LXXI-1973", 102), ("ch8:28.1", "PO-4-1979", 726), ("ch8:28.7", "the Constitution", 962), ("ch8:29.2", "Sindh Maintenance of Public Safety Act, 1948", 962), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-V-1898", 109), ("ch8:31.1", "ACT-XLV-1860", 652), ("ch8:31.1", "ACT-V-1898", 109), ("ch8:32.2", "ACT-V-1898", 109), ("ch8:32.2", "ACT-XLV-1860", 652), ("ch8:32.3", "ACT-V-1898", 109), ("ch8:32.3", "ACT-V-1898", 109), ("ch8:32.3", "ACT-V-1898", 109), ("ch8:33.1", "ACT-V-1898", 109), ("ch8:33.1", "ACT-V-1861", 689), ("ch8:33.1", "ACT-XLV-1860", 652), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("ch8:33.1", "ACT-V-1861", 689), ("ch8:33.1", "FIA (Amendment) Ordinance 2002", 962), ("ch8:33.1", "ACT-V-1861", 689), ("ch8:33.1", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("ch8:33.1", "ACT-XLV-1860", 652), ("ch8:33.1", "ACT-XXXI-1946", 279), ("ch8:33.1", "ACT-II-1947", 706), ("ch8:33.1", "ACT-VII-1947", 276), ("ch8:33.1", "ACT-XXXIX-1950", 332), ("ch8:33.1", "ORD-LVII-1962", 49), ("ch8:33.1", "ORD-XX-1965", 583), ("ch8:33.1", "ACT-IV-1969", 150), ("ch8:33.1", "Foreign Exchange Repatriation Regulation, 1972", 962), ("ch8:33.1", "Foreign Assets (Declaration) Regulation 1972", 962), ("ch8:33.1", "ACT-LXVIII-1973", 310), ("ch8:33.1", "ACT-XIX-1974", 51), ("ch8:33.1", "ACT-XX-1974", 675), ("ch8:33.1", "ACT-XXXI-1976", 191), ("ch8:33.1", "ORD-XVIII-1979", 202), ("ch8:33.1", "Pakistan (Control) Ordinance, 1981", 962), ("ch8:33.1", "ACT-XXVII-1997", 25), ("ch8:33.1", "Prevention & Control of Human Trafficking Ordinance 2002", 962), ("ch8:33.1", "ACT-XVII-1996", 665), ("ch8:33.1", "National Database and Registration Authority Ordinance, 2002", 962)]
def instr_223_externalRefs_3 : List (String × String × Nat) :=
  [("ch8:33.1", "Electronic Transmission Ordinance, 2002", 962), ("ch8:33.1", "ORD-XXXIV-1962", 128), ("ch8:33.1", "ACT-IX-1910", 198), ("ch8:34", "Companies Ordinance 1984", 962), ("ch8:34", "ACT-V-1898", 109), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("ch8:34", "ORD-VII-1970", 80), ("ch8:34", "ACT-XXXIX-1952", 584), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-V-1908", 108), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "ACT-V-1898", 109), ("ch8:34", "PO-X-1984", 755), ("ch8:34", "ACT-LXXI-1973", 102), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:34", "National Accountability Bureau (Second Amendment) Ordinance, 2000", 962), ("ch8:34", "Ehtesab Act, 1997", 962), ("ch8:34", "Ehtesab Act 1997", 962), ("ch8:34", "Ehtesab act, 1997", 962), ("ch8:34", "ACT-XLV-1860", 652), ("ch8:35.1", "ACT-LXXI-1973", 102), ("ch8:35.1", "ACT-LXXI-1973", 102), ("ch8:35.1", "ACT-LXXI-1973", 102), ("ch8:35.2", "ACT-LXXI-1973", 102), ("ch8:35.2", "ACT-LXXI-1973", 102), ("ch8:35.2", "ACT-LXXI-1973", 102), ("ch8:35.2", "Essential Services Maintenance Act 1952", 962), ("ch8:36", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch8:36", "Service (Special Powers) Ordinance, 2000", 962), ("ch9:1.1", "ACT-LXXI-1973", 102), ("ch9:1.1", "ACT-LXXI-1973", 102), ("ch9:1.4", "Essential Services (Maintenance) Act, 1952", 962), ("ch9:5.4", "ACT-LXXI-1973", 102), ("ch9:5.4", "ACT-LXXI-1973", 102), ("ch9:6.1", "ACT-XII-1966", 226), ("ch9:6.1", "the Constitution", 962), ("ch9:6.2", "ACT-XII-1966", 226), ("ch9:8.2", "ACT-LXXI-1973", 102), ("ch9:8.2", "ACT-LXXI-1973", 102), ("ch9:10.4", "ACT-LXXI-1973", 102), ("ch9:10.4", "ACT-LXXI-1973", 102), ("ch9:10.7", "Pakistan Essential Service (Maintenance) Act, 1952", 962), ("ch10:1.1", "ACT-LXXI-1973", 102), ("ch10:1.1", "ACT-LXXI-1973", 102), ("ch10:1.2", "Removal from Service (Special Powers) Ordinance, 2000", 962), ("ch10:4", "ACT-LXX-1973", 805), ("ch10:4", "ACT-LXXI-1973", 102), ("ch10:4", "Civil Servants Ordinance, 1973", 962), ("ch10:4", "ACT-V-1908", 108), ("ch10:4", "ACT-IX-1908", 431), ("ch10:4", "Service Tribunals Ordinance, 1973", 962), ("ch10:5.1", "ACT-LXX-1973", 805), ("ch10:5.1", "ACT-LXX-1973", 805), ("ch10:6.1", "ACT-LXX-1973", 805), ("ch10:6.3", "ACT-XLV-1860", 652), ("ch10:6.3", "(Validation of Rules) Ordinance, 2001", 962), ("ch10:6.3", "ACT-XLV-1860", 652), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "ACT-LXXI-1973", 102), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "(Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "ACT-LXXI-1973", 102), ("ch10:6.3", "(Special Powers) Ordinance, 2000", 962), ("ch10:6.3", "Commission Ordinance, 1977", 962), ("ch10:6.3", "Tribunals Act, 1973", 962)]
def instr_223_externalRefs : List (String × String × Nat) :=
  instr_223_externalRefs_0 ++ (instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3)))
def instr_223_defRefs : List (String × String × Nat) :=
  []
def instr_223 : Instr :=
  { code := "PK-UNDATED-ESTACODE",
    title := "Estacode",
    year := 0,
    sections := instr_223_sections,
    defs := instr_223_defs,
    internalRefs := instr_223_internalRefs,
    externalRefs := instr_223_externalRefs,
    defRefs := instr_223_defRefs }
theorem instr_223_internal : internalFaults instr_223 = [] := by decide +kernel
theorem instr_223_omitted : omittedRefFaults instr_223 = [] := by decide +kernel
def instr_223_external_expected_0 : List (String × String) :=
  [("ch1:1.1", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch1:1.1", "the Constitution"), ("ch2:1.2", "the Constitution"), ("ch2:2.5", "the Constitution"), ("ch2:2.5", "the Constitution"), ("ch2:2.7", "Civil Servants Ordinance, 1973"), ("ch2:2.9", "Civil Servants Ordinance, 1973"), ("ch2:3.2", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch2:4.10", "the Constitution"), ("ch3:4.6", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "ICT Rights of Persons with Disability Act, 2020"), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:4.11", "the Constitution"), ("ch3:4.11", "the Constitution"), ("ch3:4.11", "the Constitution"), ("ch3:4.11", "Disable Persons (Employment and Rehabilitation) Ordinance, 1981"), ("ch3:6.1", "the Constitution of the Islamic Republic of Pakistan"), ("ch3:6.2", "FPSC Ordinance, 1977"), ("ch3:6.2", "Public Service Commission Ordinance, 1977"), ("ch3:6.2", "Companies Act 1984"), ("ch3:6.2", "the Constitution"), ("ch3:6.2", "the Constitution"), ("ch3:6.4", "Public Service Commission Ordinance, 1977"), ("ch3:7.1", "Federal Public Service Commission Act, 1973"), ("ch3:7.1", "Laws (Continuance in Force) Order, 1977"), ("ch3:7.1", "Federal Public Service Commission (Amendment) Act, 2006"), ("ch3:7.1", "the Constitution of the Islamic Republic of Pakistan")]
theorem instr_223_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_223_externalRefs_0, []⟩ = instr_223_external_expected_0 := by decide +kernel
def instr_223_external_expected_1 : List (String × String) :=
  [("ch3:7.1", "FPSC (Amendment) Ordinance, 2007"), ("ch3:7.1", "the Constitution"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2007"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009"), ("ch3:7.1", "FPSC (Amendment) Ordinance, 2009"), ("ch3:7.1", "the Constitution"), ("ch3:7.2", "Federal Public Service Commission (Composition and Condition of Service) Regulations, 1978"), ("ch3:8.3", "Service (Special Powers) Ordinance 2000"), ("ch3:8.3", "Removal from Service (Special Powers) Ordinance 2000"), ("ch4:1.1", "Workman's Compensation Act, 1923"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "the Constitution"), ("ch4:1.1", "Civil Servants Ordinance, 1973"), ("ch4:2.2", "FPSC Ordinance, 1977"), ("ch6:3.1", "the Constitution"), ("ch6:7.1", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.3", "the Constitution"), ("ch6:12.5", "the Constitution"), ("ch6:12.5", "the Constitution"), ("ch6:12.5", "the Constitution"), ("ch7:1.2", "Civil Servants Ordinance, 1973"), ("ch7:2.3", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch7:3", "the Constitution of the Islamic Republic of Pakistan"), ("ch7:3", "National Reconciliation Ordinance, 2007"), ("ch7:10", "National School of Public Policy Service Regulations, 2014"), ("ch7:12.3", "the Constitution")]
theorem instr_223_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_223_externalRefs_1, []⟩ = instr_223_external_expected_1 := by decide +kernel
def instr_223_external_expected_2 : List (String × String) :=
  [("ch7:12.3", "the Constitution"), ("ch8:1.1", "the Constitution"), ("ch8:1.1", "Government of India Act, 1919"), ("ch8:1.1", "Government of India Act, 1935"), ("ch8:1.1", "Cooperative Societies Act, 1912"), ("ch8:1.1", "Cooperative Societies Act, 1912"), ("ch8:1.1", "Trade Union Act, 1926"), ("ch8:2.4", "the Constitution"), ("ch8:6.1", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("ch8:19.1", "the Constitution"), ("ch8:19.5", "Marriages (Prohibition of Wasteful Expenses) Act, 1997"), ("ch8:28.7", "the Constitution"), ("ch8:29.2", "Sindh Maintenance of Public Safety Act, 1948"), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("ch8:33.1", "FIA (Amendment) Ordinance 2002"), ("ch8:33.1", "Pakistan Special Police Establishment Ordinance, 1948"), ("ch8:33.1", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("ch8:33.1", "Foreign Exchange Repatriation Regulation, 1972"), ("ch8:33.1", "Foreign Assets (Declaration) Regulation 1972"), ("ch8:33.1", "Pakistan (Control) Ordinance, 1981"), ("ch8:33.1", "Prevention & Control of Human Trafficking Ordinance 2002"), ("ch8:33.1", "National Database and Registration Authority Ordinance, 2002")]
theorem instr_223_external_2 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_223_externalRefs_2, []⟩ = instr_223_external_expected_2 := by decide +kernel
def instr_223_external_expected_3 : List (String × String) :=
  [("ch8:33.1", "Electronic Transmission Ordinance, 2002"), ("ch8:34", "Companies Ordinance 1984"), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("ch8:34", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("ch8:34", "National Accountability Bureau (Second Amendment) Ordinance, 2000"), ("ch8:34", "Ehtesab Act, 1997"), ("ch8:34", "Ehtesab Act 1997"), ("ch8:34", "Ehtesab act, 1997"), ("ch8:35.2", "Essential Services Maintenance Act 1952"), ("ch8:36", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch8:36", "Service (Special Powers) Ordinance, 2000"), ("ch9:1.4", "Essential Services (Maintenance) Act, 1952"), ("ch9:6.1", "the Constitution"), ("ch9:10.7", "Pakistan Essential Service (Maintenance) Act, 1952"), ("ch10:1.2", "Removal from Service (Special Powers) Ordinance, 2000"), ("ch10:4", "Civil Servants Ordinance, 1973"), ("ch10:4", "Service Tribunals Ordinance, 1973"), ("ch10:6.3", "(Validation of Rules) Ordinance, 2001"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "(Special Powers) Ordinance, 2000"), ("ch10:6.3", "Removal From Service (Special Powers) Ordinance, 2000"), ("ch10:6.3", "(Special Powers) Ordinance, 2000"), ("ch10:6.3", "Commission Ordinance, 1977"), ("ch10:6.3", "Tribunals Act, 1973")]
theorem instr_223_external_3 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_223_externalRefs_3, []⟩ = instr_223_external_expected_3 := by decide +kernel
theorem instr_223_external : externalFaults statuteIndex instr_223 = instr_223_external_expected_0 ++ (instr_223_external_expected_1 ++ (instr_223_external_expected_2 ++ (instr_223_external_expected_3))) :=
  ((splitExternal statuteIndex instr_223 instr_223_externalRefs_0 (instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3))) rfl).trans
    (appEq instr_223_external_0 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_223_externalRefs_1 ++ (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3)), []⟩) instr_223_externalRefs_1 (instr_223_externalRefs_2 ++ (instr_223_externalRefs_3)) rfl).trans
    (appEq instr_223_external_1 ((splitExternal statuteIndex (⟨"", "", 0, [], [], [], instr_223_externalRefs_2 ++ (instr_223_externalRefs_3), []⟩) instr_223_externalRefs_2 (instr_223_externalRefs_3) rfl).trans
    (appEq instr_223_external_2 instr_223_external_3))))))
theorem instr_223_defrefs : defRefFaults instr_223 = [] := by decide +kernel

-- ACT-XIV-1975: Evacuee Property and Displaced Persons Laws (Repeal) Act, 1975
def instr_224_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_224_defs : List String :=
  []
def instr_224_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1)]
def instr_224_externalRefs : List (String × String × Nat) :=
  [("body:2", "Registration of Claims (Displaced Persons) Act, 1956", 962), ("body:2", "Pakistan Rehabilitation Act, 1956", 962), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:2", "Scrutiny of Claims (Evacuee Property) Regulation, 1961", 962), ("body:2", "Price of Evacuee Property and Public Dues (Recovery) Regulation, 1971", 962), ("body:3", "Land Reforms Regulation, 1972", 962), ("body:3", "Land Reforms Regulation, 1972", 962)]
def instr_224_defRefs : List (String × String × Nat) :=
  []
def instr_224 : Instr :=
  { code := "ACT-XIV-1975",
    title := "Evacuee Property and Displaced Persons Laws (Repeal) Act, 1975",
    year := 1975,
    sections := instr_224_sections,
    defs := instr_224_defs,
    internalRefs := instr_224_internalRefs,
    externalRefs := instr_224_externalRefs,
    defRefs := instr_224_defRefs }
theorem instr_224_internal : internalFaults instr_224 = [] := by decide +kernel
theorem instr_224_omitted : omittedRefFaults instr_224 = [] := by decide +kernel
theorem instr_224_external : externalFaults statuteIndex instr_224 = [("body:2", "Registration of Claims (Displaced Persons) Act, 1956"), ("body:2", "Pakistan Rehabilitation Act, 1956"), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958"), ("body:2", "Scrutiny of Claims (Evacuee Property) Regulation, 1961"), ("body:2", "Price of Evacuee Property and Public Dues (Recovery) Regulation, 1971"), ("body:3", "Land Reforms Regulation, 1972"), ("body:3", "Land Reforms Regulation, 1972")] := by decide +kernel
theorem instr_224_defrefs : defRefFaults instr_224 = [] := by decide +kernel

-- ACT-XIII-1975: Evacuee Trust Properties (Management and Disposal) Act, 1975
def instr_225_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "def:Act", "def:Board", "def:Chairman", "def:member", "def:public dues", "def:regulations", "def:rules", "def:rural area", "def:scheme", "def:Secretary", "def:urban area"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := true, subs := [] }]
def instr_225_defs : List String :=
  ["Act", "Board", "Chairman", "member", "public dues", "regulations", "rules", "rural area", "scheme", "Secretary", "urban area"]
def instr_225_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:7", "8", 7), ("body:19", "16", 15), ("body:19", "17", 16), ("body:20", "16", 15), ("body:26", "16", 15), ("body:26", "17", 16)]
def instr_225_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Disabled Persons (Land Settlement) Act, 1958", 962), ("body:2", "Registration of Claims (Displaced Persons) Act, 1956", 962), ("body:2", "Pakistan Rehabilitation Act, 1956", 962), ("body:2", "Pakistan Administration of Evacuee Property Act, 1957", 962), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:13", "ACT-XLV-1860", 652), ("body:19", "ACT-IX-1908", 431), ("body:21", "ACT-V-1908", 108), ("body:21", "ACT-V-1898", 109), ("body:21", "ACT-XLV-1860", 652)]
def instr_225_defRefs : List (String × String × Nat) :=
  []
def instr_225 : Instr :=
  { code := "ACT-XIII-1975",
    title := "Evacuee Trust Properties (Management and Disposal) Act, 1975",
    year := 1975,
    sections := instr_225_sections,
    defs := instr_225_defs,
    internalRefs := instr_225_internalRefs,
    externalRefs := instr_225_externalRefs,
    defRefs := instr_225_defRefs }
theorem instr_225_internal : internalFaults instr_225 = [] := by decide +kernel
theorem instr_225_omitted : omittedRefFaults instr_225 = [] := by decide +kernel
theorem instr_225_external : externalFaults statuteIndex instr_225 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Disabled Persons (Land Settlement) Act, 1958"), ("body:2", "Registration of Claims (Displaced Persons) Act, 1956"), ("body:2", "Pakistan Rehabilitation Act, 1956"), ("body:2", "Pakistan Administration of Evacuee Property Act, 1957"), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958")] := by decide +kernel
theorem instr_225_defrefs : defRefFaults instr_225 = [] := by decide +kernel

-- ORD-XI-1983: Ex-Employees of the Former Government of East Pakistan (Appointment to Federal Posts) Ordinance, 1983.
def instr_226_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:employee", "def:former post", "def:Grade", "def:post"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_226_defs : List String :=
  ["employee", "former post", "Grade", "post"]
def instr_226_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2)]
def instr_226_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 102)]
def instr_226_defRefs : List (String × String × Nat) :=
  []
def instr_226 : Instr :=
  { code := "ORD-XI-1983",
    title := "Ex-Employees of the Former Government of East Pakistan (Appointment to Federal Posts) Ordinance, 1983.",
    year := 1983,
    sections := instr_226_sections,
    defs := instr_226_defs,
    internalRefs := instr_226_internalRefs,
    externalRefs := instr_226_externalRefs,
    defRefs := instr_226_defRefs }
theorem instr_226_internal : internalFaults instr_226 = [] := by decide +kernel
theorem instr_226_omitted : omittedRefFaults instr_226 = [] := by decide +kernel
theorem instr_226_external : externalFaults statuteIndex instr_226 = [] := by decide +kernel
theorem instr_226_defrefs : defRefFaults instr_226 = [] := by decide +kernel

-- ACT-XII-1966: Ex-Government Servants (Employment with Foreign Governments) (Prohibition) Act, 1966
def instr_227_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:ex-Government servant", "def:foreign agency", "def:foreign Government"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_227_defs : List String :=
  ["ex-Government servant", "foreign agency", "foreign Government"]
def instr_227_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_227_externalRefs : List (String × String × Nat) :=
  []
def instr_227_defRefs : List (String × String × Nat) :=
  []
def instr_227 : Instr :=
  { code := "ACT-XII-1966",
    title := "Ex-Government Servants (Employment with Foreign Governments) (Prohibition) Act, 1966",
    year := 1966,
    sections := instr_227_sections,
    defs := instr_227_defs,
    internalRefs := instr_227_internalRefs,
    externalRefs := instr_227_externalRefs,
    defRefs := instr_227_defRefs }
theorem instr_227_internal : internalFaults instr_227 = [] := by decide +kernel
theorem instr_227_omitted : omittedRefFaults instr_227 = [] := by decide +kernel
theorem instr_227_external : externalFaults statuteIndex instr_227 = [] := by decide +kernel
theorem instr_227_defrefs : defRefFaults instr_227 = [] := by decide +kernel

-- ACT-XVI-1863: Excise (Spirits) Act, 1863
def instr_228_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_228_defs : List String :=
  []
def instr_228_internalRefs : List (String × String × Nat) :=
  [("body:2", "1", 0), ("body:9", "3", 2), ("body:9", "4", 3), ("body:9", "3", 2), ("body:9", "4", 3)]
def instr_228_externalRefs : List (String × String × Nat) :=
  []
def instr_228_defRefs : List (String × String × Nat) :=
  []
def instr_228 : Instr :=
  { code := "ACT-XVI-1863",
    title := "Excise (Spirits) Act, 1863",
    year := 1863,
    sections := instr_228_sections,
    defs := instr_228_defs,
    internalRefs := instr_228_internalRefs,
    externalRefs := instr_228_externalRefs,
    defRefs := instr_228_defRefs }
theorem instr_228_internal : internalFaults instr_228 = [] := by decide +kernel
theorem instr_228_omitted : omittedRefFaults instr_228 = [] := by decide +kernel
theorem instr_228_external : externalFaults statuteIndex instr_228 = [] := by decide +kernel
theorem instr_228_defrefs : defRefFaults instr_228 = [] := by decide +kernel

-- ACT-VIII-1967: Excise Duty on Minerals (Labour Welfare) Act, 1967
def instr_229_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Commissioner", "def:Fund", "def:Housing Board", "def:Miners Welfare Board", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "cl:(e)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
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
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] }]
def instr_229_defs : List String :=
  ["Commissioner", "Fund", "Housing Board", "Miners Welfare Board", "prescribed"]
def instr_229_internalRefs : List (String × String × Nat) :=
  [("body:2", "9", 8), ("body:2", "4", 3), ("body:2", "6", 5), ("body:2", "8", 7), ("body:4", "3", 2), ("body:11", "3", 2), ("body:11", "5", 4)]
def instr_229_externalRefs : List (String × String × Nat) :=
  [("body:5", "Chartered Accountants Ordinance, 1961", 962), ("body:9", "ACT-XLV-1860", 652), ("body:12", "Coal Mines Labour Welfare Fund Act, 1947", 962)]
def instr_229_defRefs : List (String × String × Nat) :=
  []
def instr_229 : Instr :=
  { code := "ACT-VIII-1967",
    title := "Excise Duty on Minerals (Labour Welfare) Act, 1967",
    year := 1967,
    sections := instr_229_sections,
    defs := instr_229_defs,
    internalRefs := instr_229_internalRefs,
    externalRefs := instr_229_externalRefs,
    defRefs := instr_229_defRefs }
theorem instr_229_internal : internalFaults instr_229 = [] := by decide +kernel
theorem instr_229_omitted : omittedRefFaults instr_229 = [] := by decide +kernel
theorem instr_229_external : externalFaults statuteIndex instr_229 = [("body:5", "Chartered Accountants Ordinance, 1961"), ("body:12", "Coal Mines Labour Welfare Fund Act, 1947")] := by decide +kernel
theorem instr_229_defrefs : defRefFaults instr_229 = [] := by decide +kernel

-- ACT-XXXII-1975: Exclusive Fishery Zone (Regulation of Fishing) Act, 1975
def instr_230_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:fish", "def:Fishery Officer", "def:fishing", "def:fishing craft", "def:fishing gear", "def:licencing authority", "def:prescribed", "def:rules", "def:Zone"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] }]
def instr_230_defs : List String :=
  ["fish", "Fishery Officer", "fishing", "fishing craft", "fishing gear", "licencing authority", "prescribed", "rules", "Zone"]
def instr_230_internalRefs : List (String × String × Nat) :=
  [("body:12", "9", 8)]
def instr_230_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:8", "ACT-V-1898", 109), ("body:9", "ACT-V-1898", 109)]
def instr_230_defRefs : List (String × String × Nat) :=
  []
def instr_230 : Instr :=
  { code := "ACT-XXXII-1975",
    title := "Exclusive Fishery Zone (Regulation of Fishing) Act, 1975",
    year := 1975,
    sections := instr_230_sections,
    defs := instr_230_defs,
    internalRefs := instr_230_internalRefs,
    externalRefs := instr_230_externalRefs,
    defRefs := instr_230_defRefs }
theorem instr_230_internal : internalFaults instr_230 = [] := by decide +kernel
theorem instr_230_omitted : omittedRefFaults instr_230 = [] := by decide +kernel
theorem instr_230_external : externalFaults statuteIndex instr_230 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976")] := by decide +kernel
theorem instr_230_defrefs : defRefFaults instr_230 = [] := by decide +kernel

-- ORD-IX-1979: Execution of the Punishment of Whipping Ordinance, 1979
def instr_231_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:authorized medical officer"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] }]
def instr_231_defs : List String :=
  ["authorized medical officer"]
def instr_231_internalRefs : List (String × String × Nat) :=
  []
def instr_231_externalRefs : List (String × String × Nat) :=
  []
def instr_231_defRefs : List (String × String × Nat) :=
  []
def instr_231 : Instr :=
  { code := "ORD-IX-1979",
    title := "Execution of the Punishment of Whipping Ordinance, 1979",
    year := 1979,
    sections := instr_231_sections,
    defs := instr_231_defs,
    internalRefs := instr_231_internalRefs,
    externalRefs := instr_231_externalRefs,
    defRefs := instr_231_defRefs }
theorem instr_231_internal : internalFaults instr_231 = [] := by decide +kernel
theorem instr_231_omitted : omittedRefFaults instr_231 = [] := by decide +kernel
theorem instr_231_external : externalFaults statuteIndex instr_231 = [] := by decide +kernel
theorem instr_231_defrefs : defRefFaults instr_231 = [] := by decide +kernel

-- ORD-XLVI-1981: Exit from Pakistan (Control) Ordinance, 1981
def instr_232_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_232_defs : List String :=
  []
def instr_232_internalRefs : List (String × String × Nat) :=
  [("body:3", "2", 1), ("body:3", "2", 1), ("body:4", "2", 1)]
def instr_232_externalRefs : List (String × String × Nat) :=
  []
def instr_232_defRefs : List (String × String × Nat) :=
  []
def instr_232 : Instr :=
  { code := "ORD-XLVI-1981",
    title := "Exit from Pakistan (Control) Ordinance, 1981",
    year := 1981,
    sections := instr_232_sections,
    defs := instr_232_defs,
    internalRefs := instr_232_internalRefs,
    externalRefs := instr_232_externalRefs,
    defRefs := instr_232_defRefs }
theorem instr_232_internal : internalFaults instr_232 = [] := by decide +kernel
theorem instr_232_omitted : omittedRefFaults instr_232 = [] := by decide +kernel
theorem instr_232_external : externalFaults statuteIndex instr_232 = [] := by decide +kernel
theorem instr_232_defrefs : defRefFaults instr_232 = [] := by decide +kernel

-- ACT-VI-1908: Explosive Substances Act,1908
def instr_233_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] }]
def instr_233_defs : List String :=
  []
def instr_233_internalRefs : List (String × String × Nat) :=
  []
def instr_233_externalRefs : List (String × String × Nat) :=
  []
def instr_233_defRefs : List (String × String × Nat) :=
  []
def instr_233 : Instr :=
  { code := "ACT-VI-1908",
    title := "Explosive Substances Act,1908",
    year := 1908,
    sections := instr_233_sections,
    defs := instr_233_defs,
    internalRefs := instr_233_internalRefs,
    externalRefs := instr_233_externalRefs,
    defRefs := instr_233_defRefs }
theorem instr_233_internal : internalFaults instr_233 = [] := by decide +kernel
theorem instr_233_omitted : omittedRefFaults instr_233 = [] := by decide +kernel
theorem instr_233_external : externalFaults statuteIndex instr_233 = [] := by decide +kernel
theorem instr_233_defrefs : defRefFaults instr_233 = [] := by decide +kernel

-- ACT-IV-1884: Explosives Act, 1884
def instr_234_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(1A)", "ss:(1B)", "ss:(1C)", "ss:(1D)", "ss:(2)", "ss:(2A)", "ss:(2B)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "def:illegal activities", "def:deliberate explosion", "def:major violations", "def:malicious intent", "def:manufacture", "def:minor violations", "def:non-malicious intent", "def:vessel", "def:carriage", "def:import", "def:aircraft", "def:export", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5B", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9B", omitted := false, subs := [] },
   { ctx := "body", label := "9C", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_234_defs : List String :=
  ["illegal activities", "deliberate explosion", "major violations", "malicious intent", "manufacture", "minor violations", "non-malicious intent", "vessel", "carriage", "import", "aircraft", "export", "prescribed", "rules"]
def instr_234_internalRefs : List (String × String × Nat) :=
  [("body:6B", "5A", 5), ("body:9", "8", 11), ("body:9", "8", 11), ("body:9A", "9", 12), ("body:9A", "8", 11), ("body:9A", "9", 12), ("body:14", "8", 11), ("body:14", "9", 12), ("body:14", "9A", 13)]
def instr_234_externalRefs : List (String × String × Nat) :=
  [("body:5A", "ACT-VI-1908", 232), ("body:5B", "ACT-VI-1908", 232), ("body:5B", "ACT-XXVII-1997", 25), ("body:6", "ACT-IV-1969", 150), ("body:6A", "ACT-V-1898", 109), ("body:6B", "ACT-XXVII-1997", 25), ("body:7", "ACT-V-1898", 109), ("body:9", "ACT-V-1898", 109), ("body:9A", "ACT-V-1908", 108), ("body:9A", "ACT-XLV-1860", 652), ("body:12", "ACT-XLV-1860", 652), ("body:15", "ACT-XI-1878", 38), ("body:15", "ORD-XX-1965", 583)]
def instr_234_defRefs : List (String × String × Nat) :=
  []
def instr_234 : Instr :=
  { code := "ACT-IV-1884",
    title := "Explosives Act, 1884",
    year := 1884,
    sections := instr_234_sections,
    defs := instr_234_defs,
    internalRefs := instr_234_internalRefs,
    externalRefs := instr_234_externalRefs,
    defRefs := instr_234_defRefs }
theorem instr_234_internal : internalFaults instr_234 = [] := by decide +kernel
theorem instr_234_omitted : omittedRefFaults instr_234 = [] := by decide +kernel
theorem instr_234_external : externalFaults statuteIndex instr_234 = [] := by decide +kernel
theorem instr_234_defrefs : defRefFaults instr_234 = [] := by decide +kernel

-- ACT-V-2004: Export Control on Goods, Technologies, Material and Equipment related to nuclear and Biological Weapons and their Delivery Systems Act, 2004
def instr_235_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "def:basic scientific research", "def:biological weapon", "def:delivery system", "def:development", "def:equipment", "def:export", "def:goods", "def:material", "def:nuclear weapon", "def:re-export", "def:services", "def:technology", "def:transit", "def:transshipment"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_235_defs : List String :=
  ["basic scientific research", "biological weapon", "delivery system", "development", "equipment", "export", "goods", "material", "nuclear weapon", "re-export", "services", "technology", "transit", "transshipment"]
def instr_235_internalRefs : List (String × String × Nat) :=
  []
def instr_235_externalRefs : List (String × String × Nat) :=
  []
def instr_235_defRefs : List (String × String × Nat) :=
  []
def instr_235 : Instr :=
  { code := "ACT-V-2004",
    title := "Export Control on Goods, Technologies, Material and Equipment related to nuclear and Biological Weapons and their Delivery Systems Act, 2004",
    year := 2004,
    sections := instr_235_sections,
    defs := instr_235_defs,
    internalRefs := instr_235_internalRefs,
    externalRefs := instr_235_externalRefs,
    defRefs := instr_235_defRefs }
theorem instr_235_internal : internalFaults instr_235 = [] := by decide +kernel
theorem instr_235_omitted : omittedRefFaults instr_235 = [] := by decide +kernel
theorem instr_235_external : externalFaults statuteIndex instr_235 = [] := by decide +kernel
theorem instr_235_defrefs : defRefFaults instr_235 = [] := by decide +kernel

-- ACT-VI-1999: Export Development Fund Act, 1999
def instr_236_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Board", "def:Chairman", "def:Fund", "def:member", "def:prescribed", "def:Secretary"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_236_defs : List String :=
  ["Board", "Chairman", "Fund", "member", "prescribed", "Secretary"]
def instr_236_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 5), ("body:2", "3", 2), ("body:20", "18", 18)]
def instr_236_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-2019-2", 743), ("body:21", "ACT-XLV-1860", 652)]
def instr_236_defRefs : List (String × String × Nat) :=
  []
def instr_236 : Instr :=
  { code := "ACT-VI-1999",
    title := "Export Development Fund Act, 1999",
    year := 1999,
    sections := instr_236_sections,
    defs := instr_236_defs,
    internalRefs := instr_236_internalRefs,
    externalRefs := instr_236_externalRefs,
    defRefs := instr_236_defRefs }
theorem instr_236_internal : internalFaults instr_236 = [] := by decide +kernel
theorem instr_236_omitted : omittedRefFaults instr_236 = [] := by decide +kernel
theorem instr_236_external : externalFaults statuteIndex instr_236 = [] := by decide +kernel
theorem instr_236_defrefs : defRefFaults instr_236 = [] := by decide +kernel

-- ORD-IV-1980: Export Processing Zones Authority Ordinance, 1980
def instr_237_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "def:Authority", "def:Board", "def:bonded area", "def:Chairman", "def:Export Processing Zone developer and operator", "def:industrial undertaking", "def:investor", "def:prescribed", "def:rules", "def:tariff area", "def:Zone"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "9A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_237_defs : List String :=
  ["Authority", "Board", "bonded area", "Chairman", "Export Processing Zone developer and operator", "industrial undertaking", "investor", "prescribed", "rules", "tariff area", "Zone"]
def instr_237_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "5", 4), ("body:24", "10", 10)]
def instr_237_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:14", "ACT-I-1894", 409), ("body:14", "ACT-I-1894", 409), ("body:16", "ACT-XLV-1860", 652), ("body:20", "ACT-IX-1914", 436), ("body:24", "ACT-X-1940", 33)]
def instr_237_defRefs : List (String × String × Nat) :=
  []
def instr_237 : Instr :=
  { code := "ORD-IV-1980",
    title := "Export Processing Zones Authority Ordinance, 1980",
    year := 1980,
    sections := instr_237_sections,
    defs := instr_237_defs,
    internalRefs := instr_237_internalRefs,
    externalRefs := instr_237_externalRefs,
    defRefs := instr_237_defRefs }
theorem instr_237_internal : internalFaults instr_237 = [] := by decide +kernel
theorem instr_237_omitted : omittedRefFaults instr_237 = [] := by decide +kernel
theorem instr_237_external : externalFaults statuteIndex instr_237 = [] := by decide +kernel
theorem instr_237_defrefs : defRefFaults instr_237 = [] := by decide +kernel

end PkLaw.Gen
