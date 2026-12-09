-- shard-weight: 89849 heavy=false
-- Generated shard pk-acts-04 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XIX-2017, ACT-XII-1968, ACT-XIX-2010, ORD-XXXI-1971, ACT-XXX-2017, ORD-XXXVIII-2000, ACT-XI-2018, ORD-XLIV-1961, ORD-V-2003, ACT-IX-1872, ORD-XXXII-1965, ACT-XXV-1997, ORD-XXIV-2001, ACT-LII-1976, ORD-XXXIV-1960, ORD-XXXIV-1962, ORD-L-2000, ACT-IX-2018, ACT-XXXII-2016, ORD-XIII-1978, ACT-XIV-1966, ACT-XVII-2017, ACT-XXXVIII-1957, ACT-XIV-1923, ACT-XXIII-1918, ORD-II-1944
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

-- ACT-XIX-2017: Companies Act, 2017
def instr_114_sections_0 : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(d)", "expl", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "ss:(33)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)", "ss:(42)", "ss:(43)", "ss:(44)", "ss:(45)", "ss:(46)", "ss:(47)", "ss:(48)", "ss:(49)", "ss:(50)", "ss:(51)", "ss:(52)", "ss:(53)", "ss:(54)", "ss:(55)", "ss:(56)", "ss:(57)", "ss:(58)", "ss:(59)", "ss:(60)", "ss:(61)", "ss:(62)", "ss:(63)", "ss:(64)", "ss:(65)", "ss:(66)", "ss:(67)", "ss:(67A)", "ss:(68)", "ss:(69)", "ss:(70)", "ss:(71)", "ss:(72)", "ss:(73)", "ss:(74)", "def:alteration", "def:articles", "def:associated undertakings", "def:nominal capital", "def:banking company", "def:beneficial ownership of shareholders or officer of a company", "def:son", "def:daughter", "def:minor", "def:corporation", "def:book or paper", "def:books of account", "def:chief financial officer", "def:company", "def:company law", "def:company limited by guarantee", "def:company limited by shares", "def:company secretary", "def:Court", "def:debenture", "def:director", "def:document", "def:e-service", "def:electronic document", "def:employees' stock option", "def:expert", "def:financial institution", "def:foreign company", "def:Government", "def:holding company", "def:listed company", "def:listed securities", "def:memorandum", "def:mortgage or charge", "def:net worth", "def:notification", "def:officer", "def:ordinary resolution", "def:postal ballot", "def:prescribed", "def:private company", "def:promoter", "def:public company", "def:public interest company", "def:public sector company", "def:redeemable capital", "def:register of companies", "def:registrar", "def:regulations", "def:rules", "def:securities", "def:securities exchange", "def:share", "def:Shariah compliant company", "def:single member company", "def:special resolution", "def:specified", "def:startup company", "def:Table", "def:turnover", "def:unlimited company", "def:valuer", "def:voting right"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)", "ss:(10)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(e)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := true, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "scl:(i)", "scl:(ii)", "expl", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(h)", "prov", "ss:(6)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "60A", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(l)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "prov", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "83A", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "prov", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(12)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "111", omitted := false, subs := [] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "113", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "115", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "123A", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(7)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "141", omitted := false, subs := [] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "146", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "150", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "152", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "153", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "158", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "163", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "165", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "167", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "168", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "169", omitted := false, subs := [] },
   { ctx := "body", label := "170", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "171", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "173", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "174", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "177", omitted := false, subs := [] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "179", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "180", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "181", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "182", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "183", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov", "cl:(j)", "cl:(k)", "cl:(l)", "scl:(ii)", "scl:(iii)", "cl:(m)", "cl:(n)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "184", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "186", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "187", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "188", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "189", omitted := false, subs := [] },
   { ctx := "body", label := "190", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "191", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "192", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "193", omitted := false, subs := [] },
   { ctx := "body", label := "194", omitted := false, subs := [] },
   { ctx := "body", label := "195", omitted := false, subs := [] },
   { ctx := "body", label := "196", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "197", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "198", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "199", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "200", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "201", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "202", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "203", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "204", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "205", omitted := false, subs := ["ss:(1)", "prov", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "206", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "207", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "208", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "209", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "210", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "211", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "212", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "213", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "214", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "215", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "216", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "217", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_114_sections_1 : List Section :=
  [{ ctx := "body", label := "218", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "219", omitted := false, subs := [] },
   { ctx := "body", label := "220", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "ss:(7)"] },
   { ctx := "body", label := "221", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "222", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "223", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "224", omitted := false, subs := [] },
   { ctx := "body", label := "225", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)"] },
   { ctx := "body", label := "226", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "227", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(la)", "cl:(m)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "228", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "229", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "230", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "231", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "232", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "233", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "234", omitted := true, subs := [] },
   { ctx := "body", label := "235", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "236", omitted := false, subs := ["scl:(iv)"] },
   { ctx := "body", label := "237", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "238", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "239", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "240", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "241", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "242", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "243", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "244", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "expl", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "245", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "expl", "ss:(4)", "ss:(6)"] },
   { ctx := "body", label := "246", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "247", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "248", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "249", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov"] },
   { ctx := "body", label := "250", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "251", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "252", omitted := false, subs := [] },
   { ctx := "body", label := "253", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "254", omitted := false, subs := ["ss:(1)", "expl", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "255", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "expl"] },
   { ctx := "body", label := "256", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "257", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "prov", "ss:(2)"] },
   { ctx := "body", label := "258", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "259", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "260", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "261", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "262", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "263", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "264", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "265", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "266", omitted := false, subs := [] },
   { ctx := "body", label := "267", omitted := false, subs := [] },
   { ctx := "body", label := "268", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "269", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "270", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "271", omitted := false, subs := [] },
   { ctx := "body", label := "272", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "273", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "274", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "275", omitted := false, subs := [] },
   { ctx := "body", label := "276", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "277", omitted := false, subs := [] },
   { ctx := "body", label := "278", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "279", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "280", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "281", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "282", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "ss:(3)", "cl:(f)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "283", omitted := false, subs := [] },
   { ctx := "body", label := "284", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "285", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "286", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "287", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "288", omitted := false, subs := [] },
   { ctx := "body", label := "289", omitted := false, subs := [] },
   { ctx := "body", label := "290", omitted := false, subs := [] },
   { ctx := "body", label := "291", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(e)", "cl:(f)", "prov", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(10)", "ss:(9)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "292", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "293", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "294", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "295", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "296", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "297", omitted := false, subs := [] },
   { ctx := "body", label := "298", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "299", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "300", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "301", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "expl"] },
   { ctx := "body", label := "302", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "303", omitted := false, subs := [] },
   { ctx := "body", label := "304", omitted := false, subs := ["prov", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "305", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "306", omitted := false, subs := [] },
   { ctx := "body", label := "307", omitted := false, subs := [] },
   { ctx := "body", label := "308", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "309", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "310", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "311", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "312", omitted := false, subs := [] },
   { ctx := "body", label := "313", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "314", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "315", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "316", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "317", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "318", omitted := false, subs := [] },
   { ctx := "body", label := "319", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "320", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "321", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "322", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "323", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "324", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "325", omitted := false, subs := [] },
   { ctx := "body", label := "326", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "327", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "328", omitted := false, subs := [] },
   { ctx := "body", label := "329", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "330", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "331", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "332", omitted := false, subs := [] },
   { ctx := "body", label := "333", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "334", omitted := false, subs := [] },
   { ctx := "body", label := "335", omitted := false, subs := [] },
   { ctx := "body", label := "336", omitted := false, subs := [] },
   { ctx := "body", label := "337", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "scl:(iii)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "338", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "339", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "340", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "341", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "342", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "343", omitted := false, subs := [] },
   { ctx := "body", label := "344", omitted := false, subs := [] },
   { ctx := "body", label := "345", omitted := false, subs := [] },
   { ctx := "body", label := "346", omitted := false, subs := [] },
   { ctx := "body", label := "347", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "348", omitted := false, subs := [] },
   { ctx := "body", label := "349", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "350", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "351", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "352", omitted := false, subs := [] },
   { ctx := "body", label := "353", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "354", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "355", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "356", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "357", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "358", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "359", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "360", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "361", omitted := false, subs := [] },
   { ctx := "body", label := "362", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "363", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "364", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "365", omitted := false, subs := [] },
   { ctx := "body", label := "366", omitted := false, subs := [] },
   { ctx := "body", label := "367", omitted := false, subs := [] },
   { ctx := "body", label := "368", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "369", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "370", omitted := false, subs := [] },
   { ctx := "body", label := "371", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "372", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "373", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "374", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "375", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "376", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "377", omitted := false, subs := [] },
   { ctx := "body", label := "378", omitted := false, subs := [] },
   { ctx := "body", label := "379", omitted := false, subs := [] },
   { ctx := "body", label := "380", omitted := false, subs := [] },
   { ctx := "body", label := "381", omitted := false, subs := [] },
   { ctx := "body", label := "382", omitted := false, subs := [] },
   { ctx := "body", label := "383", omitted := false, subs := [] },
   { ctx := "body", label := "384", omitted := false, subs := [] },
   { ctx := "body", label := "385", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "386", omitted := false, subs := [] },
   { ctx := "body", label := "387", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "388", omitted := false, subs := [] },
   { ctx := "body", label := "389", omitted := false, subs := [] },
   { ctx := "body", label := "390", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "391", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "392", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "393", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "394", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "395", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "396", omitted := false, subs := [] },
   { ctx := "body", label := "397", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "398", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "399", omitted := false, subs := [] },
   { ctx := "body", label := "400", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "401", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "402", omitted := false, subs := [] },
   { ctx := "body", label := "403", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "404", omitted := false, subs := [] },
   { ctx := "body", label := "405", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "prov", "ss:(2)"] },
   { ctx := "body", label := "406", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "407", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "408", omitted := false, subs := [] },
   { ctx := "body", label := "409", omitted := false, subs := [] },
   { ctx := "body", label := "410", omitted := false, subs := [] },
   { ctx := "body", label := "411", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "412", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "413", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "414", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "415", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "416", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "417", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "418", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "419", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "420", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "421", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "422", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "423", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "424", omitted := false, subs := ["ss:(1)", "expl", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "425", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "426", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "427", omitted := false, subs := [] },
   { ctx := "body", label := "428", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "scl:(iv)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "429", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "430", omitted := false, subs := [] },
   { ctx := "body", label := "431", omitted := false, subs := [] },
   { ctx := "body", label := "432", omitted := false, subs := [] },
   { ctx := "body", label := "433", omitted := false, subs := [] },
   { ctx := "body", label := "434", omitted := false, subs := [] },
   { ctx := "body", label := "435", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl", "ss:(2)", "scl:(i)", "scl:(ii)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "436", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "437", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "438", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "439", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "440", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "441", omitted := false, subs := [] },
   { ctx := "body", label := "442", omitted := false, subs := [] },
   { ctx := "body", label := "443", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "444", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "445", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "cl:(d)", "def:certified", "def:place of business", "def:secretary"] },
   { ctx := "body", label := "446", omitted := false, subs := [] },
   { ctx := "body", label := "447", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "448", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "449", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "450", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "451", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "452", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "453", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "454", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "455", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "456", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "457", omitted := false, subs := ["ss:(1)", "expl", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "458", omitted := false, subs := [] },
   { ctx := "body", label := "458A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "prov"] },
   { ctx := "body", label := "459", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "460", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "461", omitted := false, subs := [] },
   { ctx := "body", label := "462", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "463", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "464", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "465", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "466", omitted := false, subs := [] },
   { ctx := "body", label := "467", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] }]
def instr_114_sections_2 : List Section :=
  [{ ctx := "body", label := "468", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "469", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "470", omitted := false, subs := [] },
   { ctx := "body", label := "471", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "472", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "473", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "474", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "475", omitted := false, subs := [] },
   { ctx := "body", label := "476", omitted := false, subs := [] },
   { ctx := "body", label := "477", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "478", omitted := false, subs := [] },
   { ctx := "body", label := "479", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "480", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "481", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "482", omitted := false, subs := [] },
   { ctx := "body", label := "483", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "484", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "485", omitted := false, subs := [] },
   { ctx := "body", label := "486", omitted := false, subs := [] },
   { ctx := "body", label := "487", omitted := false, subs := [] },
   { ctx := "body", label := "488", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "489", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "490", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "491", omitted := false, subs := [] },
   { ctx := "body", label := "492", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "493", omitted := false, subs := [] },
   { ctx := "body", label := "494", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "495", omitted := false, subs := [] },
   { ctx := "body", label := "496", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "expl", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "497", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "498", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "499", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "500", omitted := false, subs := [] },
   { ctx := "body", label := "501", omitted := false, subs := [] },
   { ctx := "body", label := "502", omitted := false, subs := [] },
   { ctx := "body", label := "503", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "504", omitted := false, subs := [] },
   { ctx := "body", label := "505", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov"] },
   { ctx := "body", label := "506", omitted := false, subs := [] },
   { ctx := "body", label := "507", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "508", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "509", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "510", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "511", omitted := false, subs := [] },
   { ctx := "body", label := "512", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "513", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "514", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "515", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "sch1", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/24", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/26", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/32", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/33", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/34", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/35", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/36", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/37", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/38", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/39", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/40", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/42", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/43", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/44", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/45", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/46", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/47", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/48", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/186", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/187", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/49", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/50", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/51", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partI/52", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/53", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/54", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/55", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/56", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/57", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/58", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/60", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/61", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/62", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/63", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/64", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/65", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/66", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/67", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/68", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/69", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/70", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/71", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/72", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/73", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/74", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/75", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partI/76", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/77", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/220", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/78", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/79", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/80", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/81", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/82", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/83", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/84", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/249", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/85", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partI/86", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/87", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/88", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/89", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partI/90", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/e", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/f", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/g", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/24", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partII/10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "partII/11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/19", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/22", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/e", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/f", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/g", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/h", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/j", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/k", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/l", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/m", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/n", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/o", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/p", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/q", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/r", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/e", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "partII/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/26", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/32", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch1", label := "partII/33", omitted := false, subs := ["cl:(a)"] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/34", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/35", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/36", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/d", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/e", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/f", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/g", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/h", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/i", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/37", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/38", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/39", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/40", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/41", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/42", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/43", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/44", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/45", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/a", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/b", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/c", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "partII/46", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/47", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/48", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/49", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/50", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/51", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/52", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/53", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/54", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/55", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/56", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/57", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/58", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/59", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/60", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/61", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/62", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/63", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/64", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/65", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "prov"] },
   { ctx := "sch2", label := "8", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "9", omitted := false, subs := [] },
   { ctx := "sch2", label := "10", omitted := false, subs := [] },
   { ctx := "sch2", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch2", label := "6", omitted := false, subs := [] },
   { ctx := "sch2", label := "7", omitted := false, subs := ["cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "sch2", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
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
   { ctx := "sch2", label := "23", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch2", label := "24", omitted := false, subs := [] },
   { ctx := "sch2", label := "25", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "scl:(i)", "scl:(ii)"] },
   { ctx := "sch2", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch2", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] },
   { ctx := "sch3", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iii)", "cl:(iva)"] },
   { ctx := "sch3", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "sch3", label := "1", omitted := false, subs := [] },
   { ctx := "sch3", label := "2", omitted := false, subs := [] },
   { ctx := "sch3", label := "3", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partI/v", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch4", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partI/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch4", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch4", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partI/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)"] },
   { ctx := "sch4", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch4", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partI/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch4", label := "partII", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/v", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch4", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch4", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch4", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch4", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/23", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/24", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/25", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/26", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/27", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partII/v", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/28", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/29", omitted := false, subs := [] },
   { ctx := "sch4", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch4", label := "partII/30", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/31", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch4", label := "partIII/32", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/33", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/34", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/35", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch4", label := "partIII/v", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch4", label := "partIII/36", omitted := false, subs := [] },
   { ctx := "sch4", label := "partIII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch5", label := "partI", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch5", label := "partI/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch5", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/6", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/v", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/7", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/8", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/9", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/10", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch5", label := "partII/11", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/12", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch5", label := "partII/13", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/14", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch5", label := "partII/15", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/v", omitted := false, subs := ["scl:(vi)"] },
   { ctx := "sch5", label := "partII/16", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/17", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/18", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/19", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/20", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/21", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partII/v", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/22", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/23", omitted := false, subs := [] },
   { ctx := "sch5", label := "partII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)"] },
   { ctx := "sch5", label := "partII/24", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/25", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch5", label := "partIII/26", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/29", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/i", omitted := false, subs := ["scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch5", label := "partIII/v", omitted := false, subs := ["scl:(vi)", "scl:(vii)"] },
   { ctx := "sch5", label := "partIII/30", omitted := false, subs := [] },
   { ctx := "sch5", label := "partIII/i", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch8", label := "1", omitted := false, subs := [] },
   { ctx := "sch8", label := "2", omitted := false, subs := [] },
   { ctx := "sch8", label := "3", omitted := false, subs := [] },
   { ctx := "sch8", label := "4", omitted := false, subs := [] },
   { ctx := "sch8", label := "5", omitted := false, subs := [] },
   { ctx := "sch8", label := "6", omitted := false, subs := [] },
   { ctx := "sch8", label := "7", omitted := false, subs := [] },
   { ctx := "sch8", label := "8", omitted := false, subs := [] },
   { ctx := "sch8", label := "9", omitted := false, subs := [] },
   { ctx := "sch8", label := "10", omitted := false, subs := [] }]
def instr_114_sections : List Section :=
  instr_114_sections_0 ++ (instr_114_sections_1 ++ (instr_114_sections_2))
def instr_114_defs : List String :=
  ["alteration", "articles", "associated undertakings", "nominal capital", "banking company", "beneficial ownership of shareholders or officer of a company", "son", "daughter", "minor", "corporation", "book or paper", "books of account", "chief financial officer", "company", "company law", "company limited by guarantee", "company limited by shares", "company secretary", "Court", "debenture", "director", "document", "e-service", "electronic document", "employees' stock option", "expert", "financial institution", "foreign company", "Government", "holding company", "listed company", "listed securities", "memorandum", "mortgage or charge", "net worth", "notification", "officer", "ordinary resolution", "postal ballot", "prescribed", "private company", "promoter", "public company", "public interest company", "public sector company", "redeemable capital", "register of companies", "registrar", "regulations", "rules", "securities", "securities exchange", "share", "Shariah compliant company", "single member company", "special resolution", "specified", "startup company", "Table", "turnover", "unlimited company", "valuer", "voting right", "certified", "place of business", "secretary"]
def instr_114_internalRefs_0 : List (String × String × Nat) :=
  [("body:1", "456", 461), ("body:2", "216", 221), ("body:2", "42", 42), ("body:5", "423", 428), ("body:5", "423", 428), ("body:11", "10", 9), ("body:11", "13", 12), ("body:12", "46", 46), ("body:12", "49", 49), ("body:13", "22", 22), ("body:14", "47", 47), ("body:20", "19", 18), ("body:20", "19", 18), ("body:34", "32", 32), ("body:34", "33", 33), ("body:43", "42", 42), ("body:43", "42", 42), ("body:43", "291", 296), ("body:43", "42", 42), ("body:44", "42", 42), ("body:44", "42", 42), ("body:44", "43", 43), ("body:46", "2", 1), ("body:50", "46", 46), ("body:50", "49", 49), ("body:50", "46", 46), ("body:50", "49", 49), ("body:52", "2", 1), ("body:59", "38", 38), ("body:74", "124", 129), ("body:76", "75", 77), ("body:77", "75", 77), ("body:80", "75", 77), ("body:80", "79", 81), ("body:83A", "83", 85), ("body:88", "89", 92), ("body:101", "100", 104), ("body:104", "100", 104), ("body:105", "100", 104), ("body:108", "100", 104), ("body:108", "101", 105), ("body:109", "102", 106), ("body:109", "102", 106), ("body:124", "119", 123), ("body:124", "120", 124), ("body:124", "122", 126), ("body:124", "123", 127), ("body:126", "127", 132), ("body:126", "482", 488), ("body:129", "119", 123), ("body:129", "122", 126), ("body:133", "132", 137), ("body:133", "131", 136), ("body:133", "55", 55), ("body:134", "55", 55), ("body:137", "143", 148), ("body:142", "151", 156), ("body:147", "131", 136), ("body:147", "132", 137), ("body:147", "133", 138), ("body:148", "147", 152), ("body:148", "147", 152), ("body:149", "134", 139), ("body:153", "212", 217), ("body:157", "197", 202), ("body:158", "161", 166), ("body:159", "154", 159), ("body:161", "159", 164), ("body:161", "162", 167), ("body:161", "162", 167), ("body:162", "159", 164), ("body:163", "157", 162), ("body:163", "161", 166), ("body:163", "162", 167), ("body:163", "159", 164), ("body:163", "159", 164), ("body:163", "157", 162), ("body:163", "161", 166), ("body:163", "162", 167), ("body:163", "159", 164), ("body:165", "158", 163), ("body:165", "159", 164), ("body:165", "161", 166), ("body:165", "162", 167), ("body:165", "163", 168), ("body:165", "159", 164), ("body:166", "42", 42), ("body:166", "164", 169), ("body:166", "165", 170), ("body:166", "159", 164), ("body:169", "154", 159), ("body:169", "168", 173), ("body:171", "153", 158), ("body:171", "182", 187), ("body:173", "172", 177), ("body:180", "493", 499), ("body:183", "182", 187), ("body:186", "187", 192), ("body:186", "197", 202), ("body:187", "159", 164), ("body:187", "186", 191), ("body:187", "186", 191), ("body:188", "186", 191), ("body:188", "187", 192), ("body:189", "153", 158), ("body:189", "171", 176), ("body:189", "172", 177), ("body:192", "223", 228), ("body:193", "186", 191), ("body:193", "192", 197), ("body:197", "482", 488), ("body:198", "197", 202), ("body:206", "205", 210), ("body:212", "205", 210), ("body:212", "206", 211), ("body:212", "207", 212), ("body:212", "208", 213), ("body:217", "84", 87), ("body:219", "217", 222), ("body:219", "218", 223), ("body:219", "217", 222), ("body:219", "218", 223), ("body:222", "221", 226), ("body:222", "221", 226), ("body:223", "220", 225), ("body:225", "220", 225), ("body:226", "228", 233), ("body:226", "227", 232), ("body:226", "227", 232), ("body:227", "240", 245), ("body:228", "246", 251), ("body:228", "248", 253), ("body:228", "249", 254), ("body:228", "232", 237), ("body:228", "223", 228), ("body:228", "233", 238), ("body:228", "234", 239), ("body:228", "235", 240), ("body:228", "236", 241), ("body:230", "256", 261), ("body:231", "228", 233), ("body:233", "223", 228), ("body:233", "226", 231), ("body:233", "232", 237), ("body:233", "251", 256), ("body:237", "223", 228), ("body:237", "232", 237), ("body:243", "242", 247), ("body:243", "242", 247), ("body:244", "245", 250), ("body:245", "341", 346), ("body:245", "372", 377), ("body:248", "252", 257), ("body:249", "227", 232), ("body:250", "220", 225), ("body:252", "246", 251), ("body:252", "247", 252), ("body:252", "248", 253), ("body:252", "250", 255), ("body:253", "131", 136), ("body:253", "249", 254), ("body:253", "251", 256), ("body:256", "221", 226), ("body:256", "254", 259), ("body:257", "256", 261), ("body:258", "256", 261), ("body:258", "257", 262), ("body:258", "483", 489), ("body:260", "256", 261), ("body:260", "257", 262), ("body:260", "258", 263), ("body:262", "256", 261), ("body:262", "257", 262), ("body:263", "262", 267), ("body:263", "256", 261), ("body:263", "257", 262), ("body:263", "258", 263), ("body:263", "261", 266), ("body:264", "262", 267), ("body:265", "264", 269), ("body:265", "161", 166), ("body:266", "264", 269), ("body:267", "264", 269), ("body:268", "286", 291), ("body:268", "262", 267), ("body:268", "257", 262), ("body:268", "286", 291), ("body:269", "262", 267), ("body:269", "260", 265), ("body:270", "256", 261), ("body:270", "257", 262), ("body:270", "258", 263), ("body:270", "263", 268), ("body:270", "269", 274), ("body:270", "256", 261), ("body:270", "257", 262), ("body:270", "258", 263), ("body:270", "256", 261), ("body:270", "486", 492), ("body:270", "269", 274)]
def instr_114_internalRefs_1 : List (String × String × Nat) :=
  [("body:271", "256", 261), ("body:271", "257", 262), ("body:271", "258", 263), ("body:273", "256", 261), ("body:273", "263", 268), ("body:274", "221", 226), ("body:274", "254", 259), ("body:274", "255", 260), ("body:274", "256", 261), ("body:274", "257", 262), ("body:274", "260", 265), ("body:275", "254", 259), ("body:275", "274", 279), ("body:275", "254", 259), ("body:275", "274", 279), ("body:280", "279", 284), ("body:280", "279", 284), ("body:281", "279", 284), ("body:282", "279", 284), ("body:283", "279", 284), ("body:283", "282", 287), ("body:283", "279", 284), ("body:283", "282", 287), ("body:284", "279", 284), ("body:284", "282", 287), ("body:284", "279", 284), ("body:284", "282", 287), ("body:285", "279", 284), ("body:285", "285", 290), ("body:285", "279", 284), ("body:285", "283", 288), ("body:285", "285", 290), ("body:287", "286", 291), ("body:287", "286", 291), ("body:288", "286", 291), ("body:289", "286", 291), ("body:290", "286", 291), ("body:290", "395", 400), ("body:290", "400", 405), ("body:292", "89", 92), ("body:292", "279", 284), ("body:292", "282", 287), ("body:292", "285", 290), ("body:294", "295", 300), ("body:301", "42", 42), ("body:301", "43", 43), ("body:301", "42", 42), ("body:305", "304", 309), ("body:308", "304", 309), ("body:315", "308", 313), ("body:319", "322", 327), ("body:321", "320", 325), ("body:322", "257", 262), ("body:322", "391", 396), ("body:322", "392", 397), ("body:339", "223", 228), ("body:341", "42", 42), ("body:341", "42", 42), ("body:341", "42", 42), ("body:341", "245", 250), ("body:352", "351", 356), ("body:353", "351", 356), ("body:353", "363", 368), ("body:357", "351", 356), ("body:358", "132", 137), ("body:359", "350", 355), ("body:360", "357", 362), ("body:360", "368", 373), ("body:360", "369", 374), ("body:360", "358", 363), ("body:360", "359", 364), ("body:360", "368", 373), ("body:360", "362", 367), ("body:361", "355", 360), ("body:361", "369", 374), ("body:363", "357", 362), ("body:363", "362", 367), ("body:363", "362", 367), ("body:364", "317", 322), ("body:366", "354", 359), ("body:367", "356", 361), ("body:367", "356", 361), ("body:368", "132", 137), ("body:369", "132", 137), ("body:369", "350", 355), ("body:371", "320", 325), ("body:371", "321", 326), ("body:371", "320", 325), ("body:371", "321", 326), ("body:371", "321", 326), ("body:372", "337", 342), ("body:372", "42", 42), ("body:372", "42", 42), ("body:372", "42", 42), ("body:372", "245", 250), ("body:372", "337", 342), ("body:373", "315", 320), ("body:373", "337", 342), ("body:373", "364", 369), ("body:375", "356", 361), ("body:385", "327", 332), ("body:394", "393", 398), ("body:399", "397", 402), ("body:399", "398", 403), ("body:399", "397", 402), ("body:399", "398", 403), ("body:399", "397", 402), ("body:399", "398", 403), ("body:400", "482", 488), ("body:403", "256", 261), ("body:403", "259", 264), ("body:403", "273", 278), ("body:403", "477", 483), ("body:403", "486", 492), ("body:405", "482", 488), ("body:417", "244", 249), ("body:417", "244", 249), ("body:417", "244", 249), ("body:417", "415", 420), ("body:417", "244", 249), ("body:417", "244", 249), ("body:417", "244", 249), ("body:418", "220", 225), ("body:418", "338", 343), ("body:423", "279", 284), ("body:426", "425", 430), ("body:436", "435", 440), ("body:436", "435", 440), ("body:436", "435", 440), ("body:436", "435", 440), ("body:441", "435", 440), ("body:441", "436", 441)]
def instr_114_internalRefs_2 : List (String × String × Nat) :=
  [("body:441", "435", 440), ("body:441", "436", 441), ("body:442", "10", 9), ("body:442", "13", 12), ("body:444", "439", 444), ("body:444", "439", 444), ("body:448", "100", 104), ("body:448", "112", 116), ("body:448", "100", 104), ("body:449", "113", 117), ("body:449", "114", 118), ("body:449", "220", 225), ("body:451", "3", 2), ("body:454", "459", 465), ("body:458", "454", 459), ("body:458", "456", 461), ("body:458", "457", 462), ("body:467", "126", 131), ("body:468", "479", 485), ("body:469", "150", 155), ("body:481", "480", 486), ("body:488", "477", 483), ("body:505", "130", 135), ("body:505", "132", 137), ("body:505", "220", 225), ("body:505", "239", 244), ("body:505", "247", 252), ("body:505", "267", 272), ("body:505", "270", 275), ("body:505", "271", 276), ("sch1:partI/2", "19", 18), ("sch1:partI/6", "86", 89), ("sch1:partI/b", "85", 88), ("sch1:partI/20", "131", 136), ("sch1:partI/21", "132", 137), ("sch1:partI/22", "131", 136), ("sch1:partI/22", "132", 137), ("sch1:partI/26", "134", 139), ("sch1:partI/32", "143", 148), ("sch1:partI/33", "144", 149), ("sch1:partI/33", "145", 150), ("sch1:partI/36", "134", 139), ("sch1:partI/37", "159", 164), ("sch1:partI/37", "134", 139), ("sch1:partI/40", "138", 143), ("sch1:partI/44", "154", 159), ("sch1:partI/46", "153", 158), ("sch1:partI/63", "159", 164), ("sch1:partI/65", "154", 159), ("sch1:partI/65", "159", 164), ("sch1:partI/65", "161", 166), ("sch1:partI/65", "162", 167), ("sch1:partI/65", "167", 172), ("sch1:partI/80", "223", 228), ("sch1:partI/80", "226", 231), ("sch1:partI/81", "132", 137), ("sch1:partI/81", "223", 228), ("sch1:partI/83", "220", 225), ("sch1:partI/83", "227", 232), ("sch1:partI/84", "246", 251), ("sch1:partI/90", "492", 498), ("sch1:partII/5", "85", 88), ("sch1:partII/10", "47", 47), ("sch1:partII/12", "153", 158), ("sch1:partII/15", "186", 191), ("sch1:partII/15", "187", 192), ("sch1:partII/21", "220", 225), ("sch1:partII/22", "246", 251), ("sch1:partII/22", "249", 254), ("sch1:partII/25", "487", 493), ("sch1:partII/7", "134", 139), ("sch1:partII/21", "154", 159), ("sch1:partII/d", "159", 164), ("sch1:partII/31", "41", 41), ("sch1:partII/2", "42", 42), ("sch1:partII/2", "42", 42), ("sch1:partII/13", "132", 137), ("sch1:partII/30", "154", 159), ("sch1:partII/31", "154", 159), ("sch1:partII/d", "159", 164), ("sch1:partII/61", "492", 498), ("sch2:3", "1", 912), ("sch2:3", "2", 913), ("sch3:2", "42", 42), ("sch6:1", "496", 502), ("sch8:1", "73", 74), ("sch8:2", "95", 99), ("sch8:3", "177", 182), ("sch8:4", "243", 248), ("sch8:5", "351", 356), ("sch8:6", "404", 409), ("sch8:7", "418", 423), ("sch8:8", "460", 466), ("sch8:9", "497", 503), ("sch8:10", "499", 505)]
def instr_114_internalRefs : List (String × String × Nat) :=
  instr_114_internalRefs_0 ++ (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2))
def instr_114_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 423), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ACT-III-2015", 800), ("body:2", "ORD-X-1961", 87), ("body:2", "ACT-XLII-1997", 801), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 2016", 962), ("body:2", "ACT-XIV-1966", 133), ("body:2", "ORD-XXXI-1980", 473), ("body:2", "ACT-III-2015", 800), ("body:2", "ACT-XXXIII-1956", 833), ("body:2", "ACT-III-2015", 800), ("body:2", "ACT-III-2015", 800), ("body:2", "ACT-III-2015", 800), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ACT-XIX-1997", 77), ("body:5", "ACT-V-1908", 108), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "ACT-V-1908", 108), ("body:6", "ACT-V-1908", 108), ("body:7", "ACT-XLII-1997", 801), ("body:30", "ORD-LVII-1962", 49), ("body:60A", "ORD-VII-1965", 522), ("body:65", "ACT-IV-1882", 875), ("body:153", "ORD-XLIX-2001", 333), ("body:231", "ORD-XXXI-1980", 473), ("body:245", "ACT-III-2015", 800), ("body:245", "ACT-II-1882", 882), ("body:249", "Zakat and Usher Ordinance, 1980", 962), ("body:250", "ORD-X-1961", 87), ("body:250", "ACT-XIV-1966", 133), ("body:255", "ACT-V-1898", 109), ("body:255", "ACT-V-1898", 109), ("body:255", "ACT-XLII-1997", 801), ("body:258", "ACT-XLII-1997", 801), ("body:258", "ACT-V-1898", 109), ("body:258", "Act or Securities and Exchange Commission of Pakistan Act, 1997", 962), ("body:258", "ACT-V-1898", 109), ("body:258", "ACT-XLII-1997", 801), ("body:258", "PO-X-1984", 755), ("body:259", "ACT-XLII-1997", 801), ("body:259", "ACT-V-1908", 108), ("body:259", "ACT-XLV-1860", 652), ("body:259", "ACT-V-1908", 108), ("body:259", "ACT-XLV-1860", 652), ("body:278", "ACT-X-1940", 33), ("body:278", "ACT-X-1940", 33), ("body:282", "ACT-II-1899", 829), ("body:320", "ACT-V-1898", 109), ("body:320", "ACT-XLV-1860", 652), ("body:326", "ACT-V-1908", 108), ("body:356", "ACT-X-1940", 33), ("body:390", "ACT-VIII-1923", 958), ("body:403", "PO-X-1984", 755), ("body:409", "ACT-V-1908", 108), ("body:411", "ACT-V-1908", 108), ("body:415", "ACT-XLV-1860", 652), ("body:435", "Companies Ordinance, 1984", 962), ("body:452", "ACT-II-1951", 591), ("body:453", "ACT-VII-2010", 27), ("body:453", "ACT-VII-2010", 27), ("body:471", "ORD-LI-2002", 200), ("body:476", "ACT-V-1898", 109), ("body:476", "ACT-XLII-1997", 801), ("body:477", "ACT-XLII-1997", 801), ("body:477", "ACT-V-1898", 109), ("body:481", "ACT-XLII-1997", 801), ("body:482", "ACT-V-1898", 109), ("body:482", "ACT-XLII-1997", 801), ("body:483", "ACT-V-1908", 108), ("body:483", "ACT-XLV-1860", 652), ("body:483", "ACT-V-1898", 109), ("body:484", "ACT-V-1908", 108), ("body:485", "ACT-XLII-1997", 801), ("body:486", "ACT-XLII-1997", 801), ("body:487", "ACT-V-1898", 109), ("body:488", "ACT-V-1898", 109), ("body:488", "ACT-XLV-1860", 652), ("body:488", "ACT-V-1898", 109), ("body:489", "ACT-XLII-1997", 801), ("body:490", "ACT-XLII-1997", 801), ("body:496", "ACT-V-1898", 109)]
def instr_114_externalRefs_1 : List (String × String × Nat) :=
  [("body:496", "ACT-XLV-1860", 652), ("body:505", "Insurance Ordinance, 2000", 962), ("body:505", "ORD-LVII-1962", 49), ("body:505", "ORD-XXXI-1980", 473), ("body:509", "Companies Ordinance, 1984", 962), ("body:509", "ACT-X-1897", 287), ("body:509", "Companies Ordinance, 1984", 962), ("body:513", "Companies Ordinance, 1984", 962), ("body:513", "Companies Ordinance, 1984", 962), ("sch1:partII/2", "Companies Act, 2016", 962), ("sch1:partII/c", "Income Tax Act, 2001", 962), ("sch1:partII/63", "ORD-XLIX-2001", 333), ("sch1:partII/65", "Real Estate Investment Trust Regulations, 2008", 962), ("sch3:1", "ORD-LVII-1962", 49), ("sch3:1", "ORD-LV-2001", 467)]
def instr_114_externalRefs : List (String × String × Nat) :=
  instr_114_externalRefs_0 ++ (instr_114_externalRefs_1)
def instr_114_defRefs : List (String × String × Nat) :=
  [("body:228", "company", 13), ("body:228", "holding company", 29), ("body:261", "officer", 36), ("body:445", "director", 20)]
def instr_114 : Instr :=
  { code := "ACT-XIX-2017",
    title := "Companies Act, 2017",
    year := 2017,
    sections := instr_114_sections,
    defs := instr_114_defs,
    internalRefs := instr_114_internalRefs,
    externalRefs := instr_114_externalRefs,
    defRefs := instr_114_defRefs }
def instr_114_internal_expected_0 : List (String × String) :=
  []
theorem instr_114_internal_0 : internalFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_internal_expected_0 := by decide +kernel
def instr_114_internal_expected_1 : List (String × String) :=
  []
theorem instr_114_internal_1 : internalFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_internal_expected_1 := by decide +kernel
def instr_114_internal_expected_2 : List (String × String) :=
  []
theorem instr_114_internal_2 : internalFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_internal_expected_2 := by decide +kernel
theorem instr_114_internal : internalFaults instr_114 = instr_114_internal_expected_0 ++ (instr_114_internal_expected_1 ++ (instr_114_internal_expected_2)) :=
  ((splitInternal instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2)) rfl rfl).trans
    (appEq instr_114_internal_0 ((splitInternal (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2) rfl rfl).trans
    (appEq instr_114_internal_1 instr_114_internal_2))))
def instr_114_omitted_expected_0 : List (String × String) :=
  [("body:228", "234")]
theorem instr_114_omitted_0 : omittedRefFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_0, [], []⟩ = instr_114_omitted_expected_0 := by decide +kernel
def instr_114_omitted_expected_1 : List (String × String) :=
  []
theorem instr_114_omitted_1 : omittedRefFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1, [], []⟩ = instr_114_omitted_expected_1 := by decide +kernel
def instr_114_omitted_expected_2 : List (String × String) :=
  []
theorem instr_114_omitted_2 : omittedRefFaults ⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_2, [], []⟩ = instr_114_omitted_expected_2 := by decide +kernel
theorem instr_114_omitted : omittedRefFaults instr_114 = instr_114_omitted_expected_0 ++ (instr_114_omitted_expected_1 ++ (instr_114_omitted_expected_2)) :=
  ((splitOmitted instr_114 instr_114_sections instr_114_internalRefs_0 (instr_114_internalRefs_1 ++ (instr_114_internalRefs_2)) rfl rfl).trans
    (appEq instr_114_omitted_0 ((splitOmitted (⟨"", "", 0, instr_114_sections, [], instr_114_internalRefs_1 ++ (instr_114_internalRefs_2), [], []⟩) instr_114_sections instr_114_internalRefs_1 (instr_114_internalRefs_2) rfl rfl).trans
    (appEq instr_114_omitted_1 instr_114_omitted_2))))
def instr_114_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Act, 1913"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 2016"), ("body:5", "Companies Ordinance, 1984"), ("body:249", "Zakat and Usher Ordinance, 1980"), ("body:258", "Act or Securities and Exchange Commission of Pakistan Act, 1997"), ("body:435", "Companies Ordinance, 1984")]
theorem instr_114_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_114_externalRefs_0, []⟩ = instr_114_external_expected_0 := by decide +kernel
def instr_114_external_expected_1 : List (String × String) :=
  [("body:505", "Insurance Ordinance, 2000"), ("body:509", "Companies Ordinance, 1984"), ("body:509", "Companies Ordinance, 1984"), ("body:513", "Companies Ordinance, 1984"), ("body:513", "Companies Ordinance, 1984"), ("sch1:partII/2", "Companies Act, 2016"), ("sch1:partII/c", "Income Tax Act, 2001"), ("sch1:partII/65", "Real Estate Investment Trust Regulations, 2008")]
theorem instr_114_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_114_externalRefs_1, []⟩ = instr_114_external_expected_1 := by decide +kernel
theorem instr_114_external : externalFaults statuteIndex instr_114 = instr_114_external_expected_0 ++ (instr_114_external_expected_1) :=
  ((splitExternal statuteIndex instr_114 instr_114_externalRefs_0 (instr_114_externalRefs_1) rfl).trans
    (appEq instr_114_external_0 instr_114_external_1))
theorem instr_114_defrefs : defRefFaults instr_114 = [] := by decide +kernel

-- ACT-XII-1968: Companies Profits (Workers Participation) Act, 1968
def instr_115_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "def:company", "def:Fund", "def:rules", "def:scheme"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "8A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(f)", "prov", "cl:(g)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "13", omitted := false, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] }]
def instr_115_defs : List String :=
  ["company", "Fund", "rules", "scheme"]
def instr_115_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2), ("body:4", "3", 2), ("body:8A", "3", 2)]
def instr_115_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Industrial Relations Ordinance, 2002", 962), ("body:7", "ACT-IV-1936", 678), ("sch1:3", "Workers Ordinance, 1969", 962), ("sch1:3", "ORD-XXXVI-1971", 957), ("sch1:3", "ACT-IV-1936", 678)]
def instr_115_defRefs : List (String × String × Nat) :=
  []
def instr_115 : Instr :=
  { code := "ACT-XII-1968",
    title := "Companies Profits (Workers Participation) Act, 1968",
    year := 1968,
    sections := instr_115_sections,
    defs := instr_115_defs,
    internalRefs := instr_115_internalRefs,
    externalRefs := instr_115_externalRefs,
    defRefs := instr_115_defRefs }
theorem instr_115_internal : internalFaults instr_115 = [] := by decide +kernel
theorem instr_115_omitted : omittedRefFaults instr_115 = [] := by decide +kernel
theorem instr_115_external : externalFaults statuteIndex instr_115 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Act, 1913"), ("body:2", "Industrial Relations Ordinance, 2002"), ("sch1:3", "Workers Ordinance, 1969")] := by decide +kernel
theorem instr_115_defrefs : defRefFaults instr_115 = [] := by decide +kernel

-- ACT-XIX-2010: Competition Act, 2010
def instr_116_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(2)", "def:acquisition", "def:agreement", "def:Chairman", "def:Commission", "def:goods", "def:Member", "def:merger", "def:merge", "def:Minister", "def:Ordinance", "def:relevant market", "def:regulations", "def:rules", "def:services", "def:Tribunal", "def:undertaking"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "cl:(d)", "scl:(iii)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "expl"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] }]
def instr_116_defs : List String :=
  ["acquisition", "agreement", "Chairman", "Commission", "goods", "Member", "merger", "merge", "Minister", "Ordinance", "relevant market", "regulations", "rules", "services", "Tribunal", "undertaking"]
def instr_116_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:4", "5", 4), ("body:5", "4", 3), ("body:5", "9", 8), ("body:5", "55", 55), ("body:7", "9", 8), ("body:7", "9", 8), ("body:11", "31", 31), ("body:11", "3", 2), ("body:11", "31", 31), ("body:19", "14", 13), ("body:30", "31", 31), ("body:30", "38", 38), ("body:31", "4", 3), ("body:31", "10", 9), ("body:31", "11", 10), ("body:32", "30", 30), ("body:32", "31", 31), ("body:35", "34", 34), ("body:37", "30", 30), ("body:38", "40", 40), ("body:39", "38", 38), ("body:39", "38", 38), ("body:48", "35", 35), ("body:52", "49", 49), ("body:53", "35", 35)]
def instr_116_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:27", "ACT-XLV-1860", 652), ("body:33", "ACT-V-1908", 108), ("body:33", "ACT-XLV-1860", 652), ("body:33", "ACT-V-1898", 109), ("body:40", "ACT-V-1908", 108), ("body:46", "ACT-V-1908", 108), ("body:61", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962)]
def instr_116_defRefs : List (String × String × Nat) :=
  []
def instr_116 : Instr :=
  { code := "ACT-XIX-2010",
    title := "Competition Act, 2010",
    year := 2010,
    sections := instr_116_sections,
    defs := instr_116_defs,
    internalRefs := instr_116_internalRefs,
    externalRefs := instr_116_externalRefs,
    defRefs := instr_116_defRefs }
theorem instr_116_internal : internalFaults instr_116 = [] := by decide +kernel
theorem instr_116_omitted : omittedRefFaults instr_116 = [] := by decide +kernel
theorem instr_116_external : externalFaults statuteIndex instr_116 = [("body:2", "Companies Ordinance, 1984"), ("body:61", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970")] := by decide +kernel
theorem instr_116_defrefs : defRefFaults instr_116 = [] := by decide +kernel

-- ORD-XXXI-1971: Compulsory Service in the Armed Forces Ordinance, 1971
def instr_117_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "def:Armed Forces", "def:Code", "def:essential persons", "def:ex-servicemen", "def:Inducting Authority", "def:Interview Board", "def:Manpower Tribunal", "def:prescribed", "def:Service Headquarters"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(bb)", "cl:(bbb)", "cl:(bbbb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := true, subs := [] }]
def instr_117_defs : List String :=
  ["Armed Forces", "Code", "essential persons", "ex-servicemen", "Inducting Authority", "Interview Board", "Manpower Tribunal", "prescribed", "Service Headquarters"]
def instr_117_internalRefs : List (String × String × Nat) :=
  [("body:1", "9", 8), ("body:1", "10", 10), ("body:4", "5", 4), ("body:4", "6", 5), ("body:4", "8", 7), ("body:4", "10", 10), ("body:5", "4", 3), ("body:8", "4", 3), ("body:9", "4", 3), ("body:9", "10", 10), ("body:9A", "3", 2), ("body:10", "4", 3), ("body:10", "4", 3), ("body:10", "9", 8), ("body:10", "9", 8)]
def instr_117_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ORD-X-1948", 216), ("body:2", "ORD-XXXII-1965", 123), ("body:3", "Medical and Dental Council Ordinance, 1962", 962), ("body:10", "ACT-V-1898", 109)]
def instr_117_defRefs : List (String × String × Nat) :=
  []
def instr_117 : Instr :=
  { code := "ORD-XXXI-1971",
    title := "Compulsory Service in the Armed Forces Ordinance, 1971",
    year := 1971,
    sections := instr_117_sections,
    defs := instr_117_defs,
    internalRefs := instr_117_internalRefs,
    externalRefs := instr_117_externalRefs,
    defRefs := instr_117_defRefs }
theorem instr_117_internal : internalFaults instr_117 = [] := by decide +kernel
theorem instr_117_omitted : omittedRefFaults instr_117 = [] := by decide +kernel
theorem instr_117_external : externalFaults statuteIndex instr_117 = [("body:3", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_117_defrefs : defRefFaults instr_117 = [] := by decide +kernel

-- ACT-XXX-2017: Compulsory Teaching of the Holy Quran Act, 2017
def instr_118_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:educational institution", "def:Naazrah Quran", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_118_defs : List String :=
  ["educational institution", "Naazrah Quran", "prescribed", "rules"]
def instr_118_internalRefs : List (String × String × Nat) :=
  []
def instr_118_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXIV-2012", 785)]
def instr_118_defRefs : List (String × String × Nat) :=
  []
def instr_118 : Instr :=
  { code := "ACT-XXX-2017",
    title := "Compulsory Teaching of the Holy Quran Act, 2017",
    year := 2017,
    sections := instr_118_sections,
    defs := instr_118_defs,
    internalRefs := instr_118_internalRefs,
    externalRefs := instr_118_externalRefs,
    defRefs := instr_118_defRefs }
theorem instr_118_internal : internalFaults instr_118 = [] := by decide +kernel
theorem instr_118_omitted : omittedRefFaults instr_118 = [] := by decide +kernel
theorem instr_118_external : externalFaults statuteIndex instr_118 = [] := by decide +kernel
theorem instr_118_defrefs : defRefFaults instr_118 = [] := by decide +kernel

-- ORD-XXXVIII-2000: COMSATS Institute of Information Technology Ordinance, 2000
def instr_119_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:Academic Council", "def:Authority", "def:Board", "def:Chancellor", "def:COMSATS", "def:Dean", "def:Department", "def:Director", "def:Faculty", "def:Institute", "def:Patron", "def:prescribed", "def:Rector", "def:Statutes", "def:teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(e)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] }]
def instr_119_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "COMSATS", "Dean", "Department", "Director", "Faculty", "Institute", "Patron", "prescribed", "Rector", "Statutes", "teacher"]
def instr_119_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "13", 12), ("body:27", "26", 25)]
def instr_119_externalRefs : List (String × String × Nat) :=
  []
def instr_119_defRefs : List (String × String × Nat) :=
  []
def instr_119 : Instr :=
  { code := "ORD-XXXVIII-2000",
    title := "COMSATS Institute of Information Technology Ordinance, 2000",
    year := 2000,
    sections := instr_119_sections,
    defs := instr_119_defs,
    internalRefs := instr_119_internalRefs,
    externalRefs := instr_119_externalRefs,
    defRefs := instr_119_defRefs }
theorem instr_119_internal : internalFaults instr_119 = [] := by decide +kernel
theorem instr_119_omitted : omittedRefFaults instr_119 = [] := by decide +kernel
theorem instr_119_external : externalFaults statuteIndex instr_119 = [] := by decide +kernel
theorem instr_119_defrefs : defRefFaults instr_119 = [] := by decide +kernel

-- ACT-XI-2018: COMSATS University Islamabad Act, 2018
def instr_120_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "def:Academic Council", "def:Affiliated college", "def:Authority", "def:Campus", "def:Chairman", "def:Chancellor", "def:College", "def:Commission", "def:COMSATS", "def:Constituent college", "def:Dean", "def:Department", "def:Faculty", "def:Government", "def:prescribed", "def:Principal", "def:Pro-Chancellor", "def:Pro-Rector", "def:Rector", "def:Representation Committees", "def:Review Panel", "def:Search Committee", "def:Senate", "def:Rules", "def:Syndicate", "def:Teachers", "def:University", "def:University Teacher"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(1)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(e)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_120_defs : List String :=
  ["Academic Council", "Affiliated college", "Authority", "Campus", "Chairman", "Chancellor", "College", "Commission", "COMSATS", "Constituent college", "Dean", "Department", "Faculty", "Government", "prescribed", "Principal", "Pro-Chancellor", "Pro-Rector", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher"]
def instr_120_internalRefs : List (String × String × Nat) :=
  [("body:2", "25", 24), ("body:2", "8", 7), ("body:2", "12", 11), ("body:8", "19", 18), ("body:18", "25", 24), ("body:19", "27", 26), ("body:19", "28", 27), ("body:21", "7", 6), ("body:21", "25", 24), ("body:23", "25", 24), ("body:25", "18", 17), ("body:25", "22", 21), ("body:25", "24", 23), ("body:28", "6", 5)]
def instr_120_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882), ("body:35", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:36", "ACT-XIX-1925", 734), ("body:42", "ORD-XXXVIII-2000", 118), ("body:42", "ORD-XXXVIII-2000", 118), ("body:42", "ORD-XXXVIII-2000", 118), ("body:42", "ORD-XXXVIII-2000", 118), ("body:42", "ORD-XXXVIII-2000", 118)]
def instr_120_defRefs : List (String × String × Nat) :=
  []
def instr_120 : Instr :=
  { code := "ACT-XI-2018",
    title := "COMSATS University Islamabad Act, 2018",
    year := 2018,
    sections := instr_120_sections,
    defs := instr_120_defs,
    internalRefs := instr_120_internalRefs,
    externalRefs := instr_120_externalRefs,
    defRefs := instr_120_defRefs }
theorem instr_120_internal : internalFaults instr_120 = [] := by decide +kernel
theorem instr_120_omitted : omittedRefFaults instr_120 = [] := by decide +kernel
theorem instr_120_external : externalFaults statuteIndex instr_120 = [("body:35", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_120_defrefs : defRefFaults instr_120 = [] := by decide +kernel

-- ORD-XLIV-1961: Conciliation Courts Ordinance, 1961
def instr_121_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "def:cognizable offence", "def:Conciliation Court", "def:Controlling Authority", "def:decree", "def:District Judge", "def:law relating to local government", "def:party", "def:prescribed", "def:Union Council", "def:ward"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/510", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionA/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionB", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionB/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionB/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/sectionB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionA/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/sectionB", omitted := false, subs := [] }]
def instr_121_defs : List String :=
  ["cognizable offence", "Conciliation Court", "Controlling Authority", "decree", "District Judge", "law relating to local government", "party", "prescribed", "Union Council", "ward"]
def instr_121_internalRefs : List (String × String × Nat) :=
  [("body:10", "5", 4), ("body:10", "8", 7), ("body:13", "11", 10), ("body:13", "12", 11), ("body:14", "4", 3)]
def instr_121_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1908", 108), ("body:2", "Punjab Local Government Ordinance, 1979", 962), ("body:2", "Sind Local Government Ordinance, 1979", 962), ("body:2", "North-West Frontier Province Local Government Ordinance, 1979", 962), ("body:2", "Baluchistan Local Government Ordinance, 1980", 962), ("body:2", "Capital Territory Local Government Ordinance, 1979", 962), ("body:2", "ACT-II-1924", 65), ("body:3", "ACT-V-1898", 109), ("body:3", "ACT-V-1908", 108), ("body:7", "ACT-XLV-1860", 652), ("body:11", "ACT-V-1908", 108), ("body:13", "ACT-V-1898", 109), ("body:14", "ACT-IX-1908", 431), ("body:15", "Evidence Act, 1892", 962), ("body:15", "ACT-V-1898", 109), ("body:15", "ACT-V-1908", 108), ("body:15", "ACT-X-1873", 558), ("body:16", "Legal Practitioners Act, 1873", 962), ("body:16", "ACT-XXXV-1973", 423), ("sch1:partI/sectionA/1", "ACT-XLV-1860", 652), ("sch1:partI/sectionA/510", "ACT-XLV-1860", 652), ("sch1:partI/sectionA/3", "ACT-XLV-1860", 652), ("sch1:partI/sectionA/4", "ACT-XLV-1860", 652), ("sch1:partI/sectionA/5", "ACT-XLV-1860", 652), ("sch1:partI/sectionA/6", "ACT-I-1871", 76), ("sch1:partII/sectionA/1", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/2", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/3", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/4", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/5", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/6", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/7", "ACT-XLV-1860", 652), ("sch1:partII/sectionA/8", "ACT-XLV-1860", 652)]
def instr_121_defRefs : List (String × String × Nat) :=
  []
def instr_121 : Instr :=
  { code := "ORD-XLIV-1961",
    title := "Conciliation Courts Ordinance, 1961",
    year := 1961,
    sections := instr_121_sections,
    defs := instr_121_defs,
    internalRefs := instr_121_internalRefs,
    externalRefs := instr_121_externalRefs,
    defRefs := instr_121_defRefs }
theorem instr_121_internal : internalFaults instr_121 = [] := by decide +kernel
theorem instr_121_omitted : omittedRefFaults instr_121 = [] := by decide +kernel
theorem instr_121_external : externalFaults statuteIndex instr_121 = [("body:2", "Punjab Local Government Ordinance, 1979"), ("body:2", "Sind Local Government Ordinance, 1979"), ("body:2", "North-West Frontier Province Local Government Ordinance, 1979"), ("body:2", "Baluchistan Local Government Ordinance, 1980"), ("body:2", "Capital Territory Local Government Ordinance, 1979"), ("body:15", "Evidence Act, 1892"), ("body:16", "Legal Practitioners Act, 1873")] := by decide +kernel
theorem instr_121_defrefs : defRefFaults instr_121 = [] := by decide +kernel

-- ORD-V-2003: Contempt of Court Ordinance, 2003
def instr_122_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "def:civil contempt", "def:criminal contempt", "def:judicial contempt", "def:notice", "def:pending proceedings", "def:personalized criticism", "def:superior court"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_122_defs : List String :=
  ["civil contempt", "criminal contempt", "judicial contempt", "notice", "pending proceedings", "personalized criticism", "superior court"]
def instr_122_internalRefs : List (String × String × Nat) :=
  []
def instr_122_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 652), ("body:20", "Contempt of Court Act, 1976", 962)]
def instr_122_defRefs : List (String × String × Nat) :=
  []
def instr_122 : Instr :=
  { code := "ORD-V-2003",
    title := "Contempt of Court Ordinance, 2003",
    year := 2003,
    sections := instr_122_sections,
    defs := instr_122_defs,
    internalRefs := instr_122_internalRefs,
    externalRefs := instr_122_externalRefs,
    defRefs := instr_122_defRefs }
theorem instr_122_internal : internalFaults instr_122 = [] := by decide +kernel
theorem instr_122_omitted : omittedRefFaults instr_122 = [] := by decide +kernel
theorem instr_122_external : externalFaults statuteIndex instr_122 = [("body:20", "Contempt of Court Act, 1976")] := by decide +kernel
theorem instr_122_defrefs : defRefFaults instr_122 = [] := by decide +kernel

-- ACT-IX-1872: Contract Act, 1872
def instr_123_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "30A", omitted := false, subs := [] },
   { ctx := "body", label := "30B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "30C", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "131", omitted := false, subs := [] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "146", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "148", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := [] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := [] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := [] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := [] },
   { ctx := "body", label := "178", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "178A", omitted := false, subs := [] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := [] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := [] },
   { ctx := "body", label := "186", omitted := false, subs := [] },
   { ctx := "body", label := "187", omitted := false, subs := [] },
   { ctx := "body", label := "188", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "189", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "190", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := [] },
   { ctx := "body", label := "192", omitted := false, subs := [] },
   { ctx := "body", label := "193", omitted := false, subs := [] },
   { ctx := "body", label := "194", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "195", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "196", omitted := false, subs := [] },
   { ctx := "body", label := "197", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "198", omitted := false, subs := [] },
   { ctx := "body", label := "199", omitted := false, subs := [] },
   { ctx := "body", label := "200", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "201", omitted := false, subs := [] },
   { ctx := "body", label := "202", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "203", omitted := false, subs := [] },
   { ctx := "body", label := "204", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := [] },
   { ctx := "body", label := "207", omitted := false, subs := [] },
   { ctx := "body", label := "208", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "209", omitted := false, subs := [] },
   { ctx := "body", label := "210", omitted := false, subs := [] },
   { ctx := "body", label := "211", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "212", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "213", omitted := false, subs := [] },
   { ctx := "body", label := "214", omitted := false, subs := [] },
   { ctx := "body", label := "215", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "217", omitted := false, subs := [] },
   { ctx := "body", label := "218", omitted := false, subs := [] },
   { ctx := "body", label := "219", omitted := false, subs := [] },
   { ctx := "body", label := "220", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "221", omitted := false, subs := [] },
   { ctx := "body", label := "222", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "223", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "224", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "225", omitted := false, subs := [] },
   { ctx := "body", label := "226", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "227", omitted := false, subs := [] },
   { ctx := "body", label := "228", omitted := false, subs := [] },
   { ctx := "body", label := "229", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "230", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "231", omitted := false, subs := [] },
   { ctx := "body", label := "232", omitted := false, subs := [] },
   { ctx := "body", label := "233", omitted := false, subs := [] },
   { ctx := "body", label := "234", omitted := false, subs := [] },
   { ctx := "body", label := "235", omitted := false, subs := [] },
   { ctx := "body", label := "236", omitted := false, subs := [] },
   { ctx := "body", label := "237", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "238", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_123_defs : List String :=
  []
def instr_123_internalRefs : List (String × String × Nat) :=
  [("body:14", "15", 14), ("body:14", "16", 15), ("body:14", "17", 16), ("body:14", "18", 17), ("body:14", "20", 20), ("body:14", "21", 21), ("body:14", "22", 22), ("body:19", "17", 16), ("body:30A", "30", 30), ("body:30B", "30A", 31), ("body:30C", "30A", 31), ("body:30C", "30B", 32), ("body:152", "151", 106), ("body:178A", "19", 18), ("body:178A", "19A", 19)]
def instr_123_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 652), ("body:15", "ACT-XLV-1860", 652), ("body:15", "ACT-XLV-1860", 652), ("body:15", "ACT-XLV-1860", 652), ("body:16", "Evidence Act, 1872", 962), ("body:23", "ACT-XLV-1860", 652), ("body:30", "ACT-XLV-1860", 652), ("body:30", "ACT-XLV-1860", 652), ("body:178", "ACT-III-1930", 795)]
def instr_123_defRefs : List (String × String × Nat) :=
  []
def instr_123 : Instr :=
  { code := "ACT-IX-1872",
    title := "Contract Act, 1872",
    year := 1872,
    sections := instr_123_sections,
    defs := instr_123_defs,
    internalRefs := instr_123_internalRefs,
    externalRefs := instr_123_externalRefs,
    defRefs := instr_123_defRefs }
theorem instr_123_internal : internalFaults instr_123 = [] := by decide +kernel
theorem instr_123_omitted : omittedRefFaults instr_123 = [] := by decide +kernel
theorem instr_123_external : externalFaults statuteIndex instr_123 = [("body:16", "Evidence Act, 1872")] := by decide +kernel
theorem instr_123_defrefs : defRefFaults instr_123 = [] := by decide +kernel

-- ORD-XXXII-1965: Control of Employment Ordinance, 1965
def instr_124_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)", "def:Board", "def:industrial undertaking", "def:Manpower Council", "def:prescribed", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_124_defs : List String :=
  ["Board", "industrial undertaking", "Manpower Council", "prescribed", "Tribunal"]
def instr_124_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "9", 8), ("body:9", "7", 6), ("body:16", "13", 12)]
def instr_124_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-X-1948", 216), ("body:7", "ORD-XXXI-1971", 116), ("body:9", "Industrial Relations Ordinance, 1969", 962), ("body:9", "ACT-V-1908", 108), ("body:9", "ACT-V-1898", 109), ("body:13", "ACT-V-1898", 109)]
def instr_124_defRefs : List (String × String × Nat) :=
  []
def instr_124 : Instr :=
  { code := "ORD-XXXII-1965",
    title := "Control of Employment Ordinance, 1965",
    year := 1965,
    sections := instr_124_sections,
    defs := instr_124_defs,
    internalRefs := instr_124_internalRefs,
    externalRefs := instr_124_externalRefs,
    defRefs := instr_124_defRefs }
theorem instr_124_internal : internalFaults instr_124 = [] := by decide +kernel
theorem instr_124_omitted : omittedRefFaults instr_124 = [] := by decide +kernel
theorem instr_124_external : externalFaults statuteIndex instr_124 = [("body:9", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_124_defrefs : defRefFaults instr_124 = [] := by decide +kernel

-- ACT-XXV-1997: Control of Narcotic Substances Act (CNSA), 1997
def instr_125_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(oa)", "scl:(vii)", "scl:(viii)", "cl:(ob)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zd)", "def:addict", "def:assets", "def:cannabis plant", "def:coca bush", "def:coca derivative", "def:coca leaf", "def:controlled delivery", "def:controlled substance", "def:conveyance", "def:Director-General", "def:foreign court", "def:freezing", "def:international convention", "def:manufactured drug", "def:medicinal hemp", "def:narcotic drug", "def:opium", "def:opium derivative", "def:opium poppy", "def:poppy straw", "def:poppy straw concentrate", "def:prescribed", "def:property", "def:psychotropic substance", "def:Special Court", "def:tracing"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "40A", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49A", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "74A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := false, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "56", omitted := false, subs := [] },
   { ctx := "sch1", label := "57", omitted := false, subs := [] },
   { ctx := "sch1", label := "58", omitted := false, subs := [] },
   { ctx := "sch1", label := "2H", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "59", omitted := false, subs := [] },
   { ctx := "sch1", label := "60", omitted := false, subs := [] },
   { ctx := "sch1", label := "61", omitted := false, subs := [] },
   { ctx := "sch1", label := "62", omitted := false, subs := ["ss:(5H)"] },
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
   { ctx := "sch1", label := "73", omitted := false, subs := [] },
   { ctx := "sch1", label := "74", omitted := false, subs := [] },
   { ctx := "sch1", label := "75", omitted := false, subs := [] },
   { ctx := "sch1", label := "76", omitted := false, subs := [] },
   { ctx := "sch1", label := "77", omitted := false, subs := [] },
   { ctx := "sch1", label := "01", omitted := false, subs := [] },
   { ctx := "sch1", label := "78", omitted := false, subs := [] },
   { ctx := "sch1", label := "79", omitted := false, subs := [] },
   { ctx := "sch1", label := "80", omitted := false, subs := [] },
   { ctx := "sch1", label := "81", omitted := false, subs := [] },
   { ctx := "sch1", label := "82", omitted := false, subs := [] },
   { ctx := "sch1", label := "83", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "01", omitted := false, subs := [] },
   { ctx := "sch1", label := "01", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "84", omitted := false, subs := [] },
   { ctx := "sch1", label := "85", omitted := false, subs := [] },
   { ctx := "sch2", label := "divisionI", omitted := false, subs := [] },
   { ctx := "sch2", label := "divisionII", omitted := false, subs := [] }]
def instr_125_defs : List String :=
  ["addict", "assets", "cannabis plant", "coca bush", "coca derivative", "coca leaf", "controlled delivery", "controlled substance", "conveyance", "Director-General", "foreign court", "freezing", "international convention", "manufactured drug", "medicinal hemp", "narcotic drug", "opium", "opium derivative", "opium poppy", "poppy straw", "poppy straw concentrate", "prescribed", "property", "psychotropic substance", "Special Court", "tracing"]
def instr_125_internalRefs : List (String × String × Nat) :=
  [("body:2", "46", 46), ("body:3", "2", 1), ("body:5", "4", 3), ("body:5", "4", 3), ("body:9", "6", 5), ("body:9", "7", 6), ("body:9", "8", 7), ("body:9", "6", 5), ("body:9", "7", 6), ("body:9", "8", 7), ("body:9", "6", 5), ("body:9", "7", 6), ("body:9", "8", 7), ("body:9", "6", 5), ("body:9", "7", 6), ("body:9", "8", 7), ("body:11", "10", 9), ("body:11", "10", 9), ("body:13", "12", 11), ("body:13", "12", 11), ("body:15", "14", 13), ("body:15", "14", 13), ("body:19", "13", 12), ("body:20", "21", 20), ("body:22", "21", 20), ("body:26", "20", 19), ("body:26", "21", 20), ("body:27", "20", 19), ("body:27", "20", 19), ("body:27", "21", 20), ("body:31", "21", 20), ("body:33", "32", 31), ("body:37", "21", 20), ("body:38", "21", 20), ("body:38", "37", 36), ("body:38", "21", 20), ("body:38", "37", 36), ("body:38", "13", 12), ("body:38", "19", 18), ("body:38", "40", 39), ("body:39", "13", 12), ("body:39", "12", 11), ("body:39", "19", 18), ("body:40A", "39", 38), ("body:40A", "40", 39), ("body:41", "37", 36), ("body:41", "40", 39), ("body:41", "37", 36), ("body:41", "40", 39), ("body:43", "39", 38), ("body:43", "44", 44), ("body:49", "45", 45), ("body:49", "46", 46), ("body:57", "56", 58), ("body:57", "37", 36), ("body:57", "33", 32), ("body:57", "39", 38), ("body:58", "57", 59), ("body:62", "63", 65), ("body:62", "38", 37), ("body:63", "40", 39), ("body:74", "33", 32)]
def instr_125_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "ACT-XV-2017", 432), ("body:12", "ACT-IV-1969", 150), ("body:12", "PO-4-1979", 726), ("body:12", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:15", "ACT-XLV-1860", 652), ("body:24", "ACT-IV-1969", 150), ("body:25", "ACT-V-1898", 109), ("body:31", "ORD-XLIX-2001", 333), ("body:31", "ACT-VII-1990", 796), ("body:31", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:33", "ACT-V-1898", 109), ("body:39", "Companies Ordinance, 1984", 962), ("body:45", "ACT-V-1898", 109), ("body:47", "ACT-V-1898", 109), ("body:47", "ACT-V-1898", 109), ("body:49A", "ACT-V-1898", 109), ("body:51", "ACT-V-1898", 109), ("body:59", "ACT-V-1898", 109), ("body:66", "ACT-XXI-1972", 238), ("body:72", "ACT-IV-1969", 150), ("body:72", "ACT-IV-1969", 150), ("body:72", "ACT-IV-1969", 150), ("body:74", "ACT-V-1898", 109), ("body:78", "Opium Act, 1857", 962), ("body:78", "Opium Act, 1878", 962), ("body:78", "Dangerous Drugs Act, 1930", 962), ("body:78", "Control of Narcotic Substances Ordinance, 1997", 962)]
def instr_125_defRefs : List (String × String × Nat) :=
  []
def instr_125 : Instr :=
  { code := "ACT-XXV-1997",
    title := "Control of Narcotic Substances Act (CNSA), 1997",
    year := 1997,
    sections := instr_125_sections,
    defs := instr_125_defs,
    internalRefs := instr_125_internalRefs,
    externalRefs := instr_125_externalRefs,
    defRefs := instr_125_defRefs }
theorem instr_125_internal : internalFaults instr_125 = [] := by decide +kernel
theorem instr_125_omitted : omittedRefFaults instr_125 = [] := by decide +kernel
theorem instr_125_external : externalFaults statuteIndex instr_125 = [("body:12", "Control of Narcotic Substances Ordinance, 1996"), ("body:39", "Companies Ordinance, 1984"), ("body:78", "Opium Act, 1857"), ("body:78", "Opium Act, 1878"), ("body:78", "Dangerous Drugs Act, 1930"), ("body:78", "Control of Narcotic Substances Ordinance, 1997")] := by decide +kernel
theorem instr_125_defrefs : defRefFaults instr_125 = [] := by decide +kernel

-- ORD-XXIV-2001: Controller General of Accounts (Appointment Functions and Powers) Ordinance, 2001
def instr_126_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:appropriation accounts", "def:Auditor General", "def:Controller General", "def:Finance Accounts"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] }]
def instr_126_defs : List String :=
  ["appropriation accounts", "Auditor General", "Controller General", "Finance Accounts"]
def instr_126_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3)]
def instr_126_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provisions Order, 2000", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_126_defRefs : List (String × String × Nat) :=
  []
def instr_126 : Instr :=
  { code := "ORD-XXIV-2001",
    title := "Controller General of Accounts (Appointment Functions and Powers) Ordinance, 2001",
    year := 2001,
    sections := instr_126_sections,
    defs := instr_126_defs,
    internalRefs := instr_126_internalRefs,
    externalRefs := instr_126_externalRefs,
    defRefs := instr_126_defRefs }
theorem instr_126_internal : internalFaults instr_126 = [] := by decide +kernel
theorem instr_126_omitted : omittedRefFaults instr_126 = [] := by decide +kernel
theorem instr_126_external : externalFaults statuteIndex instr_126 = [("body:2", "Provisions Order, 2000"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_126_defrefs : defRefFaults instr_126 = [] := by decide +kernel

-- ACT-LII-1976: Cooperative Farming Act, 1976
def instr_127_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:bye-laws", "def:committee", "def:co-operative farm", "def:District Co-operative Council", "def:District Co-operative Federation", "def:member", "def:National Co-operative Council", "def:nation building department", "def:net profits", "def:office-bearers", "def:prescribed", "def:produce index units", "def:produce income", "def:Provincial Co-operative Council", "def:Provincial Co-operative Federation", "def:Registrar", "def:rules", "def:society", "def:tenant"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "expl", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] }]
def instr_127_defs : List String :=
  ["bye-laws", "committee", "co-operative farm", "District Co-operative Council", "District Co-operative Federation", "member", "National Co-operative Council", "nation building department", "net profits", "office-bearers", "prescribed", "produce index units", "produce income", "Provincial Co-operative Council", "Provincial Co-operative Federation", "Registrar", "rules", "society", "tenant"]
def instr_127_internalRefs : List (String × String × Nat) :=
  [("body:3", "39", 38), ("body:3", "35", 34), ("body:3", "43", 42), ("body:3", "41", 40), ("body:3", "37", 36), ("body:3", "13", 12), ("body:11", "4", 3), ("body:24", "23", 22), ("body:28", "4", 3), ("body:33", "32", 31), ("body:34", "32", 31), ("body:34", "5", 4), ("body:42", "40", 39), ("body:47", "30", 29), ("body:47", "45", 44), ("body:47", "46", 45), ("body:47", "30", 29), ("body:47", "45", 44), ("body:47", "46", 45), ("body:47", "30", 29), ("body:48", "45", 44), ("body:48", "46", 45), ("body:49", "48", 47)]
def instr_127_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1925", 811), ("body:3", "ACT-XVII-1967", 926), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-VII-1925", 811), ("body:3", "Punjab Tenancy Act, 1887", 962), ("body:11", "Land Reforms Regulation, 1972", 962), ("body:57", "Co-operative Farming Ordinance, 1976", 962)]
def instr_127_defRefs : List (String × String × Nat) :=
  []
def instr_127 : Instr :=
  { code := "ACT-LII-1976",
    title := "Cooperative Farming Act, 1976",
    year := 1976,
    sections := instr_127_sections,
    defs := instr_127_defs,
    internalRefs := instr_127_internalRefs,
    externalRefs := instr_127_externalRefs,
    defRefs := instr_127_defRefs }
theorem instr_127_internal : internalFaults instr_127 = [] := by decide +kernel
theorem instr_127_omitted : omittedRefFaults instr_127 = [] := by decide +kernel
theorem instr_127_external : externalFaults statuteIndex instr_127 = [("body:3", "Companies Act, 1913"), ("body:3", "Punjab Tenancy Act, 1887"), ("body:11", "Land Reforms Regulation, 1972"), ("body:57", "Co-operative Farming Ordinance, 1976")] := by decide +kernel
theorem instr_127_defrefs : defRefFaults instr_127 = [] := by decide +kernel

-- ORD-XXXIV-1960: Cooperative Societies (Repayment of Loans) Ordinance, 1960
def instr_128_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "expl", "cl:(d)", "def:Cooperative Bank", "def:Cooperative Society", "def:loan", "def:Registrar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] }]
def instr_128_defs : List String :=
  ["Cooperative Bank", "Cooperative Society", "loan", "Registrar"]
def instr_128_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "6", 5)]
def instr_128_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cooperative Societies Act, 1912", 962), ("body:5", "ACT-V-1908", 108)]
def instr_128_defRefs : List (String × String × Nat) :=
  []
def instr_128 : Instr :=
  { code := "ORD-XXXIV-1960",
    title := "Cooperative Societies (Repayment of Loans) Ordinance, 1960",
    year := 1960,
    sections := instr_128_sections,
    defs := instr_128_defs,
    internalRefs := instr_128_internalRefs,
    externalRefs := instr_128_externalRefs,
    defRefs := instr_128_defRefs }
theorem instr_128_internal : internalFaults instr_128 = [] := by decide +kernel
theorem instr_128_omitted : omittedRefFaults instr_128 = [] := by decide +kernel
theorem instr_128_external : externalFaults statuteIndex instr_128 = [("body:2", "Cooperative Societies Act, 1912")] := by decide +kernel
theorem instr_128_defrefs : defRefFaults instr_128 = [] := by decide +kernel

-- ORD-XXXIV-1962: Copyright Ordinance, 1962
def instr_129_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "scl:(v)", "scl:(vi)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(ha)", "cl:(hb)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "cl:(va)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zcc)", "cl:(zd)", "cl:(ze)", "cl:(zf)", "cl:(zg)", "cl:(zh)", "def:adaptation", "def:architectural work of art", "def:artistic work", "def:audio-visual work", "def:author", "def:Board", "def:book", "def:calendar year", "def:cinematographic work", "def:copy", "def:counterfeit copy", "def:dramatic work", "def:engravings", "def:exclusive licence", "def:Government work", "def:infringing copy", "def:lecture", "def:literary work", "def:manuscript", "def:musical work", "def:newspapers", "def:Pakistani work", "def:performance", "def:performing rights society", "def:periodical", "def:photograph", "def:plate", "def:prescribed", "def:public libraries", "def:radio diffusion", "def:record", "def:recording", "def:rental", "def:Registrar", "def:work", "def:work of joint authorship", "def:work of sculpture"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)", "expl"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "24A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:broadcasting", "def:fixation", "def:phonogram", "def:producer of phonogram", "def:rebroadcasting"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "scl:(iii)", "scl:(iv)", "expl"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "expl", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "ss:(2)"] },
   { ctx := "body", label := "57A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:owner of copyright"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "60A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "65A", omitted := false, subs := [] },
   { ctx := "body", label := "65B", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "65C", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["cl:(a)", "cl:(ab)", "cl:(ac)", "cl:(b)", "expl"] },
   { ctx := "body", label := "66A", omitted := false, subs := [] },
   { ctx := "body", label := "66B", omitted := false, subs := [] },
   { ctx := "body", label := "66C", omitted := false, subs := [] },
   { ctx := "body", label := "66D", omitted := false, subs := [] },
   { ctx := "body", label := "66E", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "70A", omitted := false, subs := [] },
   { ctx := "body", label := "70B", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "74A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl"] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "83", omitted := true, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] }]
def instr_129_defs : List String :=
  ["adaptation", "architectural work of art", "artistic work", "audio-visual work", "author", "Board", "book", "calendar year", "cinematographic work", "copy", "counterfeit copy", "dramatic work", "engravings", "exclusive licence", "Government work", "infringing copy", "lecture", "literary work", "manuscript", "musical work", "newspapers", "Pakistani work", "performance", "performing rights society", "periodical", "photograph", "plate", "prescribed", "public libraries", "radio diffusion", "record", "recording", "rental", "Registrar", "work", "work of joint authorship", "work of sculpture", "broadcasting", "fixation", "phonogram", "producer of phonogram", "rebroadcasting", "owner of copyright"]
def instr_129_internalRefs : List (String × String × Nat) :=
  [("body:2", "45", 46), ("body:2", "24", 23), ("body:2", "44", 45), ("body:10", "53", 54), ("body:10", "54", 55), ("body:13", "53", 54), ("body:22", "53", 54), ("body:25", "24", 23), ("body:25", "24", 23), ("body:30", "10", 9), ("body:32", "31", 31), ("body:33", "32", 32), ("body:46", "78", 92), ("body:49", "47", 48), ("body:49", "48", 49), ("body:53", "13", 12), ("body:64", "63", 66), ("body:65", "79", 93), ("body:65C", "65B", 70), ("body:70A", "57A", 59), ("body:70A", "57A", 59), ("body:70B", "66", 72), ("body:70B", "66A", 73), ("body:70B", "66B", 74), ("body:70B", "66C", 75), ("body:70B", "66D", 76), ("body:75", "73", 86), ("body:75", "74", 87), ("body:75", "74A", 88), ("body:77", "76", 90), ("body:77", "4", 3), ("body:77", "6", 5), ("body:77", "76", 90), ("body:84", "83", 97), ("body:84", "3", 2), ("body:84", "83", 97)]
def instr_129_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:12", "Patents and Designs Act, 1911", 962), ("body:12", "Patents and Designs Act, 1911", 962), ("body:46", "ACT-V-1898", 109), ("body:46", "ACT-XLV-1860", 652), ("body:48", "Registration of Printing Press and Publication Ordinance, 1989", 962), ("body:57A", "ORD-XLIII-1979", 474), ("body:58", "ACT-IV-1969", 150), ("body:65B", "ACT-IV-1969", 150), ("body:65B", "ACT-IV-1969", 150), ("body:65B", "ACT-IV-1969", 150), ("body:78", "ACT-V-1908", 108), ("body:81", "ACT-XLV-1860", 652)]
def instr_129_defRefs : List (String × String × Nat) :=
  []
def instr_129 : Instr :=
  { code := "ORD-XXXIV-1962",
    title := "Copyright Ordinance, 1962",
    year := 1962,
    sections := instr_129_sections,
    defs := instr_129_defs,
    internalRefs := instr_129_internalRefs,
    externalRefs := instr_129_externalRefs,
    defRefs := instr_129_defRefs }
theorem instr_129_internal : internalFaults instr_129 = [] := by decide +kernel
theorem instr_129_omitted : omittedRefFaults instr_129 = [("body:84", "83"), ("body:84", "83")] := by decide +kernel
theorem instr_129_external : externalFaults statuteIndex instr_129 = [("body:2", "West Pakistan Press and Publications Ordinance, 1963"), ("body:12", "Patents and Designs Act, 1911"), ("body:12", "Patents and Designs Act, 1911"), ("body:48", "Registration of Printing Press and Publication Ordinance, 1989")] := by decide +kernel
theorem instr_129_defrefs : defRefFaults instr_129 = [] := by decide +kernel

-- ORD-L-2000: Corporate Industrial Restructuring Corporation Ordinance, 2000
def instr_130_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "prov", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:Administration Committee", "def:Board", "def:bonds", "def:book value", "def:Chairman", "def:Chief Executive", "def:collateral", "def:Commission", "def:Corporation", "def:director", "def:financial asset", "def:Financial Institution", "def:Government entity", "def:non-performing asset", "def:obligor", "def:regulations", "def:rules", "def:Schedule", "def:State Bank"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(bb)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "expl"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] }]
def instr_130_defs : List String :=
  ["Administration Committee", "Board", "bonds", "book value", "Chairman", "Chief Executive", "collateral", "Commission", "Corporation", "director", "financial asset", "Financial Institution", "Government entity", "non-performing asset", "obligor", "regulations", "rules", "Schedule", "State Bank"]
def instr_130_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "6", 5), ("body:2", "4", 3), ("body:5", "18", 17), ("body:6", "2", 1), ("body:8", "18", 17), ("body:11", "10", 9), ("body:18", "8", 7), ("body:19", "32", 31), ("body:20", "2", 1), ("body:35", "21", 20)]
def instr_130_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:10", "Companies Ordinance, 1984", 962), ("body:16", "ACT-XLV-1860", 652), ("body:18", "Companies Ordinance, 1984", 962), ("body:19", "ORD-LVII-1962", 49), ("body:19", "ACT-XXXIII-1956", 833), ("body:22", "ORD-LVII-1962", 49), ("body:23", "Companies Ordinance, 1984", 962), ("body:23", "Companies Ordinance, 1984", 962), ("body:23", "Companies Ordinance, 1984", 962), ("body:26", "ORD-X-1961", 87), ("body:32", "ACT-V-1908", 108), ("body:32", "ORD-LVII-1962", 49), ("body:32", "ORD-IX-1984", 564), ("body:32", "Banking Courts (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:32", "Companies Ordinance, 1984", 962), ("body:37", "Land Revenue Act, 1967", 962)]
def instr_130_defRefs : List (String × String × Nat) :=
  []
def instr_130 : Instr :=
  { code := "ORD-L-2000",
    title := "Corporate Industrial Restructuring Corporation Ordinance, 2000",
    year := 2000,
    sections := instr_130_sections,
    defs := instr_130_defs,
    internalRefs := instr_130_internalRefs,
    externalRefs := instr_130_externalRefs,
    defRefs := instr_130_defRefs }
theorem instr_130_internal : internalFaults instr_130 = [] := by decide +kernel
theorem instr_130_omitted : omittedRefFaults instr_130 = [] := by decide +kernel
theorem instr_130_external : externalFaults statuteIndex instr_130 = [("body:10", "Companies Ordinance, 1984"), ("body:18", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:32", "Banking Courts (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:32", "Companies Ordinance, 1984"), ("body:37", "Land Revenue Act, 1967")] := by decide +kernel
theorem instr_130_defrefs : defRefFaults instr_130 = [] := by decide +kernel

-- ACT-IX-2018: Corporate Rehabilitation Act, 2018
def instr_131_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "ss:(2)", "def:administrator", "def:administration committee", "def:debt", "def:Commission", "def:Court", "def:creditor", "def:debtor", "def:insolvency expert", "def:class of interests", "def:mediator", "def:Ordinance", "def:order of mediation", "def:plan of rehabilitation", "def:prescribed", "def:property", "def:qualifying creditors", "def:regulations", "def:rules", "def:security interest", "def:statement of affairs"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(c)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] }]
def instr_131_defs : List String :=
  ["administrator", "administration committee", "debt", "Commission", "Court", "creditor", "debtor", "insolvency expert", "class of interests", "mediator", "Ordinance", "order of mediation", "plan of rehabilitation", "prescribed", "property", "qualifying creditors", "regulations", "rules", "security interest", "statement of affairs"]
def instr_131_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 19), ("body:2", "26", 25), ("body:2", "6", 5), ("body:2", "5", 4), ("body:2", "10", 9), ("body:2", "10", 9), ("body:2", "7", 6), ("body:2", "9", 8), ("body:6", "17", 16), ("body:10", "8", 7), ("body:12", "14", 13), ("body:12", "17", 16), ("body:17", "10", 9), ("body:18", "22", 21), ("body:19", "18", 17), ("body:32", "20", 19)]
def instr_131_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 801), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "Companies Ordinance, 2016", 962), ("body:2", "ACT-XXXIII-1956", 833), ("body:3", "ACT-V-1908", 108), ("body:3", "ACT-V-1898", 109), ("body:6", "Insurance Ordinance, 2000", 962), ("body:19", "ORD-XLVI-2001", 265), ("body:38", "ACT-IX-1908", 431), ("body:38", "ACT-IX-1908", 431)]
def instr_131_defRefs : List (String × String × Nat) :=
  []
def instr_131 : Instr :=
  { code := "ACT-IX-2018",
    title := "Corporate Rehabilitation Act, 2018",
    year := 2018,
    sections := instr_131_sections,
    defs := instr_131_defs,
    internalRefs := instr_131_internalRefs,
    externalRefs := instr_131_externalRefs,
    defRefs := instr_131_defRefs }
theorem instr_131_internal : internalFaults instr_131 = [] := by decide +kernel
theorem instr_131_omitted : omittedRefFaults instr_131 = [] := by decide +kernel
theorem instr_131_external : externalFaults statuteIndex instr_131 = [("body:2", "Companies Ordinance, 2016"), ("body:6", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_131_defrefs : defRefFaults instr_131 = [] := by decide +kernel

-- ACT-XXXII-2016: Corporate Restructuring Companies Act, 2016
def instr_132_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "scl:(iv)", "cl:(a)", "cl:(b)", "scl:(v)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(c)", "cl:(d)", "cl:(xxi)", "cl:(xxia)", "cl:(xxii)", "ss:(2)", "def:affiliate", "def:collateral", "def:Companies Act", "def:control", "def:corporate restructuring company", "def:Commission", "def:financial asset", "def:financial institution", "def:Government Agency", "def:obligor", "def:person", "def:prescribed", "def:property", "def:regulations", "def:rules", "def:security interest", "def:SECP Act", "def:speculative transaction", "def:transferor", "def:trust", "def:vesting date"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7B", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(c)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(1)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(d)"] },
   { ctx := "body", label := "8B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] }]
def instr_132_defs : List String :=
  ["affiliate", "collateral", "Companies Act", "control", "corporate restructuring company", "Commission", "financial asset", "financial institution", "Government Agency", "obligor", "person", "prescribed", "property", "regulations", "rules", "security interest", "SECP Act", "speculative transaction", "transferor", "trust", "vesting date"]
def instr_132_internalRefs : List (String × String × Nat) :=
  [("body:2", "8A", 12), ("body:2", "6", 5), ("body:2", "6A", 6), ("body:2", "6", 5), ("body:5", "4", 3), ("body:5", "6A", 6), ("body:5", "6B", 7), ("body:5", "8A", 12), ("body:6", "6", 5), ("body:6A", "6A", 6), ("body:8A", "6", 5)]
def instr_132_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "ACT-XLII-1997", 801), ("body:5", "ORD-XLVI-2001", 265), ("body:6A", "ACT-II-1882", 882), ("body:7", "ORD-XLVI-2001", 265), ("body:7", "ORD-IX-1984", 564), ("body:7", "ACT-V-1908", 108), ("body:7", "ACT-V-1898", 109), ("body:7", "ORD-XLVI-2001", 265), ("body:7", "ORD-LVII-1962", 49), ("body:7B", "ACT-XI-2015", 147), ("body:14", "ACT-V-1908", 108), ("body:19", "Corporate Restructuring Companies (Amendment) Act, 2021", 962)]
def instr_132_defRefs : List (String × String × Nat) :=
  []
def instr_132 : Instr :=
  { code := "ACT-XXXII-2016",
    title := "Corporate Restructuring Companies Act, 2016",
    year := 2016,
    sections := instr_132_sections,
    defs := instr_132_defs,
    internalRefs := instr_132_internalRefs,
    externalRefs := instr_132_externalRefs,
    defRefs := instr_132_defRefs }
theorem instr_132_internal : internalFaults instr_132 = [] := by decide +kernel
theorem instr_132_omitted : omittedRefFaults instr_132 = [] := by decide +kernel
theorem instr_132_external : externalFaults statuteIndex instr_132 = [("body:19", "Corporate Restructuring Companies (Amendment) Act, 2021")] := by decide +kernel
theorem instr_132_defrefs : defRefFaults instr_132 = [] := by decide +kernel

-- ORD-XIII-1978: Corporation Employees (Special Powers) Ordinance, 1978
def instr_133_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:person in Corporation service"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_133_defs : List String :=
  ["person in Corporation service"]
def instr_133_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2)]
def instr_133_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-LXX-1973", 805)]
def instr_133_defRefs : List (String × String × Nat) :=
  []
def instr_133 : Instr :=
  { code := "ORD-XIII-1978",
    title := "Corporation Employees (Special Powers) Ordinance, 1978",
    year := 1978,
    sections := instr_133_sections,
    defs := instr_133_defs,
    internalRefs := instr_133_internalRefs,
    externalRefs := instr_133_externalRefs,
    defRefs := instr_133_defRefs }
theorem instr_133_internal : internalFaults instr_133 = [] := by decide +kernel
theorem instr_133_omitted : omittedRefFaults instr_133 = [] := by decide +kernel
theorem instr_133_external : externalFaults statuteIndex instr_133 = [] := by decide +kernel
theorem instr_133_defrefs : defRefFaults instr_133 = [] := by decide +kernel

-- ACT-XIV-1966: Cost and Management Accountants Act, 1966
def instr_134_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "expl", "def:associate", "def:cost and management accountant", "def:Council", "def:dissolved company", "def:fellow", "def:Institute", "def:prescribed", "def:President", "def:Register", "def:Vice-President", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "prov", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_134_defs : List String :=
  ["associate", "cost and management accountant", "Council", "dissolved company", "fellow", "Institute", "prescribed", "President", "Register", "Vice-President", "year"]
def instr_134_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "4", 3), ("body:10", "9", 8), ("body:10", "9", 8), ("body:11", "9", 8), ("body:12", "20", 19), ("body:20", "8", 7), ("body:21", "34", 33), ("body:25", "21", 20), ("body:25", "24", 23), ("body:25", "23", 22), ("body:34", "5", 4), ("body:34", "29", 28)]
def instr_134_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:18", "ORD-X-1961", 87), ("body:18", "ACT-XXXIII-1956", 833), ("body:27", "Companies Act, 1913", 962)]
def instr_134_defRefs : List (String × String × Nat) :=
  []
def instr_134 : Instr :=
  { code := "ACT-XIV-1966",
    title := "Cost and Management Accountants Act, 1966",
    year := 1966,
    sections := instr_134_sections,
    defs := instr_134_defs,
    internalRefs := instr_134_internalRefs,
    externalRefs := instr_134_externalRefs,
    defRefs := instr_134_defRefs }
theorem instr_134_internal : internalFaults instr_134 = [] := by decide +kernel
theorem instr_134_omitted : omittedRefFaults instr_134 = [] := by decide +kernel
theorem instr_134_external : externalFaults statuteIndex instr_134 = [("body:2", "Companies Act, 1913"), ("body:27", "Companies Act, 1913")] := by decide +kernel
theorem instr_134_defrefs : defRefFaults instr_134 = [] := by decide +kernel

-- ACT-XVII-2017: Costs of Litigation Act, 2017
def instr_135_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)"] }]
def instr_135_defs : List String :=
  []
def instr_135_internalRefs : List (String × String × Nat) :=
  []
def instr_135_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:3", "ACT-V-1898", 109)]
def instr_135_defRefs : List (String × String × Nat) :=
  []
def instr_135 : Instr :=
  { code := "ACT-XVII-2017",
    title := "Costs of Litigation Act, 2017",
    year := 2017,
    sections := instr_135_sections,
    defs := instr_135_defs,
    internalRefs := instr_135_internalRefs,
    externalRefs := instr_135_externalRefs,
    defRefs := instr_135_defRefs }
theorem instr_135_internal : internalFaults instr_135 = [] := by decide +kernel
theorem instr_135_omitted : omittedRefFaults instr_135 = [] := by decide +kernel
theorem instr_135_external : externalFaults statuteIndex instr_135 = [] := by decide +kernel
theorem instr_135_defrefs : defRefFaults instr_135 = [] := by decide +kernel

-- ACT-XXXVIII-1957: Cotton Act, 1957
def instr_136_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:contract", "def:cotton", "def:factory selection contract", "def:notified order", "def:pressing factory"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_136_defs : List String :=
  ["contract", "cotton", "factory selection contract", "notified order", "pressing factory"]
def instr_136_internalRefs : List (String × String × Nat) :=
  [("body:1", "6", 5)]
def instr_136_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-X-1940", 33), ("body:6", "ACT-I-1894", 409), ("body:15", "ACT-XLV-1860", 652), ("body:16", "ACT-V-1898", 109), ("body:17", "Evidence Act, 1872", 962)]
def instr_136_defRefs : List (String × String × Nat) :=
  []
def instr_136 : Instr :=
  { code := "ACT-XXXVIII-1957",
    title := "Cotton Act, 1957",
    year := 1957,
    sections := instr_136_sections,
    defs := instr_136_defs,
    internalRefs := instr_136_internalRefs,
    externalRefs := instr_136_externalRefs,
    defRefs := instr_136_defRefs }
theorem instr_136_internal : internalFaults instr_136 = [] := by decide +kernel
theorem instr_136_omitted : omittedRefFaults instr_136 = [] := by decide +kernel
theorem instr_136_external : externalFaults statuteIndex instr_136 = [("body:17", "Evidence Act, 1872")] := by decide +kernel
theorem instr_136_defrefs : defRefFaults instr_136 = [] := by decide +kernel

-- ACT-XIV-1923: Cotton Cess Act, 1923
def instr_137_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "def:Collector", "def:the Committee", "def:cotton", "def:Collector of Customs", "def:customs-port", "def:mill", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12A", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_137_defs : List String :=
  ["Collector", "the Committee", "cotton", "Collector of Customs", "customs-port", "mill", "prescribed"]
def instr_137_internalRefs : List (String × String × Nat) :=
  [("body:7", "6", 5), ("body:7", "6", 5), ("body:9", "7", 6), ("body:9", "8", 7), ("body:9", "7", 6), ("body:9", "7", 6), ("body:15", "4", 3), ("body:16", "15", 15), ("body:17", "15", 15), ("body:17", "16", 16)]
def instr_137_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-XXV-1934", 240), ("body:4", "Industrial Relations Ordinance, 1969", 962), ("body:8", "ACT-IV-1969", 150), ("body:8", "Central Board of Revenue Act, 1924", 962)]
def instr_137_defRefs : List (String × String × Nat) :=
  []
def instr_137 : Instr :=
  { code := "ACT-XIV-1923",
    title := "Cotton Cess Act, 1923",
    year := 1923,
    sections := instr_137_sections,
    defs := instr_137_defs,
    internalRefs := instr_137_internalRefs,
    externalRefs := instr_137_externalRefs,
    defRefs := instr_137_defRefs }
theorem instr_137_internal : internalFaults instr_137 = [] := by decide +kernel
theorem instr_137_omitted : omittedRefFaults instr_137 = [] := by decide +kernel
theorem instr_137_external : externalFaults statuteIndex instr_137 = [("body:4", "Industrial Relations Ordinance, 1969"), ("body:8", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_137_defrefs : defRefFaults instr_137 = [] := by decide +kernel

-- ACT-XXIII-1918: Cotton Cloth Act, 1918
def instr_138_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Controller", "def:cotton cloth", "def:standard cloth"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] }]
def instr_138_defs : List String :=
  ["Controller", "cotton cloth", "standard cloth"]
def instr_138_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "4", 3), ("body:8", "4", 3), ("body:8", "4", 3)]
def instr_138_externalRefs : List (String × String × Nat) :=
  []
def instr_138_defRefs : List (String × String × Nat) :=
  []
def instr_138 : Instr :=
  { code := "ACT-XXIII-1918",
    title := "Cotton Cloth Act, 1918",
    year := 1918,
    sections := instr_138_sections,
    defs := instr_138_defs,
    internalRefs := instr_138_internalRefs,
    externalRefs := instr_138_externalRefs,
    defRefs := instr_138_defRefs }
theorem instr_138_internal : internalFaults instr_138 = [] := by decide +kernel
theorem instr_138_omitted : omittedRefFaults instr_138 = [] := by decide +kernel
theorem instr_138_external : externalFaults statuteIndex instr_138 = [] := by decide +kernel
theorem instr_138_defrefs : defRefFaults instr_138 = [] := by decide +kernel

-- ORD-II-1944: Cotton Cloth and Yarn (Contracts) Ordinance, 1944
def instr_139_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_139_defs : List String :=
  []
def instr_139_internalRefs : List (String × String × Nat) :=
  []
def instr_139_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cotton Cloth and Yarn (Control) Order, 1943", 962)]
def instr_139_defRefs : List (String × String × Nat) :=
  []
def instr_139 : Instr :=
  { code := "ORD-II-1944",
    title := "Cotton Cloth and Yarn (Contracts) Ordinance, 1944",
    year := 1944,
    sections := instr_139_sections,
    defs := instr_139_defs,
    internalRefs := instr_139_internalRefs,
    externalRefs := instr_139_externalRefs,
    defRefs := instr_139_defRefs }
theorem instr_139_internal : internalFaults instr_139 = [] := by decide +kernel
theorem instr_139_omitted : omittedRefFaults instr_139 = [] := by decide +kernel
theorem instr_139_external : externalFaults statuteIndex instr_139 = [("body:2", "Cotton Cloth and Yarn (Control) Order, 1943")] := by decide +kernel
theorem instr_139_defrefs : defRefFaults instr_139 = [] := by decide +kernel

end PkLaw.Gen
