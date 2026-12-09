-- shard-weight: 87968 heavy=false
-- Generated shard pk-acts-15 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-LII-2001, ORD-LI-1959, ACT-XXVIII-1957, ACT-VI-2017, ACT-LIX-1973, ORD-XXII-1970, ORD-XX-1979, ORD-XX-1965-2, ACT-XXIV-1950, ORD-XXXV-1961, ORD-III-2001, ACT-XXXVII-2026, ORD-IX-2025, ORD-XVII-1961, ORD-XVII-1961-2, ACT-XLV-1860, ACT-LXXV-1976, ORD-CXXVI-2002, ACT-VII-1977, ORD-XIV-1959, ACT-XV-1920, ORD-I-1980, ACT-III-1973, ACT-III-2021, ACT-XLVIII-2023, ORD-XX-1981, ACT-VI-1996, ACT-XXVII-1976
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

-- ORD-LII-2001: Pakistan Merchant Shipping Ordinance, 2001
def instr_638_sections_0 : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "scl:(i)", "scl:(ii)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "cl:(c)", "ss:(18)", "ss:(19)", "ss:(20)", "ss:(21)", "ss:(22)", "ss:(23)", "ss:(24)", "ss:(25)", "cl:(d)", "ss:(26)", "ss:(27)", "ss:(28)", "ss:(29)", "ss:(30)", "ss:(31)", "ss:(32)", "prov", "ss:(33)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "ss:(38)", "ss:(39)", "ss:(40)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(41)", "ss:(42)", "ss:(43)", "ss:(44)", "ss:(45)", "ss:(46)", "ss:(47)", "ss:(48)", "ss:(49)", "ss:(50)", "ss:(51)", "ss:(52)", "ss:(53)", "ss:(54)", "ss:(55)", "ss:(56)", "ss:(57)", "ss:(58)", "ss:(59)", "cl:(e)", "ss:(60)", "def:apprentice", "def:bareboat or demise charter", "def:cargo ship", "def:coasts", "def:coasting ship", "def:coasting trade", "def:collision regulations", "def:company", "def:Customs collector", "def:distressed seaman", "def:fishing vessel", "def:foreign-going ship", "def:free board", "def:home-trade passenger ship", "def:Load Line Convention", "def:Maritime Board", "def:master", "def:nakhuda", "def:nuclear ship", "def:owner", "def:Pakistan consular officer", "def:Pakistani ship", "def:passenger", "def:passenger ship", "def:pilgrim", "def:pilgrim of the lowest class", "def:pilgrim ship", "def:prescribed", "def:radio installation", "def:ratification", "def:sailing vessel", "def:safety Convention", "def:safety convention certificate", "def:surveyor", "def:salvage", "def:salvor", "def:Seaman", "def:ship", "def:skipper", "def:special trade", "def:Special Trade Agreement", "def:special trade passenger", "def:special trade passenger ship", "def:tidal water", "def:valid international load line certificate", "def:valid safety convention certificate", "def:vessel", "def:wreck", "def:young person"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "79A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := [] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "94", omitted := false, subs := [] },
   { ctx := "body", label := "95", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "96", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := [] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "104", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "118", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "146", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "148", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "150", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "152", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "156", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "157", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "167", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "171", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "175", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "182", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "183", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "186", omitted := false, subs := [] },
   { ctx := "body", label := "187", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "188", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "189", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "190", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "191", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "192", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "193", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "194", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "expl", "ss:(4)"] },
   { ctx := "body", label := "195", omitted := false, subs := [] },
   { ctx := "body", label := "196", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "197", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "198", omitted := false, subs := [] },
   { ctx := "body", label := "199", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "def:officer"] },
   { ctx := "body", label := "200", omitted := false, subs := [] },
   { ctx := "body", label := "201", omitted := false, subs := [] },
   { ctx := "body", label := "202", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "203", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "204", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "207", omitted := false, subs := [] },
   { ctx := "body", label := "208", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "209", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "210", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "211", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "212", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "213", omitted := false, subs := [] },
   { ctx := "body", label := "214", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "215", omitted := false, subs := [] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "217", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "218", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "219", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "220", omitted := false, subs := [] },
   { ctx := "body", label := "221", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "222", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(2)", "def:Court", "def:proceeding", "def:Shipping Master"] },
   { ctx := "body", label := "223", omitted := false, subs := [] },
   { ctx := "body", label := "224", omitted := false, subs := [] },
   { ctx := "body", label := "225", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "226", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "227", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "228", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "229", omitted := false, subs := [] },
   { ctx := "body", label := "230", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "231", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "232", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "233", omitted := false, subs := [] },
   { ctx := "body", label := "234", omitted := false, subs := [] },
   { ctx := "body", label := "235", omitted := false, subs := [] },
   { ctx := "body", label := "236", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "237", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "238", omitted := false, subs := [] },
   { ctx := "body", label := "239", omitted := false, subs := [] },
   { ctx := "body", label := "240", omitted := false, subs := [] },
   { ctx := "body", label := "241", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "242", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "243", omitted := false, subs := [] },
   { ctx := "body", label := "244", omitted := false, subs := [] },
   { ctx := "body", label := "245", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "246", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "247", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "expl"] },
   { ctx := "body", label := "248", omitted := false, subs := [] },
   { ctx := "body", label := "249", omitted := false, subs := [] },
   { ctx := "body", label := "250", omitted := false, subs := [] },
   { ctx := "body", label := "251", omitted := false, subs := [] },
   { ctx := "body", label := "252", omitted := false, subs := [] },
   { ctx := "body", label := "253", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "254", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "255", omitted := false, subs := [] },
   { ctx := "body", label := "256", omitted := false, subs := [] },
   { ctx := "body", label := "257", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "258", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "259", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "260", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "261", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "262", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "263", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "264", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "265", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "266", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "267", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "268", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "269", omitted := false, subs := [] },
   { ctx := "body", label := "270", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "271", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "272", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "273", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(l)"] },
   { ctx := "body", label := "274", omitted := false, subs := [] },
   { ctx := "body", label := "275", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "276", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "277", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)"] },
   { ctx := "body", label := "278", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "279", omitted := false, subs := [] },
   { ctx := "body", label := "280", omitted := false, subs := ["prov", "scl:(ii)"] },
   { ctx := "body", label := "281", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(2)"] },
   { ctx := "body", label := "282", omitted := false, subs := [] },
   { ctx := "body", label := "283", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "284", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "285", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "286", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "287", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "288", omitted := false, subs := [] },
   { ctx := "body", label := "289", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "290", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "291", omitted := false, subs := [] },
   { ctx := "body", label := "292", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "293", omitted := false, subs := [] },
   { ctx := "body", label := "294", omitted := false, subs := [] },
   { ctx := "body", label := "295", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "296", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "297", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "298", omitted := false, subs := [] },
   { ctx := "body", label := "299", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "300", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "301", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "302", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "303", omitted := false, subs := [] },
   { ctx := "body", label := "304", omitted := false, subs := [] },
   { ctx := "body", label := "305", omitted := false, subs := [] },
   { ctx := "body", label := "306", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "307", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "308", omitted := false, subs := [] },
   { ctx := "body", label := "309", omitted := false, subs := [] },
   { ctx := "body", label := "310", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "311", omitted := false, subs := [] },
   { ctx := "body", label := "312", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "313", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "314", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "315", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "316", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "317", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "318", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "319", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "320", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "321", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "322", omitted := false, subs := [] },
   { ctx := "body", label := "323", omitted := false, subs := [] },
   { ctx := "body", label := "324", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "325", omitted := false, subs := [] },
   { ctx := "body", label := "326", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(3)"] },
   { ctx := "body", label := "327", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "328", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "329", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "330", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "331", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)"] },
   { ctx := "body", label := "332", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "333", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "334", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "335", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "336", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "337", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "338", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "339", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "340", omitted := false, subs := [] },
   { ctx := "body", label := "341", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "342", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "343", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "344", omitted := false, subs := [] },
   { ctx := "body", label := "345", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "346", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "347", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "348", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "prov", "ss:(6)"] },
   { ctx := "body", label := "349", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "350", omitted := false, subs := [] },
   { ctx := "body", label := "351", omitted := false, subs := [] },
   { ctx := "body", label := "352", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "353", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "354", omitted := false, subs := [] }]
def instr_638_sections_1 : List Section :=
  [{ ctx := "body", label := "355", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "356", omitted := false, subs := [] },
   { ctx := "body", label := "357", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "358", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "359", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "360", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "361", omitted := false, subs := [] },
   { ctx := "body", label := "362", omitted := false, subs := [] },
   { ctx := "body", label := "363", omitted := false, subs := [] },
   { ctx := "body", label := "364", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "365", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "366", omitted := false, subs := [] },
   { ctx := "body", label := "367", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(c)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "368", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "369", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "370", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "371", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "372", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "373", omitted := false, subs := [] },
   { ctx := "body", label := "374", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "375", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "376", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "377", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "378", omitted := false, subs := [] },
   { ctx := "body", label := "379", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "380", omitted := false, subs := [] },
   { ctx := "body", label := "381", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "382", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "383", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "384", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "385", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "386", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "387", omitted := false, subs := [] },
   { ctx := "body", label := "388", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "389", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "390", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "391", omitted := false, subs := [] },
   { ctx := "body", label := "392", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "393", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "394", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "395", omitted := false, subs := [] },
   { ctx := "body", label := "396", omitted := false, subs := [] },
   { ctx := "body", label := "397", omitted := false, subs := [] },
   { ctx := "body", label := "398", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "399", omitted := false, subs := [] },
   { ctx := "body", label := "400", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "401", omitted := false, subs := [] },
   { ctx := "body", label := "402", omitted := false, subs := [] },
   { ctx := "body", label := "403", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "404", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl", "ss:(2)"] },
   { ctx := "body", label := "405", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "406", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "407", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "408", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "409", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "410", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "411", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "412", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "413", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "414", omitted := false, subs := [] },
   { ctx := "body", label := "415", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "416", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "417", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "418", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "419", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "420", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "421", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "422", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "423", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "424", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "ss:(5)"] },
   { ctx := "body", label := "425", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)"] },
   { ctx := "body", label := "426", omitted := false, subs := [] },
   { ctx := "body", label := "427", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "428", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "429", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "430", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "431", omitted := false, subs := [] },
   { ctx := "body", label := "432", omitted := false, subs := [] },
   { ctx := "body", label := "433", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "434", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "435", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "436", omitted := false, subs := [] },
   { ctx := "body", label := "437", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "438", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "439", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "440", omitted := false, subs := [] },
   { ctx := "body", label := "441", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "442", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "443", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "444", omitted := false, subs := [] },
   { ctx := "body", label := "445", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "446", omitted := false, subs := [] },
   { ctx := "body", label := "447", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "448", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "449", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "450", omitted := false, subs := [] },
   { ctx := "body", label := "451", omitted := false, subs := [] },
   { ctx := "body", label := "452", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "453", omitted := false, subs := [] },
   { ctx := "body", label := "454", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "455", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "456", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "457", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "458", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "459", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "460", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "461", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "462", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "463", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "464", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "465", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "466", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "467", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "468", omitted := false, subs := [] },
   { ctx := "body", label := "469", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "470", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "471", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "472", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "473", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "474", omitted := false, subs := [] },
   { ctx := "body", label := "475", omitted := false, subs := [] },
   { ctx := "body", label := "476", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "477", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "478", omitted := false, subs := [] },
   { ctx := "body", label := "479", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "480", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "481", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "482", omitted := false, subs := [] },
   { ctx := "body", label := "483", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "484", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "485", omitted := false, subs := [] },
   { ctx := "body", label := "486", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "487", omitted := false, subs := [] },
   { ctx := "body", label := "488", omitted := false, subs := [] },
   { ctx := "body", label := "489", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "490", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "491", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "492", omitted := false, subs := [] },
   { ctx := "body", label := "493", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "494", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "495", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "496", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "497", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "498", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "499", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "500", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "501", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "502", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "503", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "504", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)"] },
   { ctx := "body", label := "505", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "506", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "507", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "508", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "509", omitted := false, subs := [] },
   { ctx := "body", label := "510", omitted := false, subs := [] },
   { ctx := "body", label := "511", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "512", omitted := false, subs := [] },
   { ctx := "body", label := "513", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)"] },
   { ctx := "body", label := "514", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "515", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "516", omitted := false, subs := [] },
   { ctx := "body", label := "517", omitted := false, subs := [] },
   { ctx := "body", label := "518", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "519", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "520", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "521", omitted := false, subs := [] },
   { ctx := "body", label := "522", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "523", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "524", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "525", omitted := false, subs := ["ss:(4)"] },
   { ctx := "body", label := "526", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "527", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "528", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "529", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "530", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "531", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "532", omitted := false, subs := [] },
   { ctx := "body", label := "533", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "534", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "535", omitted := false, subs := ["ss:(1)", "expl", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "536", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "537", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "538", omitted := false, subs := [] },
   { ctx := "body", label := "539", omitted := false, subs := [] },
   { ctx := "body", label := "540", omitted := false, subs := [] },
   { ctx := "body", label := "541", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "542", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "543", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "544", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "545", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "546", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "cl:(c)"] },
   { ctx := "body", label := "547", omitted := false, subs := [] },
   { ctx := "body", label := "548", omitted := false, subs := [] },
   { ctx := "body", label := "549", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "550", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "551", omitted := false, subs := [] },
   { ctx := "body", label := "552", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "scl:(iv)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "def:chemical tanker", "def:convention", "def:convention country", "def:Director-General", "def:existing ship", "def:garbage", "def:harmful substance", "def:instantaneous rate of discharge of oil content", "def:marine environment", "def:nearest land", "def:new ship", "def:oil", "def:oily mixture", "def:oil tanker", "def:off-shore installation", "def:sewage", "def:ship", "def:special area"] },
   { ctx := "body", label := "553", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)"] },
   { ctx := "body", label := "554", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "555", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "556", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "557", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "558", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "559", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "560", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "561", omitted := false, subs := [] },
   { ctx := "body", label := "562", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "563", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "564", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "565", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "566", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "567", omitted := false, subs := [] },
   { ctx := "body", label := "568", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "569", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "570", omitted := false, subs := [] },
   { ctx := "body", label := "571", omitted := false, subs := [] },
   { ctx := "body", label := "572", omitted := false, subs := [] },
   { ctx := "body", label := "573", omitted := false, subs := [] },
   { ctx := "body", label := "574", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "575", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "576", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "577", omitted := false, subs := [] },
   { ctx := "body", label := "578", omitted := false, subs := [] },
   { ctx := "body", label := "579", omitted := false, subs := [] },
   { ctx := "body", label := "580", omitted := false, subs := [] },
   { ctx := "body", label := "581", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "582", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "583", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "584", omitted := false, subs := [] },
   { ctx := "body", label := "585", omitted := false, subs := [] },
   { ctx := "body", label := "586", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "587", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "588", omitted := false, subs := [] },
   { ctx := "body", label := "589", omitted := false, subs := [] },
   { ctx := "body", label := "590", omitted := false, subs := [] },
   { ctx := "body", label := "591", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "592", omitted := false, subs := [] },
   { ctx := "body", label := "593", omitted := false, subs := [] },
   { ctx := "body", label := "594", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "595", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "596", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "597", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "598", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "599", omitted := false, subs := [] },
   { ctx := "body", label := "600", omitted := false, subs := [] },
   { ctx := "body", label := "601", omitted := false, subs := [] },
   { ctx := "body", label := "602", omitted := false, subs := [] },
   { ctx := "body", label := "603", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "604", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "605", omitted := false, subs := [] },
   { ctx := "body", label := "606", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "607", omitted := false, subs := [] },
   { ctx := "body", label := "608", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "609", omitted := false, subs := [] },
   { ctx := "body", label := "610", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "20", omitted := false, subs := [] }]
def instr_638_sections : List Section :=
  instr_638_sections_0 ++ (instr_638_sections_1)
def instr_638_defs : List String :=
  ["apprentice", "bareboat or demise charter", "cargo ship", "coasts", "coasting ship", "coasting trade", "collision regulations", "company", "Customs collector", "distressed seaman", "fishing vessel", "foreign-going ship", "free board", "home-trade passenger ship", "Load Line Convention", "Maritime Board", "master", "nakhuda", "nuclear ship", "owner", "Pakistan consular officer", "Pakistani ship", "passenger", "passenger ship", "pilgrim", "pilgrim of the lowest class", "pilgrim ship", "prescribed", "radio installation", "ratification", "sailing vessel", "safety Convention", "safety convention certificate", "surveyor", "salvage", "salvor", "Seaman", "ship", "skipper", "special trade", "Special Trade Agreement", "special trade passenger", "special trade passenger ship", "tidal water", "valid international load line certificate", "valid safety convention certificate", "vessel", "wreck", "young person", "officer", "Court", "proceeding", "Shipping Master", "chemical tanker", "convention", "convention country", "Director-General", "existing ship", "garbage", "harmful substance", "instantaneous rate of discharge of oil content", "marine environment", "nearest land", "new ship", "oil", "oily mixture", "oil tanker", "off-shore installation", "sewage", "special area"]
def instr_638_internalRefs_0 : List (String × String × Nat) :=
  [("body:2", "411", 411), ("body:2", "481", 481), ("body:2", "4", 3), ("body:4", "3", 2), ("body:76", "79", 78), ("body:79A", "79", 78), ("body:82", "76", 75), ("body:82", "77", 76), ("body:82", "81", 81), ("body:83", "82", 82), ("body:88", "86", 86), ("body:89", "79", 78), ("body:89", "79", 78), ("body:89", "86", 86), ("body:92", "100", 100), ("body:95", "94", 94), ("body:96", "105", 105), ("body:101", "100", 100), ("body:107", "108", 108), ("body:113", "110", 110), ("body:113", "111", 111), ("body:113", "112", 112), ("body:114", "110", 110), ("body:114", "111", 111), ("body:114", "112", 112), ("body:114", "110", 110), ("body:114", "111", 111), ("body:114", "112", 112), ("body:114", "112", 112), ("body:116", "112", 112), ("body:118", "119", 119), ("body:126", "125", 125), ("body:126", "125", 125), ("body:126", "125", 125), ("body:126", "125", 125), ("body:127", "125", 125), ("body:130", "125", 125), ("body:130", "125", 125), ("body:140", "128", 128), ("body:142", "141", 141), ("body:142", "141", 141), ("body:145", "181", 181), ("body:148", "204", 204), ("body:151", "149", 149), ("body:151", "150", 150), ("body:187", "197", 197), ("body:187", "188", 188), ("body:188", "156", 156), ("body:194", "197", 197), ("body:195", "194", 194), ("body:199", "93", 93), ("body:202", "334", 334), ("body:202", "388", 388), ("body:222", "230", 230), ("body:225", "224", 224), ("body:226", "227", 227), ("body:226", "227", 227), ("body:227", "223", 223), ("body:229", "227", 227), ("body:229", "228", 228), ("body:231", "226", 226), ("body:231", "228", 228), ("body:233", "100", 100), ("body:247", "271", 271), ("body:259", "257", 257), ("body:267", "248", 248), ("body:273", "272", 272), ("body:274", "273", 273), ("body:275", "342", 342), ("body:276", "272", 272), ("body:276", "277", 277), ("body:276", "278", 278), ("body:276", "272", 272), ("body:276", "278", 278), ("body:277", "276", 276), ("body:278", "276", 276), ("body:279", "278", 278), ("body:280", "273", 273), ("body:280", "278", 278), ("body:284", "272", 272), ("body:285", "284", 284), ("body:287", "283", 283), ("body:287", "274", 274), ("body:287", "282", 282), ("body:287", "284", 284), ("body:287", "286", 286), ("body:287", "284", 284), ("body:287", "285", 285), ("body:296", "295", 295), ("body:298", "297", 297), ("body:298", "297", 297), ("body:300", "272", 272), ("body:300", "282", 282), ("body:300", "289", 289), ("body:300", "298", 298), ("body:300", "278", 278), ("body:306", "305", 305), ("body:306", "307", 307), ("body:307", "272", 272), ("body:309", "305", 305), ("body:309", "306", 306), ("body:309", "308", 308), ("body:309", "307", 307), ("body:312", "318", 318), ("body:316", "315", 315), ("body:317", "313", 313), ("body:317", "314", 314), ("body:317", "315", 315), ("body:317", "315", 315), ("body:317", "315", 315), ("body:317", "315", 315), ("body:318", "315", 315), ("body:318", "317", 317), ("body:321", "320", 320), ("body:321", "318", 318), ("body:321", "320", 320), ("body:321", "324", 324), ("body:321", "320", 320), ("body:326", "205", 205), ("body:326", "308", 308), ("body:326", "315", 315), ("body:326", "317", 317), ("body:326", "320", 320), ("body:326", "322", 322), ("body:330", "329", 329), ("body:330", "329", 329), ("body:331", "330", 330), ("body:331", "332", 332), ("body:332", "328", 328), ("body:332", "330", 330), ("body:332", "331", 331), ("body:334", "258", 258), ("body:337", "335", 335), ("body:337", "425", 425), ("body:338", "331", 331), ("body:341", "331", 331), ("body:341", "338", 338), ("body:341", "338", 338), ("body:342", "328", 328), ("body:342", "331", 331), ("body:342", "341", 341), ("body:342", "347", 347), ("body:343", "331", 331), ("body:343", "341", 341), ("body:343", "347", 347), ("body:345", "335", 335), ("body:345", "347", 347), ("body:346", "329", 329), ("body:346", "330", 330), ("body:346", "347", 347), ("body:347", "335", 335), ("body:347", "336", 336), ("body:347", "328", 328), ("body:347", "330", 330), ("body:347", "331", 331), ("body:347", "341", 341), ("body:348", "347", 347), ("body:349", "342", 342), ("body:353", "125", 125), ("body:353", "347", 347), ("body:354", "342", 342)]
def instr_638_internalRefs_1 : List (String × String × Nat) :=
  [("body:354", "343", 343), ("body:354", "345", 345), ("body:354", "346", 346), ("body:354", "347", 347), ("body:355", "345", 345), ("body:355", "394", 394), ("body:356", "263", 263), ("body:356", "342", 342), ("body:356", "347", 347), ("body:356", "353", 353), ("body:357", "342", 342), ("body:357", "347", 347), ("body:357", "353", 353), ("body:358", "357", 357), ("body:360", "382", 382), ("body:364", "362", 362), ("body:364", "363", 363), ("body:364", "366", 366), ("body:364", "367", 367), ("body:368", "358", 358), ("body:368", "358", 358), ("body:368", "358", 358), ("body:368", "358", 358), ("body:369", "367", 367), ("body:369", "368", 368), ("body:374", "400", 400), ("body:374", "400", 400), ("body:376", "360", 360), ("body:376", "374", 374), ("body:376", "400", 400), ("body:377", "362", 362), ("body:377", "363", 363), ("body:377", "364", 364), ("body:377", "374", 374), ("body:378", "366", 366), ("body:378", "374", 374), ("body:388", "389", 389), ("body:388", "389", 389), ("body:389", "388", 388), ("body:389", "388", 388), ("body:390", "389", 389), ("body:401", "400", 400), ("body:401", "400", 400), ("body:408", "339", 339), ("body:411", "412", 412), ("body:411", "413", 413), ("body:426", "425", 425), ("body:435", "433", 433), ("body:436", "433", 433), ("body:442", "443", 443), ("body:442", "439", 439), ("body:443", "449", 449), ("body:443", "449", 449), ("body:450", "13", 12), ("body:453", "452", 452), ("body:457", "13", 12), ("body:458", "454", 454), ("body:459", "427", 427), ("body:459", "437", 437), ("body:459", "438", 438), ("body:459", "439", 439), ("body:459", "440", 440), ("body:459", "441", 441), ("body:459", "445", 445), ("body:459", "446", 446), ("body:459", "448", 448), ("body:460", "449", 449), ("body:461", "2", 1), ("body:461", "605", 605), ("body:468", "462", 462), ("body:468", "263", 263), ("body:468", "266", 266), ("body:468", "462", 462), ("body:472", "471", 471), ("body:473", "472", 472), ("body:481", "472", 472), ("body:481", "472", 472), ("body:481", "415", 415), ("body:481", "471", 471), ("body:482", "470", 470), ("body:482", "471", 471), ("body:482", "472", 472), ("body:486", "471", 471), ("body:489", "471", 471), ("body:489", "481", 481), ("body:489", "415", 415), ("body:493", "481", 481), ("body:494", "486", 486), ("body:494", "489", 489), ("body:494", "493", 493), ("body:494", "474", 474), ("body:494", "478", 478), ("body:494", "479", 479), ("body:495", "494", 494), ("body:495", "489", 489), ("body:495", "486", 486), ("body:495", "489", 489), ("body:495", "489", 489), ("body:495", "486", 486)]
def instr_638_internalRefs_2 : List (String × String × Nat) :=
  [("body:496", "500", 500), ("body:504", "165", 165), ("body:507", "471", 471), ("body:512", "511", 511), ("body:519", "518", 518), ("body:520", "518", 518), ("body:524", "513", 513), ("body:524", "517", 517), ("body:524", "518", 518), ("body:525", "504", 504), ("body:529", "528", 528), ("body:529", "513", 513), ("body:529", "528", 528), ("body:530", "528", 528), ("body:530", "529", 529), ("body:532", "528", 528), ("body:532", "529", 529), ("body:534", "535", 535), ("body:535", "536", 536), ("body:535", "537", 537), ("body:536", "537", 537), ("body:536", "538", 538), ("body:537", "541", 541), ("body:540", "541", 541), ("body:540", "542", 542), ("body:541", "542", 542), ("body:543", "541", 541), ("body:543", "542", 542), ("body:543", "545", 545), ("body:544", "530", 530), ("body:544", "535", 535), ("body:544", "542", 542), ("body:544", "535", 535), ("body:545", "541", 541), ("body:545", "542", 542), ("body:545", "536", 536), ("body:546", "541", 541), ("body:546", "542", 542), ("body:546", "541", 541), ("body:546", "542", 542), ("body:551", "549", 549), ("body:551", "550", 550), ("body:558", "555", 555), ("body:558", "556", 556), ("body:563", "562", 562), ("body:568", "567", 567), ("body:569", "568", 568), ("body:570", "567", 567), ("body:570", "568", 568), ("body:572", "568", 568), ("body:572", "569", 569), ("body:573", "568", 568), ("body:574", "567", 567), ("body:574", "568", 568), ("body:574", "570", 570), ("body:574", "567", 567), ("body:574", "568", 568), ("body:574", "570", 570), ("body:575", "559", 559), ("body:575", "563", 563), ("body:576", "94", 94), ("body:576", "480", 480), ("body:576", "483", 483), ("body:583", "471", 471), ("body:594", "13", 12), ("body:596", "471", 471), ("body:598", "597", 597), ("body:599", "598", 598)]
def instr_638_internalRefs : List (String × String × Nat) :=
  instr_638_internalRefs_0 ++ (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2))
def instr_638_externalRefs : List (String × String × Nat) :=
  [("body:1", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Pakistan Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-IV-1969", 150), ("body:11", "ACT-I-1917", 341), ("body:13", "ACT-II-1951", 591), ("body:34", "ACT-XXXIX-1925", 838), ("body:79A", "ACT-XV-1908", 695), ("body:79A", "ACT-XV-1908", 695), ("body:89", "the Constitution", 962), ("body:91", "ACT-I-1917", 341), ("body:156", "ACT-X-1940", 33), ("body:177", "ACT-XXXIX-1925", 838), ("body:208", "ACT-V-1898", 109), ("body:227", "ACT-IX-1908", 431), ("body:228", "ACT-IX-1908", 431), ("body:329", "ACT-I-1917", 341), ("body:382", "ACT-IV-1884", 233), ("body:527", "ACT-XV-1908", 695), ("body:564", "ACT-XV-1908", 695), ("body:576", "ACT-XLV-1860", 652), ("body:580", "ACT-V-1898", 109), ("body:604", "ACT-V-1898", 109), ("body:604", "ACT-V-1898", 109), ("sch1:1", "Coasting Vessels Act, 1838", 962), ("sch1:2", "Registration of Ships Act, 1841", 962), ("sch1:3", "Registration of Ships Act, 1841", 962), ("sch1:4", "Merchant Shipping Act, 1923", 962), ("sch1:5", "Merchant Seamen (Litigation) Act, 1946", 962), ("sch1:6", "Merchant Shipping (National Colours) Act, 1949", 962), ("sch1:7", "Control of Shipping Ordinance, 1959", 962), ("sch1:1", "Merchant Shipping Act, 1894", 962), ("sch1:2", "Merchant Shipping Act, 1897", 962), ("sch1:3", "Merchant Shipping (Liability of Ship owners) Act, 1898", 962), ("sch1:4", "Merchant Shipping (Mercantile Marine Fund) Act, 1898", 962), ("sch1:5", "Merchant Shipping (Liability of Ship owners and others) Act, 1900", 962), ("sch1:6", "Merchant Shipping Act, 1906", 962), ("sch1:7", "Merchant Shipping Act, 1907", 962), ("sch1:8", "Merchant Shipping (Seamen's Allotment) Act, 1911", 962), ("sch1:9", "Merchant Shipping Act, 1911", 962), ("sch1:10", "Merchant Shipping (Certificates) Act, 1914", 962), ("sch1:11", "Merchant Shipping (Certificates) Act, 1914", 962), ("sch1:12", "Merchant Shipping (Salvage) Act, 1916", 962), ("sch1:13", "Merchant Shipping (Wireless Telegraphy) Act, 1919", 962), ("sch1:14", "Merchant Shipping Act, 1921", 962), ("sch1:15", "Merchant Shipping Acts (Amendment) Act, 1923", 962), ("sch1:16", "Merchant Shipping (Equivalent Provisions) Act, 1925", 962), ("sch1:17", "Merchant Shipping (Safety and Load Line Conventions) Act, 1932", 962), ("sch1:19", "Merchant Shipping (Superannuation Contribution) Act, 1937", 962), ("sch1:20", "Merchant Shipping (Salvage) Act, 1940", 962)]
def instr_638_defRefs : List (String × String × Nat) :=
  [("body:358", "ship", 37)]
def instr_638 : Instr :=
  { code := "ORD-LII-2001",
    title := "Pakistan Merchant Shipping Ordinance, 2001",
    year := 2001,
    sections := instr_638_sections,
    defs := instr_638_defs,
    internalRefs := instr_638_internalRefs,
    externalRefs := instr_638_externalRefs,
    defRefs := instr_638_defRefs }
def instr_638_internal_expected_0 : List (String × String) :=
  []
theorem instr_638_internal_0 : internalFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_internal_expected_0 := by decide +kernel
def instr_638_internal_expected_1 : List (String × String) :=
  []
theorem instr_638_internal_1 : internalFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_internal_expected_1 := by decide +kernel
def instr_638_internal_expected_2 : List (String × String) :=
  []
theorem instr_638_internal_2 : internalFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_internal_expected_2 := by decide +kernel
theorem instr_638_internal : internalFaults instr_638 = instr_638_internal_expected_0 ++ (instr_638_internal_expected_1 ++ (instr_638_internal_expected_2)) :=
  ((splitInternal instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2)) rfl rfl).trans
    (appEq instr_638_internal_0 ((splitInternal (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2) rfl rfl).trans
    (appEq instr_638_internal_1 instr_638_internal_2))))
def instr_638_omitted_expected_0 : List (String × String) :=
  []
theorem instr_638_omitted_0 : omittedRefFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_omitted_expected_0 := by decide +kernel
def instr_638_omitted_expected_1 : List (String × String) :=
  []
theorem instr_638_omitted_1 : omittedRefFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_omitted_expected_1 := by decide +kernel
def instr_638_omitted_expected_2 : List (String × String) :=
  []
theorem instr_638_omitted_2 : omittedRefFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_omitted_expected_2 := by decide +kernel
theorem instr_638_omitted : omittedRefFaults instr_638 = instr_638_omitted_expected_0 ++ (instr_638_omitted_expected_1 ++ (instr_638_omitted_expected_2)) :=
  ((splitOmitted instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2)) rfl rfl).trans
    (appEq instr_638_omitted_0 ((splitOmitted (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2) rfl rfl).trans
    (appEq instr_638_omitted_1 instr_638_omitted_2))))
theorem instr_638_external : externalFaults statuteIndex instr_638 = [("body:1", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Pakistan Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Companies Ordinance, 1984"), ("body:89", "the Constitution"), ("sch1:1", "Coasting Vessels Act, 1838"), ("sch1:2", "Registration of Ships Act, 1841"), ("sch1:3", "Registration of Ships Act, 1841"), ("sch1:4", "Merchant Shipping Act, 1923"), ("sch1:5", "Merchant Seamen (Litigation) Act, 1946"), ("sch1:6", "Merchant Shipping (National Colours) Act, 1949"), ("sch1:7", "Control of Shipping Ordinance, 1959"), ("sch1:1", "Merchant Shipping Act, 1894"), ("sch1:2", "Merchant Shipping Act, 1897"), ("sch1:3", "Merchant Shipping (Liability of Ship owners) Act, 1898"), ("sch1:4", "Merchant Shipping (Mercantile Marine Fund) Act, 1898"), ("sch1:5", "Merchant Shipping (Liability of Ship owners and others) Act, 1900"), ("sch1:6", "Merchant Shipping Act, 1906"), ("sch1:7", "Merchant Shipping Act, 1907"), ("sch1:8", "Merchant Shipping (Seamen's Allotment) Act, 1911"), ("sch1:9", "Merchant Shipping Act, 1911"), ("sch1:10", "Merchant Shipping (Certificates) Act, 1914"), ("sch1:11", "Merchant Shipping (Certificates) Act, 1914"), ("sch1:12", "Merchant Shipping (Salvage) Act, 1916"), ("sch1:13", "Merchant Shipping (Wireless Telegraphy) Act, 1919"), ("sch1:14", "Merchant Shipping Act, 1921"), ("sch1:15", "Merchant Shipping Acts (Amendment) Act, 1923"), ("sch1:16", "Merchant Shipping (Equivalent Provisions) Act, 1925"), ("sch1:17", "Merchant Shipping (Safety and Load Line Conventions) Act, 1932"), ("sch1:19", "Merchant Shipping (Superannuation Contribution) Act, 1937"), ("sch1:20", "Merchant Shipping (Salvage) Act, 1940")] := by decide +kernel
theorem instr_638_defrefs : defRefFaults instr_638 = [] := by decide +kernel

-- ORD-LI-1959: Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959
def instr_639_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Academy", "def:certificate", "def:degree"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] }]
def instr_639_defs : List String :=
  ["Academy", "certificate", "degree"]
def instr_639_internalRefs : List (String × String × Nat) :=
  []
def instr_639_externalRefs : List (String × String × Nat) :=
  [("body:3", "Pakistan Military Academy (Degrees and Certificates) (Amendment) Ordinance, 1962", 962)]
def instr_639_defRefs : List (String × String × Nat) :=
  []
def instr_639 : Instr :=
  { code := "ORD-LI-1959",
    title := "Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959",
    year := 1959,
    sections := instr_639_sections,
    defs := instr_639_defs,
    internalRefs := instr_639_internalRefs,
    externalRefs := instr_639_externalRefs,
    defRefs := instr_639_defRefs }
theorem instr_639_internal : internalFaults instr_639 = [] := by decide +kernel
theorem instr_639_omitted : omittedRefFaults instr_639 = [] := by decide +kernel
theorem instr_639_external : externalFaults statuteIndex instr_639 = [("body:3", "Pakistan Military Academy (Degrees and Certificates) (Amendment) Ordinance, 1962")] := by decide +kernel
theorem instr_639_defrefs : defRefFaults instr_639 = [] := by decide +kernel

-- ACT-XXVIII-1957: Pakistan Names and Emblems (Prevention of Unauthorized Use) Act, 1957
def instr_640_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:competent authority", "def:design", "def:emblem", "def:name", "def:patent", "def:trade-mark"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] }]
def instr_640_defs : List String :=
  ["competent authority", "design", "emblem", "name", "patent", "trade-mark"]
def instr_640_internalRefs : List (String × String × Nat) :=
  []
def instr_640_externalRefs : List (String × String × Nat) :=
  [("body:2", "Patents and Designs Act, 1911", 962), ("body:2", "Patents and Designs Act, 1911", 962), ("body:2", "Trade Marks Act, 1940", 962)]
def instr_640_defRefs : List (String × String × Nat) :=
  []
def instr_640 : Instr :=
  { code := "ACT-XXVIII-1957",
    title := "Pakistan Names and Emblems (Prevention of Unauthorized Use) Act, 1957",
    year := 1957,
    sections := instr_640_sections,
    defs := instr_640_defs,
    internalRefs := instr_640_internalRefs,
    externalRefs := instr_640_externalRefs,
    defRefs := instr_640_defRefs }
theorem instr_640_internal : internalFaults instr_640 = [] := by decide +kernel
theorem instr_640_omitted : omittedRefFaults instr_640 = [] := by decide +kernel
theorem instr_640_external : externalFaults statuteIndex instr_640 = [("body:2", "Patents and Designs Act, 1911"), ("body:2", "Patents and Designs Act, 1911"), ("body:2", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_640_defrefs : defRefFaults instr_640 = [] := by decide +kernel

-- ACT-VI-2017: Pakistan National Accreditation Council (PNAC) Act, 2017
def instr_641_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "def:Board", "def:Chairman", "def:Conformity Assessment Body", "def:Council", "def:Director-General", "def:Executive Committee", "def:MLA", "def:MRA", "def:prescribed", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] }]
def instr_641_defs : List String :=
  ["Board", "Chairman", "Conformity Assessment Body", "Council", "Director-General", "Executive Committee", "MLA", "MRA", "prescribed", "rules"]
def instr_641_internalRefs : List (String × String × Nat) :=
  [("body:2", "7", 6), ("body:2", "3", 2), ("body:2", "11", 10), ("body:2", "26", 25), ("body:13", "8", 7), ("body:14", "24", 23), ("body:17", "18", 17), ("body:18", "17", 16), ("body:18", "17", 16), ("body:20", "17", 16), ("body:20", "18", 17)]
def instr_641_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-V-1898", 109), ("body:23", "ACT-XLV-1860", 652)]
def instr_641_defRefs : List (String × String × Nat) :=
  []
def instr_641 : Instr :=
  { code := "ACT-VI-2017",
    title := "Pakistan National Accreditation Council (PNAC) Act, 2017",
    year := 2017,
    sections := instr_641_sections,
    defs := instr_641_defs,
    internalRefs := instr_641_internalRefs,
    externalRefs := instr_641_externalRefs,
    defRefs := instr_641_defRefs }
theorem instr_641_internal : internalFaults instr_641 = [] := by decide +kernel
theorem instr_641_omitted : omittedRefFaults instr_641 = [] := by decide +kernel
theorem instr_641_external : externalFaults statuteIndex instr_641 = [] := by decide +kernel
theorem instr_641_defrefs : defRefFaults instr_641 = [] := by decide +kernel

-- ACT-LIX-1973: Pakistan National Council of the Arts Act, 1973
def instr_642_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:artistic activity", "def:Board", "def:Chairman", "def:Council", "def:Director-General"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_642_defs : List String :=
  ["artistic activity", "Board", "Chairman", "Council", "Director-General"]
def instr_642_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "3", 2)]
def instr_642_externalRefs : List (String × String × Nat) :=
  [("body:9", "Chartered Accountants Ordinance, 1961", 962)]
def instr_642_defRefs : List (String × String × Nat) :=
  []
def instr_642 : Instr :=
  { code := "ACT-LIX-1973",
    title := "Pakistan National Council of the Arts Act, 1973",
    year := 1973,
    sections := instr_642_sections,
    defs := instr_642_defs,
    internalRefs := instr_642_internalRefs,
    externalRefs := instr_642_externalRefs,
    defRefs := instr_642_defRefs }
theorem instr_642_internal : internalFaults instr_642 = [] := by decide +kernel
theorem instr_642_omitted : omittedRefFaults instr_642 = [] := by decide +kernel
theorem instr_642_external : externalFaults statuteIndex instr_642 = [("body:9", "Chartered Accountants Ordinance, 1961")] := by decide +kernel
theorem instr_642_defrefs : defRefFaults instr_642 = [] := by decide +kernel

-- ORD-XXII-1970: Pakistan National Service Ordinance, 1970
def instr_643_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "cl:(g)", "def:employer", "def:essential service", "def:establishment", "def:matriculate", "def:national service", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] }]
def instr_643_defs : List String :=
  ["employer", "essential service", "establishment", "matriculate", "national service", "prescribed"]
def instr_643_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:5", "4", 3), ("body:7", "6", 5), ("body:8", "6", 5), ("body:8A", "5", 4), ("body:8A", "7", 6), ("body:8A", "8", 7), ("body:9", "3", 2), ("body:9", "4", 3), ("body:9", "5", 4), ("body:10", "9", 9), ("body:12", "9", 9), ("body:13", "7", 6), ("body:14", "3", 2), ("body:14", "5", 4), ("body:14", "7", 6), ("body:14", "8", 7), ("body:14", "10", 10), ("body:14", "12", 12), ("body:14", "13", 13), ("body:15", "5", 4), ("body:15", "7", 6), ("body:15", "8", 7), ("body:15", "9", 9), ("body:15", "7", 6)]
def instr_643_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XXXIX-1952", 584), ("body:7", "ORD-XXXV-1961", 646), ("body:7", "ACT-VI-1953", 578), ("body:15", "ACT-VI-1953", 578)]
def instr_643_defRefs : List (String × String × Nat) :=
  []
def instr_643 : Instr :=
  { code := "ORD-XXII-1970",
    title := "Pakistan National Service Ordinance, 1970",
    year := 1970,
    sections := instr_643_sections,
    defs := instr_643_defs,
    internalRefs := instr_643_internalRefs,
    externalRefs := instr_643_externalRefs,
    defRefs := instr_643_defRefs }
theorem instr_643_internal : internalFaults instr_643 = [] := by decide +kernel
theorem instr_643_omitted : omittedRefFaults instr_643 = [] := by decide +kernel
theorem instr_643_external : externalFaults statuteIndex instr_643 = [] := by decide +kernel
theorem instr_643_defrefs : defRefFaults instr_643 = [] := by decide +kernel

-- ORD-XX-1979: Pakistan National Shipping Corporation (PNSC) Ordinance, 1979
def instr_644_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "def:appointed Director", "def:Board", "def:Corporation", "def:Director", "def:division concerned", "def:prescribed", "def:regulations", "def:rules", "def:SOE Act"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "expl", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "cl:(g)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)"] },
   { ctx := "sch1", label := "partA", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partA/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partB/4", omitted := false, subs := [] },
   { ctx := "sch2", label := "1", omitted := false, subs := ["cl:(c)"] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] }]
def instr_644_defs : List String :=
  ["appointed Director", "Board", "Corporation", "Director", "division concerned", "prescribed", "regulations", "rules", "SOE Act"]
def instr_644_internalRefs : List (String × String × Nat) :=
  [("body:2", "14", 13), ("body:2", "14", 13), ("body:2", "5", 4), ("body:2", "39", 38), ("body:2", "38", 37), ("body:10", "9", 8), ("body:11", "9", 8), ("body:12", "9", 8), ("body:17", "14", 13), ("body:22", "24", 23), ("sch1:partB/4", "30", 29), ("sch1:partB/6", "31", 30), ("sch1:partB/4", "33", 32)]
def instr_644_externalRefs : List (String × String × Nat) :=
  [("body:2", "Operations Act, 2023", 962), ("body:3", "ORD-VI-1968", 336), ("body:4", "National Shipping Corporation Ordinance, 1963", 962), ("body:4", "Pakistan Shipping Corporation Act, 1976", 962), ("body:6", "Merchant Shipping Act, 1923", 962), ("body:8", "Pakistan Shipping Corporation Act, 1976", 962), ("body:12", "Insurance Act, 1938", 962), ("body:12", "ACT-II-1882", 882), ("body:27", "ACT-VII-1947", 276), ("body:27", "ACT-XXXIII-1956", 833), ("body:30", "ORD-X-1961", 87), ("body:30", "Companies Act, 1913", 962), ("body:30", "Securities and Exchange Ordinance, 1969", 962), ("body:31", "Companies Act, 1913", 962), ("body:31", "Securities and Exchange Ordinance, 1969", 962), ("body:36", "ACT-XIX-1925", 734), ("body:41", "National Shipping Corporation Ordinance, 1963", 962), ("body:41", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB/1", "ORD-X-1961", 87), ("sch1:partB/4", "Companies Act, 1913", 962)]
def instr_644_defRefs : List (String × String × Nat) :=
  []
def instr_644 : Instr :=
  { code := "ORD-XX-1979",
    title := "Pakistan National Shipping Corporation (PNSC) Ordinance, 1979",
    year := 1979,
    sections := instr_644_sections,
    defs := instr_644_defs,
    internalRefs := instr_644_internalRefs,
    externalRefs := instr_644_externalRefs,
    defRefs := instr_644_defRefs }
theorem instr_644_internal : internalFaults instr_644 = [] := by decide +kernel
theorem instr_644_omitted : omittedRefFaults instr_644 = [] := by decide +kernel
theorem instr_644_external : externalFaults statuteIndex instr_644 = [("body:2", "Operations Act, 2023"), ("body:4", "National Shipping Corporation Ordinance, 1963"), ("body:4", "Pakistan Shipping Corporation Act, 1976"), ("body:6", "Merchant Shipping Act, 1923"), ("body:8", "Pakistan Shipping Corporation Act, 1976"), ("body:12", "Insurance Act, 1938"), ("body:30", "Companies Act, 1913"), ("body:30", "Securities and Exchange Ordinance, 1969"), ("body:31", "Companies Act, 1913"), ("body:31", "Securities and Exchange Ordinance, 1969"), ("body:41", "National Shipping Corporation Ordinance, 1963"), ("body:41", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB/4", "Companies Act, 1913")] := by decide +kernel
theorem instr_644_defrefs : defRefFaults instr_644 = [] := by decide +kernel

-- ORD-XX-1965-2: Pakistan Naval Academy (Award of Degrees) Ordinance, 1965
def instr_645_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Cadet-entry Officer", "def:prescribed course"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_645_defs : List String :=
  ["Cadet-entry Officer", "prescribed course"]
def instr_645_internalRefs : List (String × String × Nat) :=
  [("body:3A", "3", 2)]
def instr_645_externalRefs : List (String × String × Nat) :=
  []
def instr_645_defRefs : List (String × String × Nat) :=
  []
def instr_645 : Instr :=
  { code := "ORD-XX-1965-2",
    title := "Pakistan Naval Academy (Award of Degrees) Ordinance, 1965",
    year := 1965,
    sections := instr_645_sections,
    defs := instr_645_defs,
    internalRefs := instr_645_internalRefs,
    externalRefs := instr_645_externalRefs,
    defRefs := instr_645_defRefs }
theorem instr_645_internal : internalFaults instr_645 = [] := by decide +kernel
theorem instr_645_omitted : omittedRefFaults instr_645 = [] := by decide +kernel
theorem instr_645_external : externalFaults statuteIndex instr_645 = [] := by decide +kernel
theorem instr_645_defrefs : defRefFaults instr_645 = [] := by decide +kernel

-- ACT-XXIV-1950: Pakistan Navy (Extension of Service) Act, 1950
def instr_646_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov"] }]
def instr_646_defs : List String :=
  []
def instr_646_internalRefs : List (String × String × Nat) :=
  []
def instr_646_externalRefs : List (String × String × Nat) :=
  []
def instr_646_defRefs : List (String × String × Nat) :=
  []
def instr_646 : Instr :=
  { code := "ACT-XXIV-1950",
    title := "Pakistan Navy (Extension of Service) Act, 1950",
    year := 1950,
    sections := instr_646_sections,
    defs := instr_646_defs,
    internalRefs := instr_646_internalRefs,
    externalRefs := instr_646_externalRefs,
    defRefs := instr_646_defRefs }
theorem instr_646_internal : internalFaults instr_646 = [] := by decide +kernel
theorem instr_646_omitted : omittedRefFaults instr_646 = [] := by decide +kernel
theorem instr_646_external : externalFaults statuteIndex instr_646 = [] := by decide +kernel
theorem instr_646_defrefs : defRefFaults instr_646 = [] := by decide +kernel

-- ORD-XXXV-1961: Pakistan Navy Ordinance, 1961
def instr_647_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(iva)", "scl:(v)", "cl:(va)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "cl:(xxxi)", "cl:(xxxv)", "def:armed forces", "def:civil offence", "def:civil prison", "def:chief petty officer", "def:commanding officer", "def:court-martial", "def:criminal court", "def:enemy", "def:flag officer", "def:Government", "def:Islamic law", "def:Judge Advocate General", "def:long imprisonment", "def:naval custody", "def:naval establishment", "def:naval law", "def:naval reserve forces", "def:naval reward", "def:naval ship", "def:naval vessel", "def:navy", "def:notification", "def:offence", "def:officer", "def:prescribed", "def:provost-marshal", "def:regulations", "def:rules", "def:sailor", "def:service law", "def:short imprisonment", "def:subordinate officer"] },
   { ctx := "body", label := "4A", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "14A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14C", omitted := false, subs := [] },
   { ctx := "body", label := "14D", omitted := true, subs := [] },
   { ctx := "body", label := "14E", omitted := true, subs := [] },
   { ctx := "body", label := "14F", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["scl:(i)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(ii)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["scl:(iii)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["scl:(iv)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["expl", "scl:(v)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(vi)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["scl:(vii)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(viii)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(ix)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(xi)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl", "cl:(xii)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["cl:(xiii)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "77", omitted := false, subs := ["cl:(xiv)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(1A)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(8A)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "body", label := "90", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "91", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "expl"] },
   { ctx := "body", label := "95", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99A", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "130", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "131A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "138A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "139", omitted := false, subs := [] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "143A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "144A", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := ["scl:(i)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "154", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "160", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "165", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "166", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "170", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "def:service and other debts in ship or naval establishment", "def:representation", "def:representative"] },
   { ctx := "body", label := "177", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "ss:(3)"] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "179", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "182", omitted := false, subs := [] },
   { ctx := "body", label := "183", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := [] },
   { ctx := "body", label := "186", omitted := false, subs := [] }]
def instr_647_defs : List String :=
  ["armed forces", "civil offence", "civil prison", "chief petty officer", "commanding officer", "court-martial", "criminal court", "enemy", "flag officer", "Government", "Islamic law", "Judge Advocate General", "long imprisonment", "naval custody", "naval establishment", "naval law", "naval reserve forces", "naval reward", "naval ship", "naval vessel", "navy", "notification", "offence", "officer", "prescribed", "provost-marshal", "regulations", "rules", "sailor", "service law", "short imprisonment", "subordinate officer", "service and other debts in ship or naval establishment", "representation", "representative"]
def instr_647_internalRefs : List (String × String × Nat) :=
  [("body:4", "45", 51), ("body:4", "58", 64), ("body:4", "36", 42), ("body:6", "2", 1), ("body:9", "4", 3), ("body:15", "14A", 15), ("body:15", "14B", 16), ("body:15", "14C", 17), ("body:15", "14D", 18), ("body:15", "14E", 19), ("body:15", "14F", 20), ("body:72", "23", 29), ("body:76", "80", 86), ("body:78", "79", 85), ("body:78", "2", 1), ("body:81", "80", 86), ("body:88", "86", 92), ("body:105", "63", 69), ("body:106", "63", 69), ("body:109", "99", 105), ("body:111", "109", 116), ("body:113", "78", 84), ("body:113", "79", 85), ("body:113", "78", 84), ("body:113", "79", 85), ("body:122", "102", 109), ("body:122", "103", 110), ("body:124", "123", 130), ("body:124", "123", 130), ("body:124", "123", 130), ("body:125", "124", 131), ("body:125", "124", 131), ("body:126", "123", 130), ("body:126", "124", 131), ("body:127", "123", 130), ("body:133", "99", 105), ("body:146", "143", 152), ("body:146", "144", 154), ("body:151", "150", 161), ("body:156", "155", 166), ("body:157", "155", 166), ("body:159", "155", 166), ("body:160", "155", 166), ("body:160", "155", 166), ("body:160", "155", 166), ("body:161", "159", 170), ("body:161", "160", 171), ("body:162", "155", 166), ("body:162", "159", 170), ("body:163", "155", 166), ("body:163", "159", 170), ("body:165", "164", 175), ("body:166", "164", 175), ("body:166", "165", 176), ("body:166", "164", 175), ("body:166", "165", 176), ("body:166", "164", 175), ("body:167", "168", 179), ("body:167", "173", 184), ("body:169", "168", 179), ("body:170", "168", 179), ("body:170", "169", 180), ("body:171", "168", 179), ("body:171", "169", 180), ("body:171", "170", 181), ("body:172", "168", 179), ("body:173", "168", 179), ("body:173", "168", 179), ("body:174", "168", 179), ("body:174", "173", 184), ("body:174", "168", 179), ("body:174", "173", 184), ("body:174", "168", 179), ("body:177", "88", 94), ("body:178", "177", 188)]
def instr_647_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "ACT-XIX-1923", 565), ("body:3", "ACT-XXXIX-1952", 584), ("body:3", "ACT-VI-1953", 578), ("body:4", "ACT-IX-1894", 717), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-XLV-1860", 652), ("body:4", "ACT-XXXIX-1952", 584), ("body:4", "ACT-VI-1953", 578), ("body:4", "ACT-XLV-1860", 652), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965", 962), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965", 962), ("body:44", "ACT-XXXIX-1952", 584), ("body:44", "ACT-VI-1953", 578), ("body:94", "ACT-XXXIX-1952", 584), ("body:94", "ACT-VI-1953", 578), ("body:95", "ACT-XLV-1860", 652), ("body:95", "ACT-V-1898", 109), ("body:116", "ACT-V-1898", 109), ("body:117", "ACT-V-1898", 109), ("body:117", "ACT-V-1898", 109), ("body:129", "ACT-V-1898", 109), ("body:141", "ORD-VII-1979", 562), ("body:143A", "ORD-VI-1979", 563), ("body:143A", "ORD-IX-1979", 230), ("body:144A", "ACT-V-1898", 109), ("body:150", "ACT-IX-1894", 717), ("body:166", "Lunacy Act, 1912", 962), ("body:174", "Lunacy Act, 1912", 962), ("body:179", "Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962), ("body:186", "Repealing and Amending Ordinance, 1965", 962)]
def instr_647_defRefs : List (String × String × Nat) :=
  []
def instr_647 : Instr :=
  { code := "ORD-XXXV-1961",
    title := "Pakistan Navy Ordinance, 1961",
    year := 1961,
    sections := instr_647_sections,
    defs := instr_647_defs,
    internalRefs := instr_647_internalRefs,
    externalRefs := instr_647_externalRefs,
    defRefs := instr_647_defRefs }
theorem instr_647_internal : internalFaults instr_647 = [] := by decide +kernel
theorem instr_647_omitted : omittedRefFaults instr_647 = [("body:15", "14D"), ("body:15", "14E"), ("body:15", "14F")] := by decide +kernel
theorem instr_647_external : externalFaults statuteIndex instr_647 = [("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965"), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965"), ("body:166", "Lunacy Act, 1912"), ("body:174", "Lunacy Act, 1912"), ("body:179", "Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981"), ("body:186", "Repealing and Amending Ordinance, 1965")] := by decide +kernel
theorem instr_647_defrefs : defRefFaults instr_647 = [] := by decide +kernel

-- ORD-III-2001: Pakistan Nuclear Regulatory Authority Ordinance, 2001
def instr_648_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "prov", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Authority", "def:authorization", "def:Chairman", "def:Commission", "def:ionizing radiation", "def:license", "def:member", "def:nuclear damage", "def:nuclear fuel", "def:nuclear incident", "def:nuclear installation", "def:nuclear material", "def:nuclear substance", "def:person", "def:radiation generator", "def:radioactive material", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_648_defs : List String :=
  ["Authority", "authorization", "Chairman", "Commission", "ionizing radiation", "license", "member", "nuclear damage", "nuclear fuel", "nuclear incident", "nuclear installation", "nuclear material", "nuclear substance", "person", "radiation generator", "radioactive material", "regulations", "rules"]
def instr_648_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "20", 19), ("body:2", "21", 20), ("body:2", "22", 21), ("body:2", "23", 22), ("body:2", "19", 18), ("body:2", "19", 18), ("body:25", "24", 23), ("body:33", "32", 31), ("body:37", "36", 35), ("body:40", "55", 54), ("body:40", "55", 54), ("body:41", "54", 53), ("body:44", "19", 18), ("body:44", "20", 19), ("body:44", "21", 20), ("body:44", "22", 21), ("body:44", "23", 22), ("body:44", "19", 18)]
def instr_648_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-1965", 585), ("body:45", "ACT-V-1898", 109), ("body:46", "ACT-V-1908", 108), ("body:52", "ACT-XLV-1860", 652), ("body:54", "Pakistan Nuclear Safety and Radiation Protection (PNSRP) Ordinance 1984", 962), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984", 962), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984", 962)]
def instr_648_defRefs : List (String × String × Nat) :=
  []
def instr_648 : Instr :=
  { code := "ORD-III-2001",
    title := "Pakistan Nuclear Regulatory Authority Ordinance, 2001",
    year := 2001,
    sections := instr_648_sections,
    defs := instr_648_defs,
    internalRefs := instr_648_internalRefs,
    externalRefs := instr_648_externalRefs,
    defRefs := instr_648_defRefs }
theorem instr_648_internal : internalFaults instr_648 = [] := by decide +kernel
theorem instr_648_omitted : omittedRefFaults instr_648 = [] := by decide +kernel
theorem instr_648_external : externalFaults statuteIndex instr_648 = [("body:54", "Pakistan Nuclear Safety and Radiation Protection (PNSRP) Ordinance 1984"), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984"), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984")] := by decide +kernel
theorem instr_648_defrefs : defRefFaults instr_648 = [] := by decide +kernel

-- ACT-XXXVII-2026: Pakistan Nursing and Midwifery Council Act, 2026
def instr_649_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "def:Affiliating university", "def:Board", "def:BSN", "def:CNIC", "def:PN&MC", "def:Current registration", "def:CSO", "def:Division concerned", "def:Endowment Fund", "def:Fund", "def:Government", "def:Healthcare facility", "def:HEC", "def:ICAP", "def:ICN", "def:Member", "def:Midwifery associate", "def:Midwifery professional", "def:NGO", "def:NRE", "def:NLE", "def:Nurse", "def:Nurses Auxiliary", "def:Nursing Institution", "def:Nurse Practitioner", "def:Prescribed", "def:Recognized Higher Qualifications", "def:Recognized Qualifications", "def:Register", "def:Regulations", "def:RM", "def:Rules", "def:Other Committees", "def:Secretary", "def:Commission of Inquiry"] },
   { ctx := "body", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "prov", "cl:(xxix)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_649_defs : List String :=
  ["Affiliating university", "Board", "BSN", "CNIC", "PN&MC", "Current registration", "CSO", "Division concerned", "Endowment Fund", "Fund", "Government", "Healthcare facility", "HEC", "ICAP", "ICN", "Member", "Midwifery associate", "Midwifery professional", "NGO", "NRE", "NLE", "Nurse", "Nurses Auxiliary", "Nursing Institution", "Nurse Practitioner", "Prescribed", "Recognized Higher Qualifications", "Recognized Qualifications", "Register", "Regulations", "RM", "Rules", "Other Committees", "Secretary", "Commission of Inquiry"]
def instr_649_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "4", 3), ("body:2", "49", 48), ("body:2", "48", 47), ("body:2", "33", 32), ("body:2", "34", 33), ("body:2", "31", 30), ("body:2", "12", 11), ("body:2", "44", 43), ("body:11", "4", 3), ("body:20", "19", 18), ("body:20", "28", 27), ("body:28", "20", 19), ("body:53", "4", 3), ("body:53", "2", 1), ("body:53", "18", 17), ("body:53", "22", 21), ("body:53", "41", 40), ("body:53", "41", 40)]
def instr_649_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Nursing Council Act, 1952", 962), ("body:2", "Pakistan Nursing Council Act, 1973", 962), ("body:2", "ORD-IX-2025", 649), ("body:17", "ACT-XLV-1860", 652), ("body:41", "ACT-V-1898", 109), ("body:53", "Pakistan Nursing Council Act, 1973", 962), ("body:53", "ORD-IX-2025", 649), ("body:53", "ORD-IX-2025", 649)]
def instr_649_defRefs : List (String × String × Nat) :=
  []
def instr_649 : Instr :=
  { code := "ACT-XXXVII-2026",
    title := "Pakistan Nursing and Midwifery Council Act, 2026",
    year := 2026,
    sections := instr_649_sections,
    defs := instr_649_defs,
    internalRefs := instr_649_internalRefs,
    externalRefs := instr_649_externalRefs,
    defRefs := instr_649_defRefs }
theorem instr_649_internal : internalFaults instr_649 = [] := by decide +kernel
theorem instr_649_omitted : omittedRefFaults instr_649 = [] := by decide +kernel
theorem instr_649_external : externalFaults statuteIndex instr_649 = [("body:2", "Pakistan Nursing Council Act, 1952"), ("body:2", "Pakistan Nursing Council Act, 1973"), ("body:53", "Pakistan Nursing Council Act, 1973")] := by decide +kernel
theorem instr_649_defrefs : defRefFaults instr_649 = [] := by decide +kernel

-- ORD-IX-2025: Pakistan Nursing and Midwifery Council Ordinance, 2025
def instr_650_sections : List Section :=
  []
def instr_650_defs : List String :=
  []
def instr_650_internalRefs : List (String × String × Nat) :=
  []
def instr_650_externalRefs : List (String × String × Nat) :=
  []
def instr_650_defRefs : List (String × String × Nat) :=
  []
def instr_650 : Instr :=
  { code := "ORD-IX-2025",
    title := "Pakistan Nursing and Midwifery Council Ordinance, 2025",
    year := 2025,
    sections := instr_650_sections,
    defs := instr_650_defs,
    internalRefs := instr_650_internalRefs,
    externalRefs := instr_650_externalRefs,
    defRefs := instr_650_defRefs }
theorem instr_650_internal : internalFaults instr_650 = [] := by decide +kernel
theorem instr_650_omitted : omittedRefFaults instr_650 = [] := by decide +kernel
theorem instr_650_external : externalFaults statuteIndex instr_650 = [] := by decide +kernel
theorem instr_650_defrefs : defRefFaults instr_650 = [] := by decide +kernel

-- ORD-XVII-1961: Pakistan Ordinance Factories Board Ordinance, 1961
def instr_651_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Board", "def:Chairman", "def:factory", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_651_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_651_internalRefs : List (String × String × Nat) :=
  []
def instr_651_externalRefs : List (String × String × Nat) :=
  []
def instr_651_defRefs : List (String × String × Nat) :=
  []
def instr_651 : Instr :=
  { code := "ORD-XVII-1961",
    title := "Pakistan Ordinance Factories Board Ordinance, 1961",
    year := 1961,
    sections := instr_651_sections,
    defs := instr_651_defs,
    internalRefs := instr_651_internalRefs,
    externalRefs := instr_651_externalRefs,
    defRefs := instr_651_defRefs }
theorem instr_651_internal : internalFaults instr_651 = [] := by decide +kernel
theorem instr_651_omitted : omittedRefFaults instr_651 = [] := by decide +kernel
theorem instr_651_external : externalFaults statuteIndex instr_651 = [] := by decide +kernel
theorem instr_651_defrefs : defRefFaults instr_651 = [] := by decide +kernel

-- ORD-XVII-1961-2: Pakistan Ordinance Factories Board Ordinance, 1961
def instr_652_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Board", "def:Chairman", "def:factory", "def:member"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] }]
def instr_652_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_652_internalRefs : List (String × String × Nat) :=
  []
def instr_652_externalRefs : List (String × String × Nat) :=
  []
def instr_652_defRefs : List (String × String × Nat) :=
  []
def instr_652 : Instr :=
  { code := "ORD-XVII-1961-2",
    title := "Pakistan Ordinance Factories Board Ordinance, 1961",
    year := 1961,
    sections := instr_652_sections,
    defs := instr_652_defs,
    internalRefs := instr_652_internalRefs,
    externalRefs := instr_652_externalRefs,
    defRefs := instr_652_defRefs }
theorem instr_652_internal : internalFaults instr_652 = [] := by decide +kernel
theorem instr_652_omitted : omittedRefFaults instr_652 = [] := by decide +kernel
theorem instr_652_external : externalFaults statuteIndex instr_652 = [] := by decide +kernel
theorem instr_652_defrefs : defRefFaults instr_652 = [] := by decide +kernel

-- ACT-XLV-1860: Pakistan Penal Code (PPC),1860 (Under Review)
def instr_653_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := true, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "28", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "29", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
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
   { ctx := "body", label := "52A", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "55", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "55A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "56", omitted := true, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := true, subs := [] },
   { ctx := "body", label := "59", omitted := true, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := true, subs := [] },
   { ctx := "body", label := "62", omitted := true, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "76", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "82", omitted := false, subs := [] },
   { ctx := "body", label := "83", omitted := false, subs := [] },
   { ctx := "body", label := "84", omitted := false, subs := [] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := [] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := [] },
   { ctx := "body", label := "107", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "108", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "108A", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := ["prov", "expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "110", omitted := false, subs := [] },
   { ctx := "body", label := "111", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := [] },
   { ctx := "body", label := "120", omitted := false, subs := [] },
   { ctx := "body", label := "120A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "120B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "121", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "121A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "122", omitted := false, subs := [] },
   { ctx := "body", label := "123", omitted := false, subs := [] },
   { ctx := "body", label := "123A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "123B", omitted := false, subs := [] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "124A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := [] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "131", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := [] },
   { ctx := "body", label := "135", omitted := false, subs := [] },
   { ctx := "body", label := "136", omitted := false, subs := [] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "138A", omitted := true, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := [] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := [] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := [] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "153A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "153B", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := [] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := [] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "162", omitted := false, subs := [] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "165A", omitted := false, subs := [] },
   { ctx := "body", label := "165B", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := [] },
   { ctx := "body", label := "169", omitted := false, subs := [] },
   { ctx := "body", label := "170", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "171A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "171B", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "171C", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "171D", omitted := false, subs := [] },
   { ctx := "body", label := "171E", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "171F", omitted := false, subs := [] },
   { ctx := "body", label := "171G", omitted := false, subs := [] },
   { ctx := "body", label := "171H", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "171I", omitted := false, subs := [] },
   { ctx := "body", label := "171J", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "178", omitted := false, subs := [] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := [] },
   { ctx := "body", label := "182", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := [] },
   { ctx := "body", label := "186", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "187", omitted := false, subs := [] },
   { ctx := "body", label := "188", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "189", omitted := false, subs := [] },
   { ctx := "body", label := "190", omitted := false, subs := [] },
   { ctx := "body", label := "191", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "192", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "193", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "194", omitted := false, subs := [] },
   { ctx := "body", label := "195", omitted := false, subs := [] },
   { ctx := "body", label := "196", omitted := false, subs := [] },
   { ctx := "body", label := "197", omitted := false, subs := [] },
   { ctx := "body", label := "198", omitted := false, subs := [] },
   { ctx := "body", label := "199", omitted := false, subs := [] },
   { ctx := "body", label := "200", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "201", omitted := false, subs := [] },
   { ctx := "body", label := "202", omitted := false, subs := [] },
   { ctx := "body", label := "203", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "204", omitted := false, subs := [] },
   { ctx := "body", label := "205", omitted := false, subs := [] },
   { ctx := "body", label := "206", omitted := false, subs := [] },
   { ctx := "body", label := "207", omitted := false, subs := [] },
   { ctx := "body", label := "208", omitted := false, subs := [] },
   { ctx := "body", label := "209", omitted := false, subs := [] },
   { ctx := "body", label := "210", omitted := false, subs := [] },
   { ctx := "body", label := "211", omitted := false, subs := [] },
   { ctx := "body", label := "212", omitted := false, subs := [] },
   { ctx := "body", label := "213", omitted := false, subs := [] },
   { ctx := "body", label := "214", omitted := false, subs := [] },
   { ctx := "body", label := "215", omitted := false, subs := [] },
   { ctx := "body", label := "216", omitted := false, subs := [] },
   { ctx := "body", label := "216A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "216B", omitted := true, subs := [] },
   { ctx := "body", label := "217", omitted := false, subs := [] },
   { ctx := "body", label := "218", omitted := false, subs := [] },
   { ctx := "body", label := "219", omitted := false, subs := [] },
   { ctx := "body", label := "220", omitted := false, subs := [] },
   { ctx := "body", label := "221", omitted := false, subs := [] },
   { ctx := "body", label := "222", omitted := false, subs := [] },
   { ctx := "body", label := "223", omitted := false, subs := [] },
   { ctx := "body", label := "224", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "225", omitted := false, subs := [] },
   { ctx := "body", label := "225A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "225B", omitted := false, subs := [] },
   { ctx := "body", label := "226", omitted := true, subs := [] },
   { ctx := "body", label := "227", omitted := false, subs := [] },
   { ctx := "body", label := "228", omitted := false, subs := [] },
   { ctx := "body", label := "229", omitted := false, subs := [] },
   { ctx := "body", label := "230", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "231", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "232", omitted := false, subs := [] },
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
   { ctx := "body", label := "246", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "247", omitted := false, subs := [] },
   { ctx := "body", label := "248", omitted := false, subs := [] },
   { ctx := "body", label := "249", omitted := false, subs := [] },
   { ctx := "body", label := "250", omitted := false, subs := [] },
   { ctx := "body", label := "251", omitted := false, subs := [] },
   { ctx := "body", label := "252", omitted := false, subs := [] },
   { ctx := "body", label := "253", omitted := false, subs := [] },
   { ctx := "body", label := "254", omitted := false, subs := [] },
   { ctx := "body", label := "255", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "256", omitted := false, subs := [] },
   { ctx := "body", label := "257", omitted := false, subs := [] },
   { ctx := "body", label := "258", omitted := false, subs := [] },
   { ctx := "body", label := "259", omitted := false, subs := [] },
   { ctx := "body", label := "260", omitted := false, subs := [] },
   { ctx := "body", label := "261", omitted := false, subs := [] },
   { ctx := "body", label := "262", omitted := false, subs := [] },
   { ctx := "body", label := "263", omitted := false, subs := [] },
   { ctx := "body", label := "263A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "264", omitted := false, subs := [] },
   { ctx := "body", label := "265", omitted := false, subs := [] },
   { ctx := "body", label := "266", omitted := false, subs := [] },
   { ctx := "body", label := "267", omitted := false, subs := [] },
   { ctx := "body", label := "268", omitted := false, subs := [] },
   { ctx := "body", label := "269", omitted := false, subs := [] },
   { ctx := "body", label := "270", omitted := false, subs := [] },
   { ctx := "body", label := "271", omitted := false, subs := [] },
   { ctx := "body", label := "272", omitted := false, subs := [] },
   { ctx := "body", label := "273", omitted := false, subs := [] },
   { ctx := "body", label := "274", omitted := false, subs := [] },
   { ctx := "body", label := "275", omitted := false, subs := [] },
   { ctx := "body", label := "276", omitted := false, subs := [] },
   { ctx := "body", label := "277", omitted := false, subs := [] },
   { ctx := "body", label := "278", omitted := false, subs := [] },
   { ctx := "body", label := "279", omitted := false, subs := [] },
   { ctx := "body", label := "280", omitted := false, subs := [] },
   { ctx := "body", label := "281", omitted := false, subs := [] },
   { ctx := "body", label := "282", omitted := false, subs := [] },
   { ctx := "body", label := "283", omitted := false, subs := [] },
   { ctx := "body", label := "284", omitted := false, subs := [] },
   { ctx := "body", label := "285", omitted := false, subs := [] },
   { ctx := "body", label := "286", omitted := false, subs := [] },
   { ctx := "body", label := "287", omitted := false, subs := [] },
   { ctx := "body", label := "288", omitted := false, subs := [] },
   { ctx := "body", label := "289", omitted := false, subs := [] },
   { ctx := "body", label := "290", omitted := false, subs := [] },
   { ctx := "body", label := "291", omitted := false, subs := [] },
   { ctx := "body", label := "292", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "292A", omitted := false, subs := [] },
   { ctx := "body", label := "292B", omitted := true, subs := [] },
   { ctx := "body", label := "292C", omitted := true, subs := [] },
   { ctx := "body", label := "293", omitted := false, subs := [] },
   { ctx := "body", label := "294", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "294A", omitted := false, subs := [] },
   { ctx := "body", label := "294B", omitted := false, subs := [] },
   { ctx := "body", label := "295", omitted := false, subs := [] },
   { ctx := "body", label := "295A", omitted := false, subs := [] },
   { ctx := "body", label := "295B", omitted := false, subs := [] },
   { ctx := "body", label := "295C", omitted := false, subs := [] },
   { ctx := "body", label := "296", omitted := false, subs := [] },
   { ctx := "body", label := "297", omitted := false, subs := [] },
   { ctx := "body", label := "298", omitted := false, subs := [] },
   { ctx := "body", label := "298A", omitted := false, subs := [] },
   { ctx := "body", label := "298B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "298C", omitted := false, subs := [] },
   { ctx := "body", label := "299", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:adult", "def:authorised medical officer", "def:fasad-fil-arz", "def:Government", "def:minor", "def:offence committed in the name or on the pretext of honour"] },
   { ctx := "body", label := "300", omitted := false, subs := [] },
   { ctx := "body", label := "301", omitted := false, subs := [] },
   { ctx := "body", label := "302", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "303", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "304", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "305", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "306", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "307", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "308", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "309", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "310", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "expl"] },
   { ctx := "body", label := "310A", omitted := false, subs := [] },
   { ctx := "body", label := "311", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "312", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "313", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "314", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "315", omitted := false, subs := [] },
   { ctx := "body", label := "316", omitted := false, subs := [] },
   { ctx := "body", label := "317", omitted := false, subs := [] },
   { ctx := "body", label := "318", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "319", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "320", omitted := false, subs := [] },
   { ctx := "body", label := "321", omitted := false, subs := [] },
   { ctx := "body", label := "322", omitted := false, subs := [] },
   { ctx := "body", label := "323", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "324", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "325", omitted := true, subs := [] },
   { ctx := "body", label := "326", omitted := false, subs := [] },
   { ctx := "body", label := "327", omitted := false, subs := [] },
   { ctx := "body", label := "328", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "328A", omitted := false, subs := [] },
   { ctx := "body", label := "329", omitted := false, subs := [] },
   { ctx := "body", label := "330", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "331", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "332", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "333", omitted := false, subs := [] },
   { ctx := "body", label := "334", omitted := false, subs := [] },
   { ctx := "body", label := "335", omitted := false, subs := [] },
   { ctx := "body", label := "336", omitted := false, subs := [] },
   { ctx := "body", label := "336A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "336B", omitted := false, subs := [] },
   { ctx := "body", label := "337", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "337A", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "337B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "337C", omitted := false, subs := [] },
   { ctx := "body", label := "337D", omitted := false, subs := [] },
   { ctx := "body", label := "337E", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "337F", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "337G", omitted := false, subs := [] },
   { ctx := "body", label := "337H", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "337I", omitted := false, subs := [] },
   { ctx := "body", label := "337J", omitted := false, subs := [] },
   { ctx := "body", label := "337K", omitted := false, subs := [] },
   { ctx := "body", label := "337L", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "337M", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "337N", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "337O", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "337P", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "337Q", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "337R", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "337S", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "337T", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "337U", omitted := false, subs := ["expl", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "337V", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "337W", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "337X", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "337Y", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(1a)", "ss:(2)"] },
   { ctx := "body", label := "337Z", omitted := false, subs := [] },
   { ctx := "body", label := "338", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "338A", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "338B", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "338C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "338D", omitted := false, subs := [] },
   { ctx := "body", label := "338E", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "338F", omitted := false, subs := [] },
   { ctx := "body", label := "338G", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "338H", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "339", omitted := false, subs := [] },
   { ctx := "body", label := "340", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "341", omitted := false, subs := [] },
   { ctx := "body", label := "342", omitted := false, subs := [] },
   { ctx := "body", label := "343", omitted := false, subs := [] },
   { ctx := "body", label := "344", omitted := false, subs := [] },
   { ctx := "body", label := "345", omitted := false, subs := [] },
   { ctx := "body", label := "346", omitted := false, subs := [] },
   { ctx := "body", label := "347", omitted := false, subs := [] },
   { ctx := "body", label := "348", omitted := false, subs := [] },
   { ctx := "body", label := "349", omitted := false, subs := [] },
   { ctx := "body", label := "350", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "351", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "352", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "353", omitted := false, subs := [] },
   { ctx := "body", label := "354", omitted := false, subs := [] },
   { ctx := "body", label := "354A", omitted := false, subs := [] },
   { ctx := "body", label := "355", omitted := false, subs := [] },
   { ctx := "body", label := "356", omitted := false, subs := [] },
   { ctx := "body", label := "357", omitted := false, subs := [] },
   { ctx := "body", label := "358", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "359", omitted := false, subs := [] },
   { ctx := "body", label := "360", omitted := false, subs := [] },
   { ctx := "body", label := "361", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "362", omitted := false, subs := [] },
   { ctx := "body", label := "363", omitted := false, subs := [] },
   { ctx := "body", label := "364", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "364A", omitted := false, subs := [] },
   { ctx := "body", label := "365", omitted := false, subs := [] },
   { ctx := "body", label := "365A", omitted := false, subs := [] },
   { ctx := "body", label := "365B", omitted := false, subs := [] },
   { ctx := "body", label := "366", omitted := true, subs := [] },
   { ctx := "body", label := "366A", omitted := false, subs := [] },
   { ctx := "body", label := "366B", omitted := false, subs := [] },
   { ctx := "body", label := "367", omitted := false, subs := [] },
   { ctx := "body", label := "367A", omitted := false, subs := [] },
   { ctx := "body", label := "368", omitted := false, subs := [] },
   { ctx := "body", label := "369", omitted := false, subs := [] },
   { ctx := "body", label := "369A", omitted := true, subs := [] },
   { ctx := "body", label := "370", omitted := false, subs := [] },
   { ctx := "body", label := "371", omitted := false, subs := [] },
   { ctx := "body", label := "371A", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "371B", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "372", omitted := true, subs := [] },
   { ctx := "body", label := "373", omitted := true, subs := [] },
   { ctx := "body", label := "374", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "375", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "prov"] },
   { ctx := "body", label := "375A", omitted := false, subs := [] },
   { ctx := "body", label := "376", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "376A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "377", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "377A", omitted := false, subs := [] },
   { ctx := "body", label := "377B", omitted := false, subs := [] },
   { ctx := "body", label := "378", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "379", omitted := false, subs := [] },
   { ctx := "body", label := "380", omitted := false, subs := [] },
   { ctx := "body", label := "381", omitted := false, subs := [] },
   { ctx := "body", label := "381A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "382", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "383", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "384", omitted := false, subs := [] },
   { ctx := "body", label := "385", omitted := false, subs := [] },
   { ctx := "body", label := "386", omitted := false, subs := [] },
   { ctx := "body", label := "387", omitted := false, subs := [] },
   { ctx := "body", label := "388", omitted := false, subs := [] },
   { ctx := "body", label := "389", omitted := false, subs := [] },
   { ctx := "body", label := "390", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "391", omitted := false, subs := [] },
   { ctx := "body", label := "392", omitted := false, subs := [] },
   { ctx := "body", label := "393", omitted := false, subs := [] },
   { ctx := "body", label := "394", omitted := false, subs := [] },
   { ctx := "body", label := "395", omitted := false, subs := [] },
   { ctx := "body", label := "396", omitted := false, subs := [] },
   { ctx := "body", label := "397", omitted := false, subs := [] },
   { ctx := "body", label := "398", omitted := false, subs := [] },
   { ctx := "body", label := "399", omitted := false, subs := [] },
   { ctx := "body", label := "400", omitted := false, subs := [] },
   { ctx := "body", label := "401", omitted := false, subs := [] },
   { ctx := "body", label := "402", omitted := false, subs := [] },
   { ctx := "body", label := "402A", omitted := false, subs := [] },
   { ctx := "body", label := "402B", omitted := false, subs := [] },
   { ctx := "body", label := "402C", omitted := false, subs := [] },
   { ctx := "body", label := "403", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "expl", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "404", omitted := false, subs := [] },
   { ctx := "body", label := "405", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "406", omitted := false, subs := [] },
   { ctx := "body", label := "407", omitted := false, subs := [] },
   { ctx := "body", label := "408", omitted := false, subs := [] },
   { ctx := "body", label := "409", omitted := false, subs := [] },
   { ctx := "body", label := "410", omitted := false, subs := [] },
   { ctx := "body", label := "411", omitted := false, subs := [] },
   { ctx := "body", label := "412", omitted := false, subs := [] },
   { ctx := "body", label := "413", omitted := false, subs := [] },
   { ctx := "body", label := "414", omitted := false, subs := [] },
   { ctx := "body", label := "415", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "416", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "417", omitted := false, subs := [] },
   { ctx := "body", label := "418", omitted := false, subs := [] },
   { ctx := "body", label := "419", omitted := false, subs := [] },
   { ctx := "body", label := "420", omitted := false, subs := [] },
   { ctx := "body", label := "421", omitted := false, subs := [] },
   { ctx := "body", label := "422", omitted := false, subs := [] },
   { ctx := "body", label := "423", omitted := false, subs := [] },
   { ctx := "body", label := "424", omitted := false, subs := [] },
   { ctx := "body", label := "425", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "426", omitted := false, subs := [] },
   { ctx := "body", label := "427", omitted := false, subs := [] },
   { ctx := "body", label := "428", omitted := false, subs := [] },
   { ctx := "body", label := "429", omitted := false, subs := [] },
   { ctx := "body", label := "430", omitted := false, subs := [] },
   { ctx := "body", label := "431", omitted := false, subs := [] },
   { ctx := "body", label := "432", omitted := false, subs := [] },
   { ctx := "body", label := "433", omitted := false, subs := [] },
   { ctx := "body", label := "434", omitted := false, subs := [] },
   { ctx := "body", label := "435", omitted := false, subs := [] },
   { ctx := "body", label := "436", omitted := false, subs := [] },
   { ctx := "body", label := "437", omitted := false, subs := [] },
   { ctx := "body", label := "438", omitted := false, subs := [] },
   { ctx := "body", label := "439", omitted := false, subs := [] },
   { ctx := "body", label := "440", omitted := false, subs := [] },
   { ctx := "body", label := "441", omitted := false, subs := [] },
   { ctx := "body", label := "442", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "443", omitted := false, subs := [] },
   { ctx := "body", label := "444", omitted := false, subs := [] },
   { ctx := "body", label := "445", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "446", omitted := false, subs := [] },
   { ctx := "body", label := "447", omitted := false, subs := [] },
   { ctx := "body", label := "448", omitted := false, subs := [] },
   { ctx := "body", label := "449", omitted := false, subs := [] },
   { ctx := "body", label := "450", omitted := false, subs := [] },
   { ctx := "body", label := "451", omitted := false, subs := [] },
   { ctx := "body", label := "452", omitted := false, subs := [] },
   { ctx := "body", label := "453", omitted := false, subs := [] },
   { ctx := "body", label := "454", omitted := false, subs := [] },
   { ctx := "body", label := "455", omitted := false, subs := [] },
   { ctx := "body", label := "456", omitted := false, subs := [] },
   { ctx := "body", label := "457", omitted := false, subs := [] },
   { ctx := "body", label := "458", omitted := false, subs := [] },
   { ctx := "body", label := "459", omitted := false, subs := [] },
   { ctx := "body", label := "460", omitted := false, subs := [] },
   { ctx := "body", label := "461", omitted := false, subs := [] },
   { ctx := "body", label := "462", omitted := false, subs := [] },
   { ctx := "body", label := "462A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:distribution", "def:facility", "def:gas meter", "def:gas regulator", "def:installation", "def:meter index", "def:person", "def:petroleum", "def:pipeline", "def:tampering", "def:transmission", "def:transportation"] },
   { ctx := "body", label := "462B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "462C", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "462D", omitted := false, subs := [] },
   { ctx := "body", label := "462E", omitted := false, subs := [] },
   { ctx := "body", label := "462F", omitted := false, subs := [] },
   { ctx := "body", label := "462G", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Court", "def:consumer", "def:distribution", "def:distribution facilities", "def:electric meter", "def:electric supply-line", "def:electric power", "def:electric power services", "def:energy", "def:Government", "def:licence", "def:person", "def:service line", "def:tamper", "def:tariff", "def:transmission", "def:transmission facilities", "def:works"] },
   { ctx := "body", label := "462H", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "462J", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "462K", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "462L", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "462M", omitted := false, subs := [] },
   { ctx := "body", label := "462N", omitted := false, subs := [] },
   { ctx := "body", label := "462O", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "462P", omitted := false, subs := [] },
   { ctx := "body", label := "463", omitted := false, subs := [] },
   { ctx := "body", label := "464", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "expl"] },
   { ctx := "body", label := "465", omitted := false, subs := [] },
   { ctx := "body", label := "466", omitted := false, subs := [] },
   { ctx := "body", label := "467", omitted := false, subs := [] },
   { ctx := "body", label := "468", omitted := false, subs := [] },
   { ctx := "body", label := "469", omitted := false, subs := [] },
   { ctx := "body", label := "470", omitted := false, subs := [] },
   { ctx := "body", label := "471", omitted := false, subs := [] },
   { ctx := "body", label := "472", omitted := false, subs := [] },
   { ctx := "body", label := "473", omitted := false, subs := [] },
   { ctx := "body", label := "474", omitted := false, subs := [] },
   { ctx := "body", label := "475", omitted := false, subs := [] },
   { ctx := "body", label := "476", omitted := false, subs := [] },
   { ctx := "body", label := "477", omitted := false, subs := [] },
   { ctx := "body", label := "477A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "478", omitted := false, subs := [] },
   { ctx := "body", label := "479", omitted := false, subs := [] },
   { ctx := "body", label := "480", omitted := false, subs := [] },
   { ctx := "body", label := "481", omitted := false, subs := [] },
   { ctx := "body", label := "482", omitted := false, subs := [] },
   { ctx := "body", label := "483", omitted := false, subs := [] },
   { ctx := "body", label := "484", omitted := false, subs := [] },
   { ctx := "body", label := "485", omitted := false, subs := [] },
   { ctx := "body", label := "486", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "487", omitted := false, subs := [] },
   { ctx := "body", label := "488", omitted := false, subs := [] },
   { ctx := "body", label := "489", omitted := false, subs := [] },
   { ctx := "body", label := "489A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "489B", omitted := false, subs := [] },
   { ctx := "body", label := "489C", omitted := false, subs := [] },
   { ctx := "body", label := "489D", omitted := false, subs := [] },
   { ctx := "body", label := "489E", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "489F", omitted := false, subs := [] },
   { ctx := "body", label := "489G", omitted := false, subs := [] },
   { ctx := "body", label := "490", omitted := true, subs := [] },
   { ctx := "body", label := "491", omitted := false, subs := [] },
   { ctx := "body", label := "492", omitted := true, subs := [] },
   { ctx := "body", label := "493", omitted := true, subs := [] },
   { ctx := "body", label := "493A", omitted := false, subs := [] },
   { ctx := "body", label := "494", omitted := false, subs := [] },
   { ctx := "body", label := "495", omitted := false, subs := [] },
   { ctx := "body", label := "496", omitted := false, subs := [] },
   { ctx := "body", label := "496A", omitted := false, subs := [] },
   { ctx := "body", label := "496B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "496C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "497", omitted := true, subs := [] },
   { ctx := "body", label := "498", omitted := true, subs := [] },
   { ctx := "body", label := "498A", omitted := false, subs := [] },
   { ctx := "body", label := "498B", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "498C", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "499", omitted := false, subs := ["ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "500", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "501", omitted := false, subs := [] },
   { ctx := "body", label := "502", omitted := false, subs := [] },
   { ctx := "body", label := "502A", omitted := false, subs := [] },
   { ctx := "body", label := "503", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "504", omitted := false, subs := [] },
   { ctx := "body", label := "505", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl"] },
   { ctx := "body", label := "506", omitted := false, subs := [] },
   { ctx := "body", label := "507", omitted := false, subs := [] },
   { ctx := "body", label := "508", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "509", omitted := false, subs := ["scl:(i)", "scl:(ii)", "expl"] },
   { ctx := "body", label := "510", omitted := false, subs := [] },
   { ctx := "body", label := "511", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_653_defs : List String :=
  ["adult", "authorised medical officer", "fasad-fil-arz", "Government", "minor", "offence committed in the name or on the pretext of honour", "distribution", "facility", "gas meter", "gas regulator", "installation", "meter index", "person", "petroleum", "pipeline", "tampering", "transmission", "transportation", "Court", "consumer", "distribution facilities", "electric meter", "electric supply-line", "electric power", "electric power services", "energy", "licence", "service line", "tamper", "tariff", "transmission facilities", "works"]
def instr_653_internalRefs_0 : List (String × String × Nat) :=
  [("body:40", "141", 150), ("body:40", "176", 199), ("body:40", "177", 200), ("body:40", "201", 224), ("body:40", "202", 225), ("body:40", "212", 235), ("body:40", "216", 239), ("body:40", "441", 536), ("body:52A", "157", 168), ("body:52A", "130", 138), ("body:55", "354A", 432), ("body:55", "376", 464), ("body:55", "376A", 465), ("body:55", "377", 466), ("body:55", "377B", 468), ("body:91", "87", 88), ("body:91", "88", 89), ("body:91", "89", 90), ("body:92", "88", 89), ("body:92", "89", 90), ("body:92", "92", 93), ("body:97", "99", 100), ("body:101", "99", 100), ("body:103", "99", 100), ("body:104", "99", 100), ("body:109", "161", 172), ("body:121A", "121", 125), ("body:121A", "121", 125), ("body:127", "125", 133), ("body:127", "126", 134), ("body:127", "125", 133), ("body:127", "126", 134), ("body:151", "141", 150), ("body:151", "145", 154), ("body:158", "141", 150), ("body:161", "162", 173), ("body:161", "163", 174), ("body:161", "164", 175), ("body:161", "165", 176), ("body:161", "166", 179), ("body:161", "167", 180), ("body:161", "168", 181), ("body:161", "169", 182), ("body:161", "409", 504), ("body:164", "162", 173), ("body:164", "163", 174), ("body:165A", "161", 172), ("body:165A", "165", 176), ("body:165A", "161", 172), ("body:165A", "165", 176), ("body:165B", "161", 172), ("body:165B", "165", 176), ("body:165B", "161", 172), ("body:165B", "165", 176), ("body:177", "176", 199), ("body:200", "199", 222), ("body:200", "200", 223), ("body:203", "201", 224), ("body:203", "202", 225), ("body:214", "213", 236), ("body:214", "214", 237), ("body:225A", "221", 246), ("body:225A", "222", 247), ("body:225A", "223", 248), ("body:225B", "224", 249), ("body:225B", "225", 250), ("body:241", "239", 266), ("body:241", "240", 267), ("body:250", "246", 273), ("body:250", "248", 275), ("body:251", "247", 274), ("body:251", "249", 276), ("body:252", "246", 273), ("body:252", "248", 275), ("body:253", "247", 274), ("body:253", "249", 276), ("body:254", "246", 273), ("body:254", "247", 274), ("body:254", "248", 275), ("body:254", "249", 276), ("body:263A", "255", 282), ("body:263A", "263", 290), ("body:263A", "17", 16), ("body:299", "323", 363), ("body:302", "304", 343), ("body:307", "309", 348), ("body:307", "310", 349), ("body:307", "309", 348), ("body:307", "310", 349), ("body:308", "306", 345), ("body:308", "307", 346), ("body:308", "307", 346), ("body:309", "311", 351), ("body:310", "311", 351), ("body:312", "309", 348), ("body:312", "310", 349), ("body:338E", "310", 349), ("body:338H", "309", 348), ("body:338H", "310", 349), ("body:338H", "338E", 412), ("body:358", "352", 429), ("body:371A", "371B", 458), ("body:376", "377", 466), ("body:376", "377B", 468), ("body:376", "333", 374), ("body:376", "335", 376), ("body:376", "337", 380), ("body:376", "337C", 383), ("body:376", "337F", 386), ("body:376A", "354A", 432), ("body:376A", "376", 464), ("body:376A", "376A", 465), ("body:376A", "377", 466), ("body:376A", "377B", 468), ("body:388", "377", 466), ("body:389", "377", 466), ("body:438", "437", 532), ("body:462N", "462H", 565), ("body:462N", "462M", 569), ("body:472", "467", 577), ("body:472", "467", 577), ("body:473", "467", 577), ("body:474", "466", 576), ("body:474", "467", 577), ("body:474", "466", 576), ("body:474", "467", 577), ("body:475", "467", 577), ("body:475", "467", 577), ("body:476", "467", 577), ("body:476", "467", 577), ("body:489A", "489B", 602)]
def instr_653_internalRefs_1 : List (String × String × Nat) :=
  [("body:489A", "489C", 603), ("body:489A", "489D", 604)]
def instr_653_internalRefs : List (String × String × Nat) :=
  instr_653_internalRefs_0 ++ (instr_653_internalRefs_1)
def instr_653_externalRefs : List (String × String × Nat) :=
  [("body:131", "ACT-XXXIX-1952", 584), ("body:131", "ORD-XXXV-1961", 646), ("body:131", "ACT-VI-1953", 578), ("body:139", "ACT-XXXIX-1952", 584), ("body:139", "ACT-VI-1953", 578), ("body:139", "ORD-XXXV-1961", 646), ("body:174", "ACT-V-1898", 109), ("body:176", "ACT-V-1898", 109), ("body:214", "Code of Criminal Procedure, 1882", 962), ("body:304", "PO-X-1984", 755), ("body:338E", "ACT-V-1898", 109), ("body:338H", "Criminal Law (Second Amendment) Ordinance, 1990", 962), ("body:462G", "ACT-XL-1997", 772), ("body:462O", "ACT-V-1898", 109), ("body:478", "Trade Marks Act, 1940", 962), ("body:496C", "ACT-V-1898", 109), ("body:498B", "ACT-XIX-1929", 91), ("body:502A", "ACT-V-1898", 109)]
def instr_653_defRefs : List (String × String × Nat) :=
  [("body:17", "Government", 3), ("body:263A", "Government", 3)]
def instr_653 : Instr :=
  { code := "ACT-XLV-1860",
    title := "Pakistan Penal Code (PPC),1860 (Under Review)",
    year := 1860,
    sections := instr_653_sections,
    defs := instr_653_defs,
    internalRefs := instr_653_internalRefs,
    externalRefs := instr_653_externalRefs,
    defRefs := instr_653_defRefs }
def instr_653_internal_expected_0 : List (String × String) :=
  []
theorem instr_653_internal_0 : internalFaults ⟨"", "", 0, instr_653_sections, [], instr_653_internalRefs_0, [], []⟩ = instr_653_internal_expected_0 := by decide +kernel
def instr_653_internal_expected_1 : List (String × String) :=
  []
theorem instr_653_internal_1 : internalFaults ⟨"", "", 0, instr_653_sections, [], instr_653_internalRefs_1, [], []⟩ = instr_653_internal_expected_1 := by decide +kernel
theorem instr_653_internal : internalFaults instr_653 = instr_653_internal_expected_0 ++ (instr_653_internal_expected_1) :=
  ((splitInternal instr_653 instr_653_sections instr_653_internalRefs_0 (instr_653_internalRefs_1) rfl rfl).trans
    (appEq instr_653_internal_0 instr_653_internal_1))
def instr_653_omitted_expected_0 : List (String × String) :=
  []
theorem instr_653_omitted_0 : omittedRefFaults ⟨"", "", 0, instr_653_sections, [], instr_653_internalRefs_0, [], []⟩ = instr_653_omitted_expected_0 := by decide +kernel
def instr_653_omitted_expected_1 : List (String × String) :=
  []
theorem instr_653_omitted_1 : omittedRefFaults ⟨"", "", 0, instr_653_sections, [], instr_653_internalRefs_1, [], []⟩ = instr_653_omitted_expected_1 := by decide +kernel
theorem instr_653_omitted : omittedRefFaults instr_653 = instr_653_omitted_expected_0 ++ (instr_653_omitted_expected_1) :=
  ((splitOmitted instr_653 instr_653_sections instr_653_internalRefs_0 (instr_653_internalRefs_1) rfl rfl).trans
    (appEq instr_653_omitted_0 instr_653_omitted_1))
theorem instr_653_external : externalFaults statuteIndex instr_653 = [("body:214", "Code of Criminal Procedure, 1882"), ("body:338H", "Criminal Law (Second Amendment) Ordinance, 1990"), ("body:478", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_653_defrefs : defRefFaults instr_653 = [] := by decide +kernel

-- ACT-LXXV-1976: Pakistan Plant Quarantine Act, 1976
def instr_654_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Convention", "def:crop", "def:import", "def:infection", "def:pest", "def:plant"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := true, subs := [] }]
def instr_654_defs : List String :=
  ["Convention", "crop", "import", "infection", "pest", "plant"]
def instr_654_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_654_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IV-1969", 150), ("body:6", "ACT-IV-1969", 150)]
def instr_654_defRefs : List (String × String × Nat) :=
  []
def instr_654 : Instr :=
  { code := "ACT-LXXV-1976",
    title := "Pakistan Plant Quarantine Act, 1976",
    year := 1976,
    sections := instr_654_sections,
    defs := instr_654_defs,
    internalRefs := instr_654_internalRefs,
    externalRefs := instr_654_externalRefs,
    defRefs := instr_654_defRefs }
theorem instr_654_internal : internalFaults instr_654 = [] := by decide +kernel
theorem instr_654_omitted : omittedRefFaults instr_654 = [] := by decide +kernel
theorem instr_654_external : externalFaults statuteIndex instr_654 = [] := by decide +kernel
theorem instr_654_defrefs : defRefFaults instr_654 = [] := by decide +kernel

-- ORD-CXXVI-2002: Pakistan Postal Services Management Board Ordinance, 2002
def instr_655_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "def:Auditor General", "def:Board", "def:Chairman", "def:Director General", "def:Fund", "def:member", "def:Pakistan Post Office Department", "def:Secretary", "def:SOE Act"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "3A", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "expl"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_655_defs : List String :=
  ["Auditor General", "Board", "Chairman", "Director General", "Fund", "member", "Pakistan Post Office Department", "Secretary", "SOE Act"]
def instr_655_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:20", "19", 20)]
def instr_655_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1898", 696), ("body:2", "ACT-VII-2023", 836), ("body:11", "ACT-LXXI-1973", 102), ("body:11", "ACT-V-2019-2", 743), ("body:21", "ACT-VI-1898", 696), ("body:28", "ACT-VII-2023", 836), ("body:29", "ACT-VI-1898", 696), ("body:29", "ACT-V-1873", 298), ("body:29", "Post Office Cash Certificates Act, 1917", 962), ("body:29", "ORD-XLII-1944", 697), ("body:29", "ACT-XVII-1933", 953)]
def instr_655_defRefs : List (String × String × Nat) :=
  []
def instr_655 : Instr :=
  { code := "ORD-CXXVI-2002",
    title := "Pakistan Postal Services Management Board Ordinance, 2002",
    year := 2002,
    sections := instr_655_sections,
    defs := instr_655_defs,
    internalRefs := instr_655_internalRefs,
    externalRefs := instr_655_externalRefs,
    defRefs := instr_655_defRefs }
theorem instr_655_internal : internalFaults instr_655 = [] := by decide +kernel
theorem instr_655_omitted : omittedRefFaults instr_655 = [] := by decide +kernel
theorem instr_655_external : externalFaults statuteIndex instr_655 = [("body:29", "Post Office Cash Certificates Act, 1917")] := by decide +kernel
theorem instr_655_defrefs : defRefFaults instr_655 = [] := by decide +kernel

-- ACT-VII-1977: Pakistan Railways Police Act, 1977
def instr_656_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "scl:(ii)", "cl:(ja)", "cl:(k)", "cl:(l)", "def:Chief Executive", "def:Code", "def:competent authority", "def:Inspector-General", "def:member", "def:offence", "def:officer", "def:Officer-in-Charge of Railway Police Station", "def:Provincial Police", "def:Railway", "def:railway employee", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "expl", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := true, subs := [] }]
def instr_656_defs : List String :=
  ["Chief Executive", "Code", "competent authority", "Inspector-General", "member", "offence", "officer", "Officer-in-Charge of Railway Police Station", "Provincial Police", "Railway", "railway employee", "regulations", "rules"]
def instr_656_internalRefs : List (String × String × Nat) :=
  [("body:15", "17", 16), ("body:19", "5", 4)]
def instr_656_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1861", 689), ("body:2", "ACT-IX-1890", 762), ("body:2", "ORD-XCII-2002", 758), ("body:3", "ACT-V-1861", 689), ("body:6", "Industrial Relations Ordinance, 1969", 962), ("body:9", "ACT-V-1861", 689), ("body:9", "ACT-V-1861", 689), ("body:9", "ACT-IX-1890", 762), ("body:13", "ACT-XLV-1860", 652)]
def instr_656_defRefs : List (String × String × Nat) :=
  []
def instr_656 : Instr :=
  { code := "ACT-VII-1977",
    title := "Pakistan Railways Police Act, 1977",
    year := 1977,
    sections := instr_656_sections,
    defs := instr_656_defs,
    internalRefs := instr_656_internalRefs,
    externalRefs := instr_656_externalRefs,
    defRefs := instr_656_defRefs }
theorem instr_656_internal : internalFaults instr_656 = [] := by decide +kernel
theorem instr_656_omitted : omittedRefFaults instr_656 = [] := by decide +kernel
theorem instr_656_external : externalFaults statuteIndex instr_656 = [("body:6", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_656_defrefs : defRefFaults instr_656 = [] := by decide +kernel

-- ORD-XIV-1959: Pakistan Rangers Ordinance, 1959
def instr_657_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "def:active duty", "def:Commandant", "def:Deputy Director-General", "def:Director-General", "def:Force", "def:member of the Force", "def:operational control", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(1A)", "ss:(1B)", "ss:(1C)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] }]
def instr_657_defs : List String :=
  ["active duty", "Commandant", "Deputy Director-General", "Director-General", "Force", "member of the Force", "operational control", "prescribed"]
def instr_657_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 4), ("body:2", "4", 4), ("body:2", "4", 4), ("body:5", "4", 4), ("body:15", "5", 5), ("body:15B", "4", 4), ("body:15B", "5", 5), ("body:18", "20", 22), ("body:19", "13", 13), ("body:19", "14", 14), ("body:19", "20", 22)]
def instr_657_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Rangers (Reconstitution) Order, 1971", 962), ("body:2", "West Pakistan Rangers Ordinance, 1959", 962), ("body:2", "ACT-LXXI-1973", 102), ("body:2", "West Pakistan Border Police Force Act, 1958", 962), ("body:2", "ACT-XLV-1860", 652), ("body:11", "ACT-V-1861", 689), ("body:11", "Evidence Act, 1872", 962), ("body:20", "ACT-V-1898", 109), ("body:22", "West Pakistan Border Police Act, 1959", 962), ("body:22", "Sind Rangers Force Act, 1943", 962)]
def instr_657_defRefs : List (String × String × Nat) :=
  []
def instr_657 : Instr :=
  { code := "ORD-XIV-1959",
    title := "Pakistan Rangers Ordinance, 1959",
    year := 1959,
    sections := instr_657_sections,
    defs := instr_657_defs,
    internalRefs := instr_657_internalRefs,
    externalRefs := instr_657_externalRefs,
    defRefs := instr_657_defRefs }
theorem instr_657_internal : internalFaults instr_657 = [] := by decide +kernel
theorem instr_657_omitted : omittedRefFaults instr_657 = [] := by decide +kernel
theorem instr_657_external : externalFaults statuteIndex instr_657 = [("body:2", "West Pakistan Rangers (Reconstitution) Order, 1971"), ("body:2", "West Pakistan Rangers Ordinance, 1959"), ("body:2", "West Pakistan Border Police Force Act, 1958"), ("body:11", "Evidence Act, 1872"), ("body:22", "West Pakistan Border Police Act, 1959"), ("body:22", "Sind Rangers Force Act, 1943")] := by decide +kernel
theorem instr_657_defrefs : defRefFaults instr_657 = [] := by decide +kernel

-- ACT-XV-1920: Pakistan Red Crescent Society Act
def instr_658_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(1B)", "ss:(1C)", "ss:(1D)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] }]
def instr_658_defs : List String :=
  []
def instr_658_internalRefs : List (String × String × Nat) :=
  [("body:3", "5", 4), ("body:7", "6", 5), ("body:7", "8", 7), ("body:8", "12", 11), ("body:8", "7", 6), ("body:9", "7", 6), ("body:10", "7", 6), ("body:11", "6", 5), ("body:11", "7", 6), ("body:11", "5", 4), ("body:11", "9", 8), ("body:12", "5", 4)]
def instr_658_externalRefs : List (String × String × Nat) :=
  [("body:8", "Pakistan Red Cross Society Order, 1947", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962)]
def instr_658_defRefs : List (String × String × Nat) :=
  []
def instr_658 : Instr :=
  { code := "ACT-XV-1920",
    title := "Pakistan Red Crescent Society Act",
    year := 1920,
    sections := instr_658_sections,
    defs := instr_658_defs,
    internalRefs := instr_658_internalRefs,
    externalRefs := instr_658_externalRefs,
    defRefs := instr_658_defRefs }
theorem instr_658_internal : internalFaults instr_658 = [] := by decide +kernel
theorem instr_658_omitted : omittedRefFaults instr_658 = [] := by decide +kernel
theorem instr_658_external : externalFaults statuteIndex instr_658 = [("body:8", "Pakistan Red Cross Society Order, 1947"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972")] := by decide +kernel
theorem instr_658_defrefs : defRefFaults instr_658 = [] := by decide +kernel

-- ORD-I-1980: Pakistan Refugees Rehabilitation Finance Corporation (Dissolution) Ordinance, 1980
def instr_659_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Corporation", "def:undertakings and properties"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)"] }]
def instr_659_defs : List String :=
  ["Corporation", "undertakings and properties"]
def instr_659_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2)]
def instr_659_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962), ("body:3", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962), ("body:4", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962)]
def instr_659_defRefs : List (String × String × Nat) :=
  []
def instr_659 : Instr :=
  { code := "ORD-I-1980",
    title := "Pakistan Refugees Rehabilitation Finance Corporation (Dissolution) Ordinance, 1980",
    year := 1980,
    sections := instr_659_sections,
    defs := instr_659_defs,
    internalRefs := instr_659_internalRefs,
    externalRefs := instr_659_externalRefs,
    defRefs := instr_659_defRefs }
theorem instr_659_internal : internalFaults instr_659 = [] := by decide +kernel
theorem instr_659_omitted : omittedRefFaults instr_659 = [] := by decide +kernel
theorem instr_659_external : externalFaults statuteIndex instr_659 = [("body:2", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959"), ("body:3", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959"), ("body:4", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959")] := by decide +kernel
theorem instr_659_defrefs : defRefFaults instr_659 = [] := by decide +kernel

-- ACT-III-1973: Pakistan Science Foundation Act, 1973
def instr_660_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Board", "def:Chairman", "def:Foundation"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] }]
def instr_660_defs : List String :=
  ["Board", "Chairman", "Foundation"]
def instr_660_internalRefs : List (String × String × Nat) :=
  []
def instr_660_externalRefs : List (String × String × Nat) :=
  [("body:15", "ORD-X-1961", 87)]
def instr_660_defRefs : List (String × String × Nat) :=
  []
def instr_660 : Instr :=
  { code := "ACT-III-1973",
    title := "Pakistan Science Foundation Act, 1973",
    year := 1973,
    sections := instr_660_sections,
    defs := instr_660_defs,
    internalRefs := instr_660_internalRefs,
    externalRefs := instr_660_externalRefs,
    defRefs := instr_660_defRefs }
theorem instr_660_internal : internalFaults instr_660 = [] := by decide +kernel
theorem instr_660_omitted : omittedRefFaults instr_660 = [] := by decide +kernel
theorem instr_660_external : externalFaults statuteIndex instr_660 = [] := by decide +kernel
theorem instr_660_defrefs : defRefFaults instr_660 = [] := by decide +kernel

-- ACT-III-2021: Pakistan Single Window Act, 2021.
def instr_661_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "ss:(2)", "def:Agreement on Trade Facilitation", "def:Board of Directors", "def:Chairperson", "def:electronic", "def:electronic document", "def:electronic signature", "def:Governing Council", "def:information", "def:lead agency", "def:member", "def:memorandum of understanding", "def:operating entity", "def:Pakistan single window", "def:prescribed", "def:registration", "def:risk management system", "def:rules", "def:secretariat", "def:secretary to the Governing Council", "def:selectivity criteria", "def:system", "def:trade bodies", "def:trade controls", "def:un-authorised access"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "sch1", label := "73", omitted := false, subs := [] },
   { ctx := "sch1", label := "74", omitted := false, subs := [] }]
def instr_661_defs : List String :=
  ["Agreement on Trade Facilitation", "Board of Directors", "Chairperson", "electronic", "electronic document", "electronic signature", "Governing Council", "information", "lead agency", "member", "memorandum of understanding", "operating entity", "Pakistan single window", "prescribed", "registration", "risk management system", "rules", "secretariat", "secretary to the Governing Council", "selectivity criteria", "system", "trade bodies", "trade controls", "un-authorised access"]
def instr_661_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "5", 4), ("body:2", "6", 5), ("body:2", "4", 3), ("body:14", "13", 12), ("body:17", "13", 12), ("body:23", "21", 20)]
def instr_661_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 113), ("body:6", "ACT-XIX-2017", 113), ("body:6", "ACT-XIX-2017", 113), ("body:7", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:14", "ACT-IV-1969", 150), ("body:14", "ORD-LI-2002", 200), ("body:14", "ACT-XL-2016", 708)]
def instr_661_defRefs : List (String × String × Nat) :=
  []
def instr_661 : Instr :=
  { code := "ACT-III-2021",
    title := "Pakistan Single Window Act, 2021.",
    year := 2021,
    sections := instr_661_sections,
    defs := instr_661_defs,
    internalRefs := instr_661_internalRefs,
    externalRefs := instr_661_externalRefs,
    defRefs := instr_661_defRefs }
theorem instr_661_internal : internalFaults instr_661 = [] := by decide +kernel
theorem instr_661_omitted : omittedRefFaults instr_661 = [] := by decide +kernel
theorem instr_661_external : externalFaults statuteIndex instr_661 = [("body:7", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_661_defrefs : defRefFaults instr_661 = [] := by decide +kernel

-- ACT-XLVIII-2023: Pakistan Sovereign Wealth Fund Act, 2023
def instr_662_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iv)", "scl:(v)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "def:asset", "def:Board", "def:foreign assets", "def:Fund", "def:investment manager", "def:investment mandate", "def:person", "def:regulations", "def:sub-fund", "def:Supervisory Council", "def:Schedule", "def:transfer assets"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(l)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "prov", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] }]
def instr_662_defs : List String :=
  ["asset", "Board", "foreign assets", "Fund", "investment manager", "investment mandate", "person", "regulations", "sub-fund", "Supervisory Council", "Schedule", "transfer assets"]
def instr_662_internalRefs : List (String × String × Nat) :=
  [("body:6", "28", 27), ("body:17", "25", 24), ("body:19", "18", 17), ("body:28", "6", 5), ("body:30", "29", 28), ("body:34", "26", 25), ("body:37", "36", 35), ("body:52", "9", 8), ("body:52", "9", 8), ("body:52", "9", 8)]
def instr_662_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VIII-2017", 750), ("body:2", "ACT-VIII-2017", 750), ("body:32", "ACT-VIII-2017", 750), ("body:35", "ORD-X-1961", 87), ("body:48", "ORD-LII-2000", 721), ("body:49", "ORD-XXII-2002", 751), ("body:50", "ACT-VII-2023", 836)]
def instr_662_defRefs : List (String × String × Nat) :=
  []
def instr_662 : Instr :=
  { code := "ACT-XLVIII-2023",
    title := "Pakistan Sovereign Wealth Fund Act, 2023",
    year := 2023,
    sections := instr_662_sections,
    defs := instr_662_defs,
    internalRefs := instr_662_internalRefs,
    externalRefs := instr_662_externalRefs,
    defRefs := instr_662_defRefs }
theorem instr_662_internal : internalFaults instr_662 = [] := by decide +kernel
theorem instr_662_omitted : omittedRefFaults instr_662 = [] := by decide +kernel
theorem instr_662_external : externalFaults statuteIndex instr_662 = [] := by decide +kernel
theorem instr_662_defrefs : defRefFaults instr_662 = [] := by decide +kernel

-- ORD-XX-1981: Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981
def instr_663_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "def:Chairman", "def:CJCSC", "def:Commission", "def:DCC", "def:NCA", "def:prescribed", "def:Secretary", "def:SPD"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(21)", "ss:(22)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] }]
def instr_663_defs : List String :=
  ["Chairman", "CJCSC", "Commission", "DCC", "NCA", "prescribed", "Secretary", "SPD"]
def instr_663_internalRefs : List (String × String × Nat) :=
  []
def instr_663_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-LIII-1952", 608), ("body:19", "Industrial Relations Ordinance, 1969", 962)]
def instr_663_defRefs : List (String × String × Nat) :=
  []
def instr_663 : Instr :=
  { code := "ORD-XX-1981",
    title := "Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981",
    year := 1981,
    sections := instr_663_sections,
    defs := instr_663_defs,
    internalRefs := instr_663_internalRefs,
    externalRefs := instr_663_externalRefs,
    defRefs := instr_663_defRefs }
theorem instr_663_internal : internalFaults instr_663 = [] := by decide +kernel
theorem instr_663_omitted : omittedRefFaults instr_663 = [] := by decide +kernel
theorem instr_663_external : externalFaults statuteIndex instr_663 = [("body:19", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_663_defrefs : defRefFaults instr_663 = [] := by decide +kernel

-- ACT-VI-1996: Pakistan Standards and Quality Control Authority Act, 1996
def instr_664_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:Authority", "def:Advisory Council", "def:article", "def:Board", "def:certificate", "def:Director-General", "def:Inspector", "def:license", "def:metrology", "def:Pakistan standard", "def:Pakistan Standards Institution", "def:prescribed", "def:process", "def:product", "def:quality", "def:quality assurance", "def:quality control", "def:rules", "def:standard", "def:testing", "def:training"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] }]
def instr_664_defs : List String :=
  ["Authority", "Advisory Council", "article", "Board", "certificate", "Director-General", "Inspector", "license", "metrology", "Pakistan standard", "Pakistan Standards Institution", "prescribed", "process", "product", "quality", "quality assurance", "quality control", "rules", "standard", "testing", "training"]
def instr_664_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "6", 5), ("body:2", "5", 4), ("body:2", "15", 14), ("body:12", "10", 9), ("body:12", "11", 10), ("body:12", "10", 9), ("body:12", "11", 10), ("body:15", "22", 21), ("body:15", "22", 21), ("body:15", "22", 21), ("body:18", "8", 7), ("body:20", "10", 9), ("body:20", "11", 10), ("body:20", "12", 11), ("body:21", "13", 12), ("body:21", "13", 12), ("body:22", "14", 13), ("body:29", "28", 27), ("body:38", "37", 36)]
def instr_664_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Produce (Grading and Marking) Act, 1937", 962), ("body:2", "ACT-XXI-1860", 819), ("body:13", "ACT-IV-1969", 150), ("body:18", "ACT-V-1898", 109), ("body:21", "ACT-IV-1969", 150), ("body:30", "ACT-XLV-1860", 652), ("body:39", "Pakistan Standards Institution (Certification Marks) Ordinance, 1961", 962)]
def instr_664_defRefs : List (String × String × Nat) :=
  []
def instr_664 : Instr :=
  { code := "ACT-VI-1996",
    title := "Pakistan Standards and Quality Control Authority Act, 1996",
    year := 1996,
    sections := instr_664_sections,
    defs := instr_664_defs,
    internalRefs := instr_664_internalRefs,
    externalRefs := instr_664_externalRefs,
    defRefs := instr_664_defRefs }
theorem instr_664_internal : internalFaults instr_664 = [] := by decide +kernel
theorem instr_664_omitted : omittedRefFaults instr_664 = [] := by decide +kernel
theorem instr_664_external : externalFaults statuteIndex instr_664 = [("body:2", "Agricultural Produce (Grading and Marking) Act, 1937"), ("body:39", "Pakistan Standards Institution (Certification Marks) Ordinance, 1961")] := by decide +kernel
theorem instr_664_defrefs : defRefFaults instr_664 = [] := by decide +kernel

-- ACT-XXVII-1976: Pakistan Study Centres Act, 1976
def instr_665_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Board", "def:Centre", "def:Commission", "def:Director", "def:Institute", "def:regulations", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] }]
def instr_665_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "Institute", "regulations", "rules"]
def instr_665_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "12", 12), ("body:2", "11", 11)]
def instr_665_externalRefs : List (String × String × Nat) :=
  []
def instr_665_defRefs : List (String × String × Nat) :=
  []
def instr_665 : Instr :=
  { code := "ACT-XXVII-1976",
    title := "Pakistan Study Centres Act, 1976",
    year := 1976,
    sections := instr_665_sections,
    defs := instr_665_defs,
    internalRefs := instr_665_internalRefs,
    externalRefs := instr_665_externalRefs,
    defRefs := instr_665_defRefs }
theorem instr_665_internal : internalFaults instr_665 = [] := by decide +kernel
theorem instr_665_omitted : omittedRefFaults instr_665 = [] := by decide +kernel
theorem instr_665_external : externalFaults statuteIndex instr_665 = [] := by decide +kernel
theorem instr_665_defrefs : defRefFaults instr_665 = [] := by decide +kernel

end PkLaw.Gen
