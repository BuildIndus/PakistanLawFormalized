-- shard-weight: 87801 heavy=false
-- Generated shard pk-acts-19 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VII-1990, ACT-XXII-1867, ORD-XII-2000, ACT-X-1920, ACT-III-2015, ACT-XLII-1997, ACT-XXXV-1952, ACT-XXIX-1976, ACT-XXII-2017, ACT-LXX-1973, ACT-VI-1972, ACT-XV-2013, ACT-VII-2012, ACT-XXI-1973, ACT-XXIV-1925, ACT-VII-1925, ORD-X-1949, ACT-XX-1896, ACT-X-1876, ACT-XXXII-2018, ORD-XXXIX-2002, ORD-XXVI-2002, ACT-XXXIV-2022, ACT-XXI-1860, ACT-IV-1925, ACT-VI-2013, ACT-XI-1996, ACT-XX-2012, ACT-III-1872, ACT-XVII-2021, ACT-I-1877, ORD-XVI-1962, ACT-XVI-1861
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

-- ACT-VII-1990: Sales Tax Act, 1990 (Same as on the official website of FBR dated 30-06-2026)
def instr_797_sections_0 : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(1A)", "cl:(c)", "cl:(d)", "ss:(1B)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(5A)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(6A)", "ss:(6B)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(9A)", "ss:(9B)", "ss:(9C)", "ss:(10)", "ss:(11)", "ss:(11A)", "ss:(11B)", "ss:(12)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "ss:(13)", "ss:(14)", "ss:(14A)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(17A)", "ss:(18)", "ss:(18A)", "ss:(19)", "ss:(20)", "ss:(20A)", "ss:(21)", "ss:(22)", "ss:(22A)", "ss:(23)", "ss:(24)", "ss:(25)", "ss:(27)", "ss:(28)", "ss:(28A)", "ss:(29)", "ss:(29A)", "ss:(30)", "ss:(31)", "ss:(31A)", "ss:(32)", "ss:(33)", "ss:(33A)", "ss:(34)", "ss:(35)", "ss:(36)", "ss:(37)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "ss:(38)", "ss:(39)", "ss:(40)", "ss:(41)", "ss:(42)", "ss:(43)", "cl:(gb)", "ss:(44)", "ss:(44A)", "ss:(45)", "ss:(46)", "expl", "ss:(46A)", "ss:(47)", "ss:(48)", "def:abettor", "def:active taxpayer", "def:advance receipt invoice", "def:algorithmic settlement mechanism", "def:Appellate Tribunal", "def:appropriate officer", "def:association of persons", "def:banking company", "def:Cargo Tracking System", "def:Chief Commissioner", "def:Commissioner", "def:common taxpayer identification number", "def:company", "def:computerized system", "def:cottage industry", "def:courier", "def:CREST", "def:Customs Act", "def:defaulter", "def:default surcharge", "def:distributor", "def:document", "def:e-intermediary", "def:electronic invoicing system", "def:e-bilty", "def:e-commerce", "def:establishment", "def:exempt supply", "def:firm", "def:goods", "def:importer", "def:KIBOR", "def:Local Inland Revenue Office", "def:licensed integrator", "def:produce", "def:producer", "def:National faceless centre", "def:Officer of Inland Revenue", "def:open market price", "def:payment intermediary", "def:person", "def:prescribed", "def:production monitoring system", "def:Provincial sales tax", "def:registered office", "def:registration number", "def:registered person", "def:retailer", "def:return", "def:sales tax", "def:sales tax account", "def:Schedule", "def:special audit", "def:Special Judge", "def:supply", "def:supply chain", "def:taxable activity", "def:tax fraction", "def:tax fraud", "def:taxable goods", "def:tax invoice", "def:taxable supply", "def:tax period", "def:Tier-1 retailer", "def:trust", "def:unit trust", "def:value of supply", "def:whistleblower", "def:zero-rated supply"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(1A)", "ss:(6)", "ss:(1B)", "ss:(2)", "prov", "cl:(aa)", "ss:(3)", "cl:(c)", "ss:(3A)", "ss:(3B)", "ss:(4)", "ss:(5)", "ss:(7)", "ss:(7A)", "scl:(i)", "scl:(ii)", "ss:(8)", "ss:(9)", "ss:(9A)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "3A", omitted := true, subs := [] },
   { ctx := "body", label := "3AA", omitted := true, subs := [] },
   { ctx := "body", label := "3AAA", omitted := true, subs := [] },
   { ctx := "body", label := "3B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "prov", "ss:(3)", "scl:(i)", "scl:(ii)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(caa)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "8B", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)", "ss:(4A)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "11A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11B", omitted := false, subs := [] },
   { ctx := "body", label := "11C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11E", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11F", omitted := false, subs := [] },
   { ctx := "body", label := "11G", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11H", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "12", omitted := true, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(1A)", "ss:(1B)", "ss:(2)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "14A", omitted := false, subs := [] },
   { ctx := "body", label := "14AB", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "14AC", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14AD", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "14AE", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "21A", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(ea)", "cl:(eb)", "cl:(f)", "prov", "ss:(1A)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(ff)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(8A)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "ss:(8B)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "25A", omitted := false, subs := [] },
   { ctx := "body", label := "25AA", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(3A)", "ss:(4)", "ss:(34)", "ss:(5)"] },
   { ctx := "body", label := "26A", omitted := true, subs := [] },
   { ctx := "body", label := "26AA", omitted := true, subs := [] },
   { ctx := "body", label := "26AB", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "ss:(2)", "ss:(2A)", "ss:(2B)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30AA", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30AB", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30B", omitted := false, subs := [] },
   { ctx := "body", label := "30C", omitted := false, subs := [] },
   { ctx := "body", label := "30CA", omitted := false, subs := [] },
   { ctx := "body", label := "30D", omitted := false, subs := [] },
   { ctx := "body", label := "30DD", omitted := false, subs := [] },
   { ctx := "body", label := "30DDD", omitted := false, subs := [] },
   { ctx := "body", label := "30DDDA", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "30DDDB", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30E", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "32AA", omitted := true, subs := [] },
   { ctx := "body", label := "32B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "cl:(g)", "scl:(iii)", "ss:(2)", "scl:(iv)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl"] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := true, subs := [] },
   { ctx := "body", label := "35A", omitted := true, subs := [] },
   { ctx := "body", label := "36", omitted := true, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37A", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(7)", "ss:(8)", "cl:(c)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "prov", "ss:(14)", "ss:(15)"] },
   { ctx := "body", label := "37B", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "37C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "37E", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "37F", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37G", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37H", omitted := false, subs := [] },
   { ctx := "body", label := "37I", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := true, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40A", omitted := true, subs := [] },
   { ctx := "body", label := "40B", omitted := false, subs := [] },
   { ctx := "body", label := "40C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "40D", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "40E", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "40F", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "41", omitted := true, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := true, subs := [] },
   { ctx := "body", label := "43A", omitted := true, subs := [] },
   { ctx := "body", label := "44", omitted := true, subs := [] },
   { ctx := "body", label := "45", omitted := true, subs := [] },
   { ctx := "body", label := "45A", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45B", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(1B)", "scl:(i)", "scl:(ii)", "ss:(1C)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "45C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "47A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "expl", "ss:(2)"] },
   { ctx := "body", label := "47AA", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "47AAA", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "47AB", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1A)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(ca)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "49A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50B", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "52A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "56A", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56AB", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "56B", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "56C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "58A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "expl", "ss:(4)"] },
   { ctx := "body", label := "58B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "ss:(6)"] },
   { ctx := "body", label := "58C", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "60", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "61A", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "67", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "67A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "72A", omitted := false, subs := [] },
   { ctx := "body", label := "72B", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "72C", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72D", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "expl", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "74A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "sch3", label := "18", omitted := false, subs := [] },
   { ctx := "sch3", label := "19", omitted := true, subs := [] },
   { ctx := "sch3", label := "20", omitted := true, subs := [] },
   { ctx := "sch3", label := "21", omitted := false, subs := [] },
   { ctx := "sch3", label := "22", omitted := false, subs := [] },
   { ctx := "sch3", label := "23", omitted := true, subs := [] },
   { ctx := "sch3", label := "24", omitted := true, subs := [] },
   { ctx := "sch3", label := "25", omitted := true, subs := [] },
   { ctx := "sch3", label := "26", omitted := true, subs := [] },
   { ctx := "sch3", label := "27", omitted := true, subs := [] },
   { ctx := "sch3", label := "28", omitted := true, subs := [] },
   { ctx := "sch3", label := "29", omitted := true, subs := [] },
   { ctx := "sch3", label := "30", omitted := true, subs := [] },
   { ctx := "sch3", label := "31", omitted := true, subs := [] },
   { ctx := "sch3", label := "32", omitted := true, subs := [] },
   { ctx := "sch3", label := "33", omitted := false, subs := [] },
   { ctx := "sch3", label := "34", omitted := true, subs := [] },
   { ctx := "sch3", label := "35", omitted := true, subs := [] },
   { ctx := "sch3", label := "36", omitted := true, subs := [] },
   { ctx := "sch3", label := "37", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch3", label := "51", omitted := false, subs := [] },
   { ctx := "sch3", label := "52", omitted := false, subs := [] },
   { ctx := "sch3", label := "53", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch3", label := "55", omitted := false, subs := [] },
   { ctx := "sch3", label := "56", omitted := false, subs := [] },
   { ctx := "sch3", label := "57", omitted := false, subs := [] },
   { ctx := "sch3", label := "58", omitted := false, subs := [] },
   { ctx := "sch3", label := "59", omitted := false, subs := [] },
   { ctx := "sch3", label := "60", omitted := false, subs := [] },
   { ctx := "sch3", label := "61", omitted := false, subs := [] },
   { ctx := "sch3", label := "62", omitted := false, subs := [] },
   { ctx := "sch3", label := "63", omitted := false, subs := [] },
   { ctx := "sch3", label := "64", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch3", label := "65", omitted := false, subs := [] },
   { ctx := "sch3", label := "66", omitted := false, subs := [] },
   { ctx := "sch3", label := "67", omitted := false, subs := [] },
   { ctx := "sch3", label := "68", omitted := false, subs := [] },
   { ctx := "sch3", label := "69", omitted := false, subs := [] },
   { ctx := "sch3", label := "70", omitted := false, subs := [] },
   { ctx := "sch3", label := "71", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch3", label := "72", omitted := false, subs := [] },
   { ctx := "sch3", label := "73", omitted := false, subs := [] },
   { ctx := "sch3", label := "74", omitted := false, subs := [] },
   { ctx := "sch3", label := "75", omitted := false, subs := [] },
   { ctx := "sch5", label := "1", omitted := true, subs := [] },
   { ctx := "sch5", label := "2", omitted := false, subs := [] },
   { ctx := "sch5", label := "3", omitted := false, subs := [] },
   { ctx := "sch5", label := "4", omitted := true, subs := [] },
   { ctx := "sch5", label := "5", omitted := false, subs := [] },
   { ctx := "sch5", label := "6", omitted := true, subs := [] },
   { ctx := "sch5", label := "6A", omitted := false, subs := [] },
   { ctx := "sch5", label := "7", omitted := false, subs := [] },
   { ctx := "sch5", label := "8", omitted := false, subs := [] },
   { ctx := "sch5", label := "8A", omitted := false, subs := [] },
   { ctx := "sch5", label := "9", omitted := false, subs := [] },
   { ctx := "sch5", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch5", label := "11", omitted := true, subs := [] },
   { ctx := "sch5", label := "12", omitted := false, subs := ["scl:(i)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "ss:(1)"] },
   { ctx := "sch5", label := "13", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch5", label := "15", omitted := false, subs := [] },
   { ctx := "sch5", label := "16", omitted := false, subs := [] },
   { ctx := "sch5", label := "17", omitted := false, subs := [] },
   { ctx := "sch5", label := "18", omitted := false, subs := [] },
   { ctx := "sch5", label := "19", omitted := true, subs := [] },
   { ctx := "sch5", label := "20", omitted := false, subs := [] },
   { ctx := "sch5", label := "21", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := true, subs := [] },
   { ctx := "sch6", label := "5", omitted := true, subs := [] },
   { ctx := "sch6", label := "6", omitted := true, subs := [] },
   { ctx := "sch6", label := "7", omitted := true, subs := [] },
   { ctx := "sch6", label := "8", omitted := true, subs := [] },
   { ctx := "sch6", label := "9", omitted := true, subs := [] },
   { ctx := "sch6", label := "10", omitted := true, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch6", label := "12", omitted := false, subs := [] },
   { ctx := "sch6", label := "13", omitted := false, subs := [] },
   { ctx := "sch6", label := "14", omitted := false, subs := [] },
   { ctx := "sch6", label := "15", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "16", omitted := false, subs := [] },
   { ctx := "sch6", label := "17", omitted := false, subs := [] },
   { ctx := "sch6", label := "18", omitted := false, subs := [] },
   { ctx := "sch6", label := "19", omitted := false, subs := [] },
   { ctx := "sch6", label := "20", omitted := true, subs := [] },
   { ctx := "sch6", label := "21", omitted := false, subs := [] },
   { ctx := "sch6", label := "22", omitted := true, subs := [] },
   { ctx := "sch6", label := "23", omitted := false, subs := [] },
   { ctx := "sch6", label := "24", omitted := true, subs := [] },
   { ctx := "sch6", label := "25", omitted := true, subs := [] },
   { ctx := "sch6", label := "26", omitted := true, subs := [] },
   { ctx := "sch6", label := "27", omitted := false, subs := [] },
   { ctx := "sch6", label := "28", omitted := true, subs := [] },
   { ctx := "sch6", label := "29", omitted := true, subs := [] },
   { ctx := "sch6", label := "29A", omitted := true, subs := [] },
   { ctx := "sch6", label := "9B", omitted := true, subs := [] },
   { ctx := "sch6", label := "29C", omitted := true, subs := [] },
   { ctx := "sch6", label := "30", omitted := true, subs := [] },
   { ctx := "sch6", label := "31", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "32", omitted := false, subs := [] },
   { ctx := "sch6", label := "33", omitted := false, subs := [] },
   { ctx := "sch6", label := "34", omitted := true, subs := [] },
   { ctx := "sch6", label := "35", omitted := true, subs := [] },
   { ctx := "sch6", label := "36", omitted := true, subs := [] },
   { ctx := "sch6", label := "37", omitted := true, subs := [] },
   { ctx := "sch6", label := "38", omitted := false, subs := [] },
   { ctx := "sch6", label := "39", omitted := true, subs := [] },
   { ctx := "sch6", label := "40", omitted := true, subs := [] },
   { ctx := "sch6", label := "41", omitted := true, subs := [] },
   { ctx := "sch6", label := "42", omitted := true, subs := [] },
   { ctx := "sch6", label := "43", omitted := true, subs := [] },
   { ctx := "sch6", label := "44", omitted := true, subs := [] },
   { ctx := "sch6", label := "45", omitted := false, subs := [] },
   { ctx := "sch6", label := "46", omitted := true, subs := [] },
   { ctx := "sch6", label := "47", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "48", omitted := false, subs := [] },
   { ctx := "sch6", label := "49", omitted := false, subs := [] },
   { ctx := "sch6", label := "50", omitted := false, subs := [] },
   { ctx := "sch6", label := "51", omitted := false, subs := [] },
   { ctx := "sch6", label := "52", omitted := false, subs := [] },
   { ctx := "sch6", label := "52A", omitted := false, subs := [] },
   { ctx := "sch6", label := "53", omitted := false, subs := [] },
   { ctx := "sch6", label := "54", omitted := false, subs := [] },
   { ctx := "sch6", label := "55", omitted := false, subs := [] },
   { ctx := "sch6", label := "56", omitted := true, subs := [] },
   { ctx := "sch6", label := "57", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "58", omitted := false, subs := [] },
   { ctx := "sch6", label := "59", omitted := false, subs := [] },
   { ctx := "sch6", label := "60", omitted := false, subs := [] },
   { ctx := "sch6", label := "61", omitted := false, subs := [] },
   { ctx := "sch6", label := "62", omitted := true, subs := [] },
   { ctx := "sch6", label := "63", omitted := false, subs := [] },
   { ctx := "sch6", label := "64", omitted := true, subs := [] },
   { ctx := "sch6", label := "65", omitted := true, subs := [] },
   { ctx := "sch6", label := "66", omitted := true, subs := [] },
   { ctx := "sch6", label := "67", omitted := true, subs := [] },
   { ctx := "sch6", label := "68", omitted := true, subs := [] },
   { ctx := "sch6", label := "69", omitted := true, subs := [] },
   { ctx := "sch6", label := "70", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "71", omitted := false, subs := [] },
   { ctx := "sch6", label := "72", omitted := false, subs := [] },
   { ctx := "sch6", label := "73", omitted := true, subs := [] },
   { ctx := "sch6", label := "73A", omitted := true, subs := [] },
   { ctx := "sch6", label := "74", omitted := true, subs := [] },
   { ctx := "sch6", label := "75", omitted := true, subs := [] },
   { ctx := "sch6", label := "76", omitted := true, subs := [] },
   { ctx := "sch6", label := "77", omitted := true, subs := [] },
   { ctx := "sch6", label := "78", omitted := true, subs := [] },
   { ctx := "sch6", label := "79", omitted := true, subs := [] },
   { ctx := "sch6", label := "80", omitted := true, subs := [] },
   { ctx := "sch6", label := "81", omitted := false, subs := [] },
   { ctx := "sch6", label := "82", omitted := true, subs := [] },
   { ctx := "sch6", label := "83", omitted := true, subs := [] },
   { ctx := "sch6", label := "84", omitted := false, subs := [] },
   { ctx := "sch6", label := "85", omitted := true, subs := [] },
   { ctx := "sch6", label := "86", omitted := false, subs := [] },
   { ctx := "sch6", label := "87", omitted := false, subs := [] },
   { ctx := "sch6", label := "88", omitted := false, subs := [] },
   { ctx := "sch6", label := "89", omitted := false, subs := [] },
   { ctx := "sch6", label := "90", omitted := false, subs := [] },
   { ctx := "sch6", label := "91", omitted := true, subs := [] },
   { ctx := "sch6", label := "92", omitted := false, subs := [] },
   { ctx := "sch6", label := "94", omitted := false, subs := [] },
   { ctx := "sch6", label := "95", omitted := true, subs := [] },
   { ctx := "sch6", label := "96", omitted := false, subs := [] },
   { ctx := "sch6", label := "97", omitted := false, subs := [] },
   { ctx := "sch6", label := "98", omitted := false, subs := [] },
   { ctx := "sch6", label := "99", omitted := false, subs := [] },
   { ctx := "sch6", label := "100", omitted := false, subs := ["ss:(1)", "scl:(iv)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch6", label := "100C", omitted := false, subs := ["ss:(1)", "scl:(iv)"] },
   { ctx := "sch6", label := "101", omitted := true, subs := [] },
   { ctx := "sch6", label := "102", omitted := false, subs := [] },
   { ctx := "sch6", label := "103", omitted := true, subs := [] },
   { ctx := "sch6", label := "104", omitted := false, subs := [] },
   { ctx := "sch6", label := "105", omitted := false, subs := [] },
   { ctx := "sch6", label := "106", omitted := true, subs := [] },
   { ctx := "sch6", label := "107", omitted := false, subs := [] },
   { ctx := "sch6", label := "108", omitted := true, subs := [] },
   { ctx := "sch6", label := "109", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "110", omitted := false, subs := [] },
   { ctx := "sch6", label := "111", omitted := false, subs := [] },
   { ctx := "sch6", label := "112", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch6", label := "12", omitted := false, subs := [] },
   { ctx := "sch6", label := "13", omitted := false, subs := [] },
   { ctx := "sch6", label := "14", omitted := false, subs := [] },
   { ctx := "sch6", label := "15", omitted := false, subs := [] },
   { ctx := "sch6", label := "16", omitted := false, subs := [] },
   { ctx := "sch6", label := "17", omitted := false, subs := [] },
   { ctx := "sch6", label := "18", omitted := false, subs := [] },
   { ctx := "sch6", label := "19", omitted := false, subs := [] },
   { ctx := "sch6", label := "20", omitted := false, subs := [] },
   { ctx := "sch6", label := "21", omitted := false, subs := [] },
   { ctx := "sch6", label := "22", omitted := false, subs := [] },
   { ctx := "sch6", label := "23", omitted := false, subs := [] },
   { ctx := "sch6", label := "24", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "25", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := ["cl:(a)", "ss:(1)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch6", label := "12", omitted := false, subs := [] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := false, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := false, subs := [] },
   { ctx := "sch6", label := "8", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := false, subs := [] },
   { ctx := "sch6", label := "12", omitted := false, subs := [] },
   { ctx := "sch6", label := "13", omitted := false, subs := [] },
   { ctx := "sch6", label := "14", omitted := false, subs := [] },
   { ctx := "sch6", label := "15", omitted := false, subs := [] },
   { ctx := "sch6", label := "16", omitted := false, subs := [] },
   { ctx := "sch6", label := "17", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "18", omitted := false, subs := [] },
   { ctx := "sch6", label := "113", omitted := false, subs := [] },
   { ctx := "sch6", label := "114", omitted := false, subs := [] },
   { ctx := "sch6", label := "115", omitted := true, subs := [] },
   { ctx := "sch6", label := "116", omitted := false, subs := [] },
   { ctx := "sch6", label := "117", omitted := false, subs := [] },
   { ctx := "sch6", label := "118", omitted := false, subs := [] },
   { ctx := "sch6", label := "119", omitted := false, subs := [] },
   { ctx := "sch6", label := "120", omitted := true, subs := [] },
   { ctx := "sch6", label := "121", omitted := false, subs := ["expl"] },
   { ctx := "sch6", label := "122", omitted := false, subs := [] },
   { ctx := "sch6", label := "123", omitted := true, subs := [] },
   { ctx := "sch6", label := "124", omitted := true, subs := [] },
   { ctx := "sch6", label := "125", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "126", omitted := false, subs := [] },
   { ctx := "sch6", label := "127", omitted := false, subs := [] },
   { ctx := "sch6", label := "128", omitted := true, subs := [] },
   { ctx := "sch6", label := "129", omitted := false, subs := [] },
   { ctx := "sch6", label := "130", omitted := false, subs := [] },
   { ctx := "sch6", label := "131", omitted := false, subs := [] },
   { ctx := "sch6", label := "132", omitted := false, subs := [] },
   { ctx := "sch6", label := "133", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "2N", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "2", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "134", omitted := false, subs := [] },
   { ctx := "sch6", label := "135", omitted := false, subs := [] },
   { ctx := "sch6", label := "136", omitted := false, subs := [] },
   { ctx := "sch6", label := "137", omitted := false, subs := [] },
   { ctx := "sch6", label := "138", omitted := false, subs := [] },
   { ctx := "sch6", label := "139", omitted := false, subs := [] },
   { ctx := "sch6", label := "140", omitted := false, subs := [] },
   { ctx := "sch6", label := "141", omitted := false, subs := [] },
   { ctx := "sch6", label := "142", omitted := false, subs := [] },
   { ctx := "sch6", label := "143", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch6", label := "144", omitted := false, subs := [] },
   { ctx := "sch6", label := "145", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "sch6", label := "146", omitted := false, subs := [] },
   { ctx := "sch6", label := "147", omitted := false, subs := [] },
   { ctx := "sch6", label := "148", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "149", omitted := false, subs := [] },
   { ctx := "sch6", label := "151", omitted := false, subs := [] },
   { ctx := "sch6", label := "152", omitted := false, subs := [] },
   { ctx := "sch6", label := "154", omitted := false, subs := [] },
   { ctx := "sch6", label := "155", omitted := false, subs := [] },
   { ctx := "sch6", label := "156", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(1)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch6", label := "157", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch6", label := "158", omitted := false, subs := [] },
   { ctx := "sch6", label := "159", omitted := false, subs := [] },
   { ctx := "sch6", label := "160", omitted := false, subs := [] },
   { ctx := "sch6", label := "161", omitted := false, subs := [] },
   { ctx := "sch6", label := "162", omitted := false, subs := [] },
   { ctx := "sch6", label := "163", omitted := false, subs := ["prov"] },
   { ctx := "sch6", label := "164", omitted := false, subs := [] },
   { ctx := "sch6", label := "165", omitted := false, subs := [] },
   { ctx := "sch6", label := "166", omitted := false, subs := [] },
   { ctx := "sch6", label := "167", omitted := false, subs := [] },
   { ctx := "sch6", label := "168", omitted := false, subs := [] },
   { ctx := "sch6", label := "169", omitted := false, subs := [] },
   { ctx := "sch6", label := "170", omitted := false, subs := [] },
   { ctx := "sch6", label := "171", omitted := false, subs := [] },
   { ctx := "sch6", label := "172", omitted := false, subs := [] },
   { ctx := "sch6", label := "173", omitted := false, subs := [] },
   { ctx := "sch6", label := "174", omitted := true, subs := [] },
   { ctx := "sch6", label := "175", omitted := false, subs := [] },
   { ctx := "sch6", label := "176", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "sch6", label := "177", omitted := false, subs := [] },
   { ctx := "sch6", label := "178", omitted := false, subs := [] },
   { ctx := "sch6", label := "179", omitted := false, subs := [] },
   { ctx := "sch6", label := "180", omitted := false, subs := [] },
   { ctx := "sch6", label := "181", omitted := false, subs := ["prov"] },
   { ctx := "sch6", label := "181A", omitted := false, subs := ["prov"] },
   { ctx := "sch6", label := "185", omitted := false, subs := ["scl:(i)", "scl:(ii)", "ss:(1)", "ss:(3)"] },
   { ctx := "sch6", label := "146", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := [] },
   { ctx := "sch6", label := "4", omitted := false, subs := [] },
   { ctx := "sch6", label := "5", omitted := true, subs := [] },
   { ctx := "sch6", label := "6", omitted := false, subs := [] },
   { ctx := "sch6", label := "7", omitted := true, subs := [] },
   { ctx := "sch6", label := "08", omitted := false, subs := [] },
   { ctx := "sch6", label := "9", omitted := false, subs := [] },
   { ctx := "sch6", label := "10", omitted := false, subs := [] },
   { ctx := "sch6", label := "11", omitted := true, subs := [] },
   { ctx := "sch6", label := "12", omitted := true, subs := [] },
   { ctx := "sch6", label := "13", omitted := true, subs := [] },
   { ctx := "sch6", label := "14", omitted := true, subs := [] },
   { ctx := "sch6", label := "15", omitted := false, subs := [] },
   { ctx := "sch6", label := "16", omitted := false, subs := [] },
   { ctx := "sch6", label := "17", omitted := true, subs := [] },
   { ctx := "sch6", label := "18", omitted := true, subs := [] },
   { ctx := "sch6", label := "19", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch6", label := "20", omitted := true, subs := [] },
   { ctx := "sch6", label := "21", omitted := true, subs := [] },
   { ctx := "sch6", label := "22", omitted := false, subs := [] },
   { ctx := "sch6", label := "23", omitted := false, subs := [] },
   { ctx := "sch6", label := "24", omitted := true, subs := [] },
   { ctx := "sch6", label := "25", omitted := true, subs := [] },
   { ctx := "sch6", label := "26", omitted := false, subs := [] },
   { ctx := "sch6", label := "27", omitted := false, subs := [] },
   { ctx := "sch6", label := "28", omitted := false, subs := [] },
   { ctx := "sch6", label := "29", omitted := false, subs := [] },
   { ctx := "sch6", label := "30", omitted := false, subs := [] },
   { ctx := "sch6", label := "31", omitted := false, subs := [] },
   { ctx := "sch6", label := "32", omitted := false, subs := [] },
   { ctx := "sch6", label := "33", omitted := false, subs := [] },
   { ctx := "sch6", label := "34", omitted := false, subs := [] },
   { ctx := "sch6", label := "35", omitted := false, subs := [] },
   { ctx := "sch6", label := "36", omitted := false, subs := [] },
   { ctx := "sch6", label := "37", omitted := false, subs := [] },
   { ctx := "sch6", label := "38", omitted := false, subs := [] },
   { ctx := "sch6", label := "39", omitted := false, subs := [] },
   { ctx := "sch6", label := "51", omitted := false, subs := [] },
   { ctx := "sch6", label := "52", omitted := false, subs := [] },
   { ctx := "sch6", label := "53", omitted := false, subs := [] },
   { ctx := "sch6", label := "54", omitted := false, subs := [] },
   { ctx := "sch6", label := "55", omitted := false, subs := [] },
   { ctx := "sch6", label := "56", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch6", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch6", label := "1", omitted := false, subs := [] },
   { ctx := "sch6", label := "2", omitted := false, subs := [] },
   { ctx := "sch6", label := "3", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "expl", "cl:(a)", "cl:(b)"] },
   { ctx := "sch7", label := "1", omitted := false, subs := [] },
   { ctx := "sch7", label := "3", omitted := false, subs := [] },
   { ctx := "sch7", label := "4", omitted := false, subs := [] },
   { ctx := "sch7", label := "5", omitted := false, subs := [] },
   { ctx := "sch7", label := "6", omitted := false, subs := [] },
   { ctx := "sch7", label := "7", omitted := false, subs := [] },
   { ctx := "sch7", label := "8", omitted := false, subs := [] },
   { ctx := "sch7", label := "9", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch7", label := "10", omitted := false, subs := [] },
   { ctx := "sch7", label := "11", omitted := false, subs := [] },
   { ctx := "sch7", label := "12", omitted := false, subs := [] },
   { ctx := "sch7", label := "2", omitted := false, subs := [] },
   { ctx := "sch7", label := "14", omitted := false, subs := [] },
   { ctx := "sch7", label := "15B", omitted := false, subs := [] },
   { ctx := "sch7", label := "17", omitted := false, subs := [] }]
def instr_797_sections_1 : List Section :=
  [{ ctx := "sch7", label := "18", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)"] },
   { ctx := "sch7", label := "19", omitted := false, subs := [] },
   { ctx := "sch7", label := "2", omitted := false, subs := ["scl:(ii)"] },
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
   { ctx := "sch7", label := "11", omitted := false, subs := ["prov", "ss:(1)", "ss:(4)", "expl"] },
   { ctx := "sch7", label := "1", omitted := false, subs := [] },
   { ctx := "sch7", label := "2", omitted := false, subs := [] },
   { ctx := "sch7", label := "3", omitted := false, subs := [] },
   { ctx := "sch7", label := "4", omitted := false, subs := [] },
   { ctx := "sch7", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "sch8", label := "1", omitted := true, subs := [] },
   { ctx := "sch8", label := "2", omitted := true, subs := [] },
   { ctx := "sch8", label := "3", omitted := true, subs := [] },
   { ctx := "sch8", label := "4", omitted := false, subs := [] },
   { ctx := "sch8", label := "5", omitted := true, subs := [] },
   { ctx := "sch8", label := "6", omitted := false, subs := [] },
   { ctx := "sch8", label := "7", omitted := false, subs := [] },
   { ctx := "sch8", label := "8", omitted := false, subs := [] },
   { ctx := "sch8", label := "9", omitted := false, subs := [] },
   { ctx := "sch8", label := "10", omitted := false, subs := [] },
   { ctx := "sch8", label := "11", omitted := false, subs := [] },
   { ctx := "sch8", label := "12", omitted := false, subs := [] },
   { ctx := "sch8", label := "13", omitted := false, subs := [] },
   { ctx := "sch8", label := "14", omitted := false, subs := [] },
   { ctx := "sch8", label := "15", omitted := false, subs := [] },
   { ctx := "sch8", label := "16", omitted := false, subs := [] },
   { ctx := "sch8", label := "17", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch8", label := "18", omitted := true, subs := [] },
   { ctx := "sch8", label := "19", omitted := true, subs := [] },
   { ctx := "sch8", label := "20", omitted := false, subs := [] },
   { ctx := "sch8", label := "21", omitted := true, subs := [] },
   { ctx := "sch8", label := "22", omitted := true, subs := [] },
   { ctx := "sch8", label := "23", omitted := false, subs := [] },
   { ctx := "sch8", label := "25", omitted := true, subs := [] },
   { ctx := "sch8", label := "26", omitted := false, subs := [] },
   { ctx := "sch8", label := "31", omitted := false, subs := [] },
   { ctx := "sch8", label := "32", omitted := false, subs := [] },
   { ctx := "sch8", label := "33", omitted := false, subs := [] },
   { ctx := "sch8", label := "34", omitted := false, subs := [] },
   { ctx := "sch8", label := "43", omitted := false, subs := [] },
   { ctx := "sch8", label := "44", omitted := false, subs := [] },
   { ctx := "sch8", label := "45", omitted := false, subs := [] },
   { ctx := "sch8", label := "46", omitted := false, subs := [] },
   { ctx := "sch8", label := "47", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch8", label := "50", omitted := true, subs := [] },
   { ctx := "sch8", label := "51", omitted := true, subs := [] },
   { ctx := "sch8", label := "52", omitted := true, subs := [] },
   { ctx := "sch8", label := "53", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(1)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)"] },
   { ctx := "sch8", label := "54", omitted := false, subs := [] },
   { ctx := "sch8", label := "55", omitted := false, subs := [] },
   { ctx := "sch8", label := "56", omitted := false, subs := [] },
   { ctx := "sch8", label := "57", omitted := false, subs := [] },
   { ctx := "sch8", label := "58", omitted := true, subs := [] },
   { ctx := "sch8", label := "59", omitted := false, subs := [] },
   { ctx := "sch8", label := "60", omitted := false, subs := [] },
   { ctx := "sch8", label := "61", omitted := false, subs := [] },
   { ctx := "sch8", label := "62", omitted := false, subs := [] },
   { ctx := "sch8", label := "63", omitted := false, subs := [] },
   { ctx := "sch8", label := "64", omitted := false, subs := [] },
   { ctx := "sch8", label := "65", omitted := true, subs := [] },
   { ctx := "sch8", label := "66", omitted := false, subs := [] },
   { ctx := "sch8", label := "67", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch8", label := "68", omitted := false, subs := [] },
   { ctx := "sch8", label := "69", omitted := false, subs := [] },
   { ctx := "sch8", label := "70", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch8", label := "71", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "sch8", label := "72", omitted := false, subs := [] },
   { ctx := "sch8", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch8", label := "74", omitted := false, subs := [] },
   { ctx := "sch8", label := "78", omitted := false, subs := [] },
   { ctx := "sch8", label := "79", omitted := false, subs := [] },
   { ctx := "sch8", label := "80", omitted := false, subs := [] },
   { ctx := "sch8", label := "81", omitted := false, subs := ["scl:(ii)"] },
   { ctx := "sch8", label := "82", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch8", label := "84", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)"] },
   { ctx := "sch8", label := "85", omitted := false, subs := [] },
   { ctx := "sch8", label := "86", omitted := false, subs := [] },
   { ctx := "sch8", label := "87", omitted := false, subs := [] },
   { ctx := "sch8", label := "88", omitted := false, subs := ["scl:(i)"] },
   { ctx := "sch8", label := "89", omitted := false, subs := ["scl:(ii)", "prov"] },
   { ctx := "sch8", label := "90", omitted := false, subs := ["ss:(1)", "expl"] },
   { ctx := "sch8", label := "1", omitted := false, subs := [] },
   { ctx := "sch8", label := "2", omitted := false, subs := [] },
   { ctx := "sch8", label := "3", omitted := false, subs := [] },
   { ctx := "sch8", label := "4", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch9", label := "1", omitted := false, subs := ["prov", "expl", "ss:(1)"] },
   { ctx := "sch9", label := "1", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(ii)", "scl:(iii)", "scl:(vi)"] },
   { ctx := "sch10", label := "1", omitted := false, subs := [] },
   { ctx := "sch10", label := "2", omitted := false, subs := [] },
   { ctx := "sch10", label := "3", omitted := false, subs := ["ss:(2)", "ss:(1)"] },
   { ctx := "sch10", label := "1", omitted := false, subs := [] },
   { ctx := "sch10", label := "2", omitted := false, subs := [] },
   { ctx := "sch10", label := "3", omitted := false, subs := [] },
   { ctx := "sch10", label := "4", omitted := false, subs := [] },
   { ctx := "sch10", label := "5", omitted := false, subs := [] },
   { ctx := "sch11", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch11", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "sch11", label := "3", omitted := false, subs := [] },
   { ctx := "sch11", label := "4", omitted := false, subs := [] },
   { ctx := "sch11", label := "5", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch11", label := "6", omitted := false, subs := [] },
   { ctx := "sch11", label := "8", omitted := false, subs := [] },
   { ctx := "sch11", label := "9", omitted := false, subs := [] },
   { ctx := "sch11", label := "10", omitted := false, subs := [] },
   { ctx := "sch11", label := "11", omitted := false, subs := [] },
   { ctx := "sch11", label := "12", omitted := false, subs := [] },
   { ctx := "sch11", label := "13", omitted := false, subs := [] },
   { ctx := "sch11", label := "14", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "sch12", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(3)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch12", label := "1", omitted := false, subs := [] },
   { ctx := "sch12", label := "2", omitted := false, subs := [] },
   { ctx := "sch12", label := "3", omitted := false, subs := ["scl:(i)", "prov", "scl:(ii)", "scl:(iii)", "scl:(iv)"] }]
def instr_797_sections : List Section :=
  instr_797_sections_0 ++ (instr_797_sections_1)
def instr_797_defs : List String :=
  ["abettor", "active taxpayer", "advance receipt invoice", "algorithmic settlement mechanism", "Appellate Tribunal", "appropriate officer", "association of persons", "banking company", "Cargo Tracking System", "Chief Commissioner", "Commissioner", "common taxpayer identification number", "company", "computerized system", "cottage industry", "courier", "CREST", "Customs Act", "defaulter", "default surcharge", "distributor", "document", "e-intermediary", "electronic invoicing system", "e-bilty", "e-commerce", "establishment", "exempt supply", "firm", "goods", "importer", "KIBOR", "Local Inland Revenue Office", "licensed integrator", "produce", "producer", "National faceless centre", "Officer of Inland Revenue", "open market price", "payment intermediary", "person", "prescribed", "production monitoring system", "Provincial sales tax", "registered office", "registration number", "registered person", "retailer", "return", "sales tax", "sales tax account", "Schedule", "special audit", "Special Judge", "supply", "supply chain", "taxable activity", "tax fraction", "tax fraud", "taxable goods", "tax invoice", "taxable supply", "tax period", "Tier-1 retailer", "trust", "unit trust", "value of supply", "whistleblower", "zero-rated supply"]
def instr_797_internalRefs : List (String × String × Nat) :=
  [("body:2", "2", 1), ("body:2", "21", 40), ("body:2", "26", 48), ("body:2", "114", 433), ("body:2", "47AA", 113), ("body:2", "30", 55), ("body:2", "30", 55), ("body:2", "30", 55), ("body:2", "34", 75), ("body:2", "26", 48), ("body:2", "52A", 124), ("body:2", "14", 28), ("body:2", "13", 27), ("body:2", "30", 55), ("body:2", "76", 162), ("body:2", "32A", 70), ("body:2", "3", 2), ("body:2", "73", 158), ("body:2", "13", 27), ("body:2", "23", 43), ("body:2", "13", 27), ("body:2", "4", 7), ("body:2", "4", 7), ("body:3", "8", 12), ("body:3", "4", 7), ("body:3", "2", 1), ("body:3", "2", 1), ("body:4", "3", 2), ("body:6", "2", 1), ("body:7", "8", 12), ("body:7", "73", 158), ("body:7", "3", 2), ("body:7", "9", 15), ("body:8", "3", 2), ("body:8", "26", 48), ("body:8", "23", 43), ("body:8B", "3", 2), ("body:10", "8B", 14), ("body:11A", "48", 116), ("body:11A", "33", 74), ("body:11D", "26", 48), ("body:11D", "25", 45), ("body:11D", "38A", 91), ("body:11D", "2", 1), ("body:11E", "33", 74), ("body:11E", "34", 75), ("body:11F", "3", 2), ("body:11F", "33", 74), ("body:11F", "34", 75), ("body:11G", "11D", 21), ("body:11G", "11F", 23), ("body:11G", "11D", 21), ("body:11G", "11E", 22), ("body:11G", "11F", 23), ("body:11G", "11D", 21), ("body:11G", "11E", 22), ("body:11G", "11F", 23), ("body:11G", "6", 9), ("body:11G", "3", 2), ("body:11H", "25", 45), ("body:11H", "72B", 155), ("body:11H", "11E", 22), ("body:11H", "57", 133), ("body:11H", "25", 45), ("body:11H", "37", 80), ("body:13", "3", 2), ("body:14", "3", 2), ("body:14", "3", 2), ("body:14AD", "14AC", 31), ("body:14AD", "14AC", 31), ("body:14AE", "14AC", 31), ("body:14AE", "14AD", 32), ("body:21", "23", 43), ("body:21", "40C", 97), ("body:22", "73", 158), ("body:23", "40C", 97), ("body:25", "72B", 155), ("body:25", "72B", 155), ("body:25", "11E", 22), ("body:25", "11E", 22), ("body:25", "11D", 21), ("body:25", "33", 74), ("body:25", "11E", 22), ("body:25", "34", 75), ("body:25", "33", 74), ("body:25", "11E", 22), ("body:25", "34", 75), ("body:25", "33", 74), ("body:26", "27", 52), ("body:26", "33", 74), ("body:26", "33", 74), ("body:26", "34", 75), ("body:26", "33", 74), ("body:26AB", "26", 48), ("body:26AB", "2", 1), ("body:26AB", "34", 75), ("body:26AB", "6", 9), ("body:27", "26", 48), ("body:28", "21", 40), ("body:30A", "30", 55), ("body:30AA", "30", 55), ("body:30AA", "30", 55), ("body:30AA", "30", 55), ("body:30AA", "32", 69), ("body:30AB", "30", 55), ("body:30AB", "30", 55), ("body:30AB", "30", 55), ("body:30DDDB", "30", 55), ("body:31", "30", 55), ("body:32A", "30", 55), ("body:32A", "25", 45), ("body:32A", "37", 80), ("body:32A", "38", 90), ("body:32B", "30", 55), ("body:33", "25", 45), ("body:33", "26", 48), ("body:33", "2", 1), ("body:33", "37B", 82), ("body:33", "2", 1), ("body:33", "37B", 82), ("body:33", "2", 1), ("body:33", "3", 2), ("body:33", "40C", 97), ("body:33", "3", 2), ("body:33", "40C", 97), ("body:33", "23", 43), ("body:33", "40C", 97), ("body:33", "40C", 97), ("body:33", "40C", 97), ("body:33", "2", 1), ("body:33", "3", 2), ("body:33", "40D", 98), ("body:33", "40D", 98), ("body:33", "56AB", 130), ("body:33", "34", 75), ("body:33", "34", 75), ("body:34", "11", 240), ("body:34A", "33", 74), ("body:34A", "34", 75), ("body:37A", "11E", 22), ("body:37A", "37", 80), ("body:37A", "38", 90), ("body:37A", "38A", 91), ("body:37A", "38B", 92), ("body:37A", "40", 94), ("body:37A", "2", 1), ("body:37A", "2", 1), ("body:37A", "37A", 81), ("body:37A", "37B", 82), ("body:37B", "37A", 81), ("body:45A", "46", 110), ("body:45B", "10", 16), ("body:45B", "11A", 18), ("body:45B", "11D", 21), ("body:45B", "11E", 22), ("body:45B", "11F", 23), ("body:45B", "21", 40), ("body:45B", "33", 74), ("body:45B", "34", 75), ("body:45B", "66", 146), ("body:45C", "45B", 108), ("body:45C", "45B", 108), ("body:46", "45B", 108), ("body:47AAA", "47", 111), ("body:47AB", "46", 110), ("body:47AB", "47", 111), ("body:48", "45B", 108), ("body:48", "46", 110), ("body:52A", "14", 28), ("body:52A", "14", 28), ("body:56AB", "56B", 131), ("body:56B", "32B", 72), ("body:58B", "58", 134), ("body:59", "14", 28), ("body:59", "23", 43), ("body:63", "62", 142), ("body:67", "10", 16), ("body:67", "10", 16), ("body:67", "66", 146), ("body:67A", "67", 147), ("body:72B", "25", 45), ("body:74", "30", 55), ("body:74", "30", 55), ("body:74A", "30A", 56), ("body:75", "3", 2), ("sch9:1", "6", 9), ("sch12:1", "10", 16), ("sch12:1", "3", 688)]
def instr_797_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-LVII-1962", 49), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-XIX-2017", 113), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:2", "Islamabad Capital Territory (Tax on Services) Ordinance, 2001", 962), ("body:2", "ACT-IV-1969", 150), ("body:2", "ORD-XLIX-2001", 333), ("body:2", "ORD-XLIX-2001", 333), ("body:4", "ACT-IV-1969", 150), ("body:4", "ACT-IV-1969", 150), ("body:5", "ACT-IV-1969", 150), ("body:5", "ACT-IV-1969", 150), ("body:6", "ACT-IV-1969", 150), ("body:6", "ACT-XII-1992", 730), ("body:6", "Finance Act, 1998", 962), ("body:6", "ACT-IV-1969", 150), ("body:7", "ACT-IV-1969", 150), ("body:8", "ACT-IV-1969", 150), ("body:8B", "Companies Ordinance, 1984", 962), ("body:11B", "ORD-XLIX-2001", 333), ("body:11D", "ORD-XLIX-2001", 333), ("body:11D", "ORD-XLIX-2001", 333), ("body:22", "Companies Ordinance, 1984", 962), ("body:23", "ACT-IV-1969", 150), ("body:32A", "ORD-X-1961", 87), ("body:32A", "ACT-XIV-1966", 133), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:37", "ACT-V-1908", 108), ("body:37", "ACT-XLV-1860", 652), ("body:37", "ACT-V-1908", 108), ("body:37A", "ACT-V-1908", 108), ("body:37A", "ACT-V-1898", 109), ("body:37A", "ACT-V-1898", 109), ("body:37B", "ACT-V-1898", 109), ("body:37B", "ACT-V-1898", 109), ("body:37D", "ACT-V-1898", 109), ("body:37E", "ACT-V-1898", 109), ("body:37F", "ACT-V-1898", 109), ("body:37F", "ACT-V-1898", 109), ("body:37F", "ACT-V-1898", 109), ("body:37I", "ACT-V-1898", 109), ("body:37I", "ACT-IX-1908", 431), ("body:40", "ACT-V-1898", 109), ("body:40C", "ACT-IV-1969", 150), ("body:40D", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:46", "ORD-XLIX-2001", 333), ("body:47", "ORD-XLIX-2001", 333), ("body:47A", "ACT-VII-2023", 836), ("body:47A", "ORD-XLIX-2001", 333), ("body:47AAA", "Act or The Limitation Act, 1908", 962), ("body:47AAA", "Finance Act 2026", 962), ("body:47AB", "Tax Laws (Amendment) Act, 2024", 962), ("body:48", "ACT-V-1908", 108), ("body:56", "ACT-V-1908", 108), ("body:56", "ACT-V-1908", 108), ("body:56A", "ORD-XLIX-2001", 333), ("body:56AB", "ORD-VIII-2000", 502), ("body:56AB", "ORD-XVIII-1979", 202), ("body:56B", "ORD-XLIX-2001", 333), ("body:56B", "Freedom of Information Ordinance, 2002", 962), ("body:58", "ACT-XIX-2017", 113), ("body:58A", "ORD-XLIX-2001", 333), ("body:58C", "ACT-XIX-2017", 113), ("body:62", "ACT-IV-1969", 150), ("body:67A", "ACT-III-2015", 800), ("body:71", "Finance Act, 1999", 962), ("body:74A", "Finance Act, 2018", 962), ("body:75", "ACT-IV-1969", 150), ("sch3:37", "ACT-IV-1969", 150), ("sch3:53", "ACT-IV-1969", 150), ("sch3:64", "ACT-IV-1969", 150), ("sch3:71", "ACT-IV-1969", 150), ("sch5:8A", "ACT-XXXV-2022", 277), ("sch6:15", "ACT-IV-1969", 150), ("sch6:31", "ACT-IV-1969", 150), ("sch6:47", "ACT-IV-1969", 150), ("sch6:47", "ACT-IV-1969", 150), ("sch6:57", "ACT-IV-1969", 150), ("sch6:59", "ACT-IV-1969", 150), ("sch6:70", "ACT-IV-1969", 150), ("sch6:100", "ACT-IV-1969", 150), ("sch6:100", "ACT-IV-1969", 150), ("sch6:100", "ACT-IV-1969", 150), ("sch6:100", "ACT-IV-1969", 150), ("sch6:100", "ACT-IV-1969", 150), ("sch6:100C", "ACT-IV-1969", 150), ("sch6:100C", "ACT-IV-1969", 150), ("sch6:109", "ACT-IV-1969", 150), ("sch6:24", "ACT-IV-1969", 150), ("sch6:10", "ACT-IV-1969", 150), ("sch6:8", "ACT-IV-1969", 150), ("sch6:17", "ACT-IV-1969", 150), ("sch6:125", "ACT-IV-1969", 150), ("sch6:133", "ORD-II-1971", 10), ("sch6:133", "ACT-IV-1969", 150), ("sch6:2N", "ACT-IV-1969", 150), ("sch6:2", "ACT-IV-1969", 150), ("sch6:145", "ACT-IV-1969", 150), ("sch6:145", "ACT-IV-1969", 150), ("sch6:145", "ACT-IV-1969", 150), ("sch6:145", "ACT-IV-1969", 150), ("sch6:148", "ACT-IV-1969", 150), ("sch6:148", "ACT-IV-1969", 150), ("sch6:148", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("sch6:148", "ORD-XLIX-2001", 333), ("sch6:152", "Constitution (Twenty-fifth Amendment) Act, 2018", 962), ("sch6:156", "ACT-IV-1969", 150), ("sch6:163", "ACT-IV-1969", 150), ("sch6:165", "ACT-IV-1969", 150), ("sch6:167", "ACT-IV-1969", 150), ("sch6:172", "ACT-IV-1969", 150), ("sch6:173", "ACT-IV-1969", 150), ("sch6:185", "ACT-IV-1969", 150), ("sch6:185", "ACT-IV-1969", 150), ("sch6:146", "ACT-IV-1969", 150), ("sch6:146", "ACT-IV-1969", 150), ("sch6:19", "ACT-IV-1969", 150), ("sch6:2", "ACT-IV-1969", 150), ("sch6:3", "ACT-IV-1969", 150), ("sch6:3", "ACT-IV-1969", 150), ("sch7:12", "ACT-IV-1969", 150), ("sch7:19", "SEZ Act, 2012", 962), ("sch7:11", "ACT-IV-1969", 150), ("sch7:11", "ACT-IV-1969", 150), ("sch7:5", "ACT-IV-1969", 150), ("sch7:5", "ACT-IV-1969", 150), ("sch8:17", "ACT-IV-1969", 150), ("sch8:47", "ACT-IV-1969", 150), ("sch8:53", "ACT-IV-1969", 150), ("sch8:67", "ACT-IV-1969", 150), ("sch8:81", "ACT-XXXI-1976", 191), ("sch8:82", "ACT-IV-1969", 150), ("sch8:90", "ACT-IV-1969", 150), ("sch8:4", "ACT-IV-1969", 150), ("sch11:1", "ORD-XLIX-2001", 333), ("sch11:2", "ORD-XLIX-2001", 333)]
def instr_797_externalRefs_1 : List (String × String × Nat) :=
  [("sch11:4", "Taxpayers the Income Tax Ordinance, 2001", 962), ("sch12:1", "ACT-IV-1969", 150)]
def instr_797_externalRefs : List (String × String × Nat) :=
  instr_797_externalRefs_0 ++ (instr_797_externalRefs_1)
def instr_797_defRefs : List (String × String × Nat) :=
  []
def instr_797 : Instr :=
  { code := "ACT-VII-1990",
    title := "Sales Tax Act, 1990 (Same as on the official website of FBR dated 30-06-2026)",
    year := 1990,
    sections := instr_797_sections,
    defs := instr_797_defs,
    internalRefs := instr_797_internalRefs,
    externalRefs := instr_797_externalRefs,
    defRefs := instr_797_defRefs }
theorem instr_797_internal : internalFaults instr_797 = [] := by decide +kernel
theorem instr_797_omitted : omittedRefFaults instr_797 = [] := by decide +kernel
def instr_797_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Ordinance, 1984"), ("body:2", "Islamabad Capital Territory (Tax on Services) Ordinance, 2001"), ("body:6", "Finance Act, 1998"), ("body:8B", "Companies Ordinance, 1984"), ("body:22", "Companies Ordinance, 1984"), ("body:40D", "the Constitution of the Islamic Republic of Pakistan"), ("body:47AAA", "Act or The Limitation Act, 1908"), ("body:47AAA", "Finance Act 2026"), ("body:47AB", "Tax Laws (Amendment) Act, 2024"), ("body:56B", "Freedom of Information Ordinance, 2002"), ("body:71", "Finance Act, 1999"), ("body:74A", "Finance Act, 2018"), ("sch6:152", "Constitution (Twenty-fifth Amendment) Act, 2018"), ("sch7:19", "SEZ Act, 2012")]
theorem instr_797_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_797_externalRefs_0, []⟩ = instr_797_external_expected_0 := by decide +kernel
def instr_797_external_expected_1 : List (String × String) :=
  [("sch11:4", "Taxpayers the Income Tax Ordinance, 2001")]
theorem instr_797_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_797_externalRefs_1, []⟩ = instr_797_external_expected_1 := by decide +kernel
theorem instr_797_external : externalFaults statuteIndex instr_797 = instr_797_external_expected_0 ++ (instr_797_external_expected_1) :=
  ((splitExternal statuteIndex instr_797 instr_797_externalRefs_0 (instr_797_externalRefs_1) rfl).trans
    (appEq instr_797_external_0 instr_797_external_1))
theorem instr_797_defrefs : defRefFaults instr_797 = [] := by decide +kernel

-- ACT-XXII-1867: Sarais Act, 1867
def instr_798_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := true, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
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
   { ctx := "body", label := "18", omitted := false, subs := [] }]
def instr_798_defs : List String :=
  []
def instr_798_internalRefs : List (String × String × Nat) :=
  [("body:12", "14", 13), ("body:16", "8", 7)]
def instr_798_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 109)]
def instr_798_defRefs : List (String × String × Nat) :=
  []
def instr_798 : Instr :=
  { code := "ACT-XXII-1867",
    title := "Sarais Act, 1867",
    year := 1867,
    sections := instr_798_sections,
    defs := instr_798_defs,
    internalRefs := instr_798_internalRefs,
    externalRefs := instr_798_externalRefs,
    defRefs := instr_798_defRefs }
theorem instr_798_internal : internalFaults instr_798 = [] := by decide +kernel
theorem instr_798_omitted : omittedRefFaults instr_798 = [] := by decide +kernel
theorem instr_798_external : externalFaults statuteIndex instr_798 = [] := by decide +kernel
theorem instr_798_defrefs : defRefFaults instr_798 = [] := by decide +kernel

-- ORD-XII-2000: Secretariat Allowance (Rescission of Orders, etc) Ordinance, 2000
def instr_799_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_799_defs : List String :=
  []
def instr_799_internalRefs : List (String × String × Nat) :=
  []
def instr_799_externalRefs : List (String × String × Nat) :=
  []
def instr_799_defRefs : List (String × String × Nat) :=
  []
def instr_799 : Instr :=
  { code := "ORD-XII-2000",
    title := "Secretariat Allowance (Rescission of Orders, etc) Ordinance, 2000",
    year := 2000,
    sections := instr_799_sections,
    defs := instr_799_defs,
    internalRefs := instr_799_internalRefs,
    externalRefs := instr_799_externalRefs,
    defRefs := instr_799_defRefs }
theorem instr_799_internal : internalFaults instr_799 = [] := by decide +kernel
theorem instr_799_omitted : omittedRefFaults instr_799 = [] := by decide +kernel
theorem instr_799_external : externalFaults statuteIndex instr_799 = [] := by decide +kernel
theorem instr_799_defrefs : defRefFaults instr_799 = [] := by decide +kernel

-- ACT-X-1920: Securities Act, 1920
def instr_800_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Government security", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18A", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := true, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_800_defs : List String :=
  ["Government security", "prescribed"]
def instr_800_internalRefs : List (String × String × Nat) :=
  [("body:12", "13", 12), ("body:13", "12", 11), ("body:14", "11", 10), ("body:14", "12", 11), ("body:16", "12", 11), ("body:16", "15", 14), ("body:17", "11", 10), ("body:17", "13", 12), ("body:17", "15", 14), ("body:17", "13", 12), ("body:18", "10", 9), ("body:18", "12", 11), ("body:18", "13", 12), ("body:18", "15", 14), ("body:21", "10", 9), ("body:21", "12", 11), ("body:21", "13", 12), ("body:21", "15", 14), ("body:24", "10", 9), ("body:24", "10", 9), ("body:24", "11", 10), ("body:24", "12", 11), ("body:24", "13", 12), ("body:24", "15", 14), ("body:24", "19", 19), ("body:24", "21", 21), ("body:24", "12", 11), ("body:24", "22", 22)]
def instr_800_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IX-1872", 122), ("body:4", "Companies Act, 1913", 962), ("body:4", "ACT-II-1912", 105), ("body:5", "ACT-XXVI-1881", 548), ("body:8", "ACT-XXVI-1881", 548), ("body:19", "ACT-XXXIX-1925", 838)]
def instr_800_defRefs : List (String × String × Nat) :=
  []
def instr_800 : Instr :=
  { code := "ACT-X-1920",
    title := "Securities Act, 1920",
    year := 1920,
    sections := instr_800_sections,
    defs := instr_800_defs,
    internalRefs := instr_800_internalRefs,
    externalRefs := instr_800_externalRefs,
    defRefs := instr_800_defRefs }
theorem instr_800_internal : internalFaults instr_800 = [] := by decide +kernel
theorem instr_800_omitted : omittedRefFaults instr_800 = [] := by decide +kernel
theorem instr_800_external : externalFaults statuteIndex instr_800 = [("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_800_defrefs : defRefFaults instr_800 = [] := by decide +kernel

-- ACT-III-2015: Securities Act, 2015
def instr_801_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(a)", "cl:(b)", "scl:(iii)", "ss:(1)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "expl", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "cl:(xl)", "cl:(xli)", "cl:(xlii)", "cl:(c)", "cl:(xliv)", "cl:(xlv)", "cl:(xlvi)", "cl:(xlix)", "cl:(l)", "cl:(li)", "cl:(lii)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(liii)", "cl:(liv)", "cl:(lvi)", "cl:(lvii)", "cl:(lix)", "cl:(lx)", "cl:(lxii)", "cl:(lxv)", "cl:(lxvi)", "def:accredited", "def:auditor", "def:balloter", "def:bank", "def:central depository", "def:clearing facility", "def:clearing house", "def:clearing member", "def:Commission", "def:commissioner", "def:company", "def:control", "def:Court", "def:customer", "def:customer assets", "def:customer money", "def:default proceedings", "def:default regulations", "def:depository receipt", "def:expert", "def:family", "def:futures broker", "def:futures exchange", "def:holding company", "def:licenced person", "def:listed company", "def:listed securities", "def:majority shareholder", "def:margin", "def:market contract", "def:money", "def:offeror", "def:prescribed", "def:private company", "def:prospectus", "def:public company", "def:qualified institutional buyer", "def:quotation and trade reporting system", "def:record", "def:regulated market", "def:regulated person", "def:regulated securities activity", "def:regulations", "def:representative", "def:rules", "def:securities adviser", "def:securities broker", "def:securities exchange", "def:securities manager", "def:securities market", "def:senior management officer", "def:shelf registration", "def:subsidiary", "def:trading in securities", "def:TRE certificate", "def:TRE certificate holder", "def:underwriter"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(c)", "cl:(d)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "def:defaulter", "def:market charge", "def:market collateral"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "ss:(2)", "ss:(3)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "ss:(3)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:CDS element", "def:investor account", "def:investor account holder"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "ss:(6)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "78", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "79", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(4)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "89", omitted := false, subs := [] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "93", omitted := false, subs := [] },
   { ctx := "body", label := "94", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "95", omitted := false, subs := [] },
   { ctx := "body", label := "96", omitted := false, subs := ["ss:(1)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "97", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(c)", "cl:(d)", "prov"] },
   { ctx := "body", label := "102", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "103", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "104", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "105", omitted := false, subs := [] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "108", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "prov", "expl", "scl:(iii)", "scl:(iv)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:acquirer", "def:manager to the offer", "def:offer period", "def:persons acting in concert", "def:public announcement", "def:public offer", "def:relative", "def:voting shares", "def:target company"] },
   { ctx := "body", label := "109", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "expl", "ss:(2)"] },
   { ctx := "body", label := "110", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "expl", "ss:(3)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)"] },
   { ctx := "body", label := "112", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := [] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "117", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "121", omitted := false, subs := [] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "124", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "125", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "127", omitted := false, subs := [] },
   { ctx := "body", label := "128", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "129", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "130", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "132", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "133", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "134", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "135", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "137", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "138", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "139", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "ss:(3)", "cl:(e)"] },
   { ctx := "body", label := "140", omitted := false, subs := [] },
   { ctx := "body", label := "141", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(8)"] },
   { ctx := "body", label := "142", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "143", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "144", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "145", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "148", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "149", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "150", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(d)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "151", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "152", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "153", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "154", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "155", omitted := false, subs := [] },
   { ctx := "body", label := "156", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "157", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "158", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "159", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "160", omitted := false, subs := [] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "165", omitted := false, subs := [] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "167", omitted := false, subs := [] },
   { ctx := "body", label := "168", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(bb)", "cl:(cc)", "cl:(dd)", "cl:(ee)", "cl:(ff)", "cl:(gg)", "cl:(hh)", "scl:(ii)", "cl:(jj)", "cl:(kk)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "170", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "173", omitted := false, subs := [] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(3)"] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "178", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_801_defs : List String :=
  ["accredited", "auditor", "balloter", "bank", "central depository", "clearing facility", "clearing house", "clearing member", "Commission", "commissioner", "company", "control", "Court", "customer", "customer assets", "customer money", "default proceedings", "default regulations", "depository receipt", "expert", "family", "futures broker", "futures exchange", "holding company", "licenced person", "listed company", "listed securities", "majority shareholder", "margin", "market contract", "money", "offeror", "prescribed", "private company", "prospectus", "public company", "qualified institutional buyer", "quotation and trade reporting system", "record", "regulated market", "regulated person", "regulated securities activity", "regulations", "representative", "rules", "securities adviser", "securities broker", "securities exchange", "securities manager", "securities market", "senior management officer", "shelf registration", "subsidiary", "trading in securities", "TRE certificate", "TRE certificate holder", "underwriter", "defaulter", "market charge", "market collateral", "CDS element", "investor account", "investor account holder", "acquirer", "manager to the offer", "offer period", "persons acting in concert", "public announcement", "public offer", "relative", "voting shares", "target company"]
def instr_801_internalRefs : List (String × String × Nat) :=
  [("body:2", "67", 66), ("body:2", "49", 48), ("body:2", "24", 23), ("body:2", "63", 62), ("body:2", "5", 4), ("body:3", "5", 4), ("body:6", "7", 6), ("body:6", "8", 7), ("body:7", "5", 4), ("body:14", "4", 3), ("body:14", "5", 4), ("body:14", "12", 11), ("body:14", "13", 12), ("body:15", "14", 13), ("body:22", "24", 23), ("body:25", "26", 25), ("body:25", "27", 26), ("body:26", "24", 23), ("body:32", "13", 12), ("body:33", "23", 22), ("body:33", "24", 23), ("body:33", "31", 30), ("body:33", "32", 31), ("body:34", "33", 32), ("body:40", "39", 38), ("body:47", "49", 48), ("body:50", "49", 48), ("body:51", "49", 48), ("body:56", "13", 12), ("body:56", "32", 31), ("body:57", "48", 47), ("body:57", "49", 48), ("body:58", "57", 56), ("body:67", "72", 71), ("body:68", "151", 150), ("body:69", "68", 67), ("body:69", "151", 150), ("body:69", "68", 67), ("body:73", "72", 71), ("body:75", "169", 168), ("body:78", "169", 168), ("body:80", "169", 168), ("body:82", "86", 85), ("body:85", "78", 77), ("body:85", "79", 78), ("body:86", "84", 83), ("body:86", "85", 84), ("body:86", "78", 77), ("body:86", "79", 78), ("body:88", "92", 91), ("body:88", "93", 92), ("body:93", "89", 88), ("body:94", "89", 88), ("body:94", "88", 87), ("body:101", "104", 103), ("body:101", "101", 100), ("body:101", "107", 106), ("body:101", "101", 100), ("body:101", "107", 106), ("body:102", "101", 100), ("body:102", "101", 100), ("body:102", "101", 100), ("body:102", "101", 100), ("body:103", "101", 100), ("body:103", "107", 106), ("body:105", "104", 103), ("body:106", "105", 104), ("body:106", "101", 100), ("body:106", "102", 101), ("body:106", "103", 102), ("body:106", "104", 103), ("body:106", "105", 104), ("body:106", "107", 106), ("body:114", "111", 110), ("body:122", "121", 120), ("body:126", "122", 121), ("body:127", "130", 129), ("body:140", "138", 137), ("body:140", "139", 138), ("body:142", "143", 142), ("body:142", "144", 143), ("body:142", "145", 144), ("body:150", "154", 153), ("body:150", "151", 150), ("body:150", "151", 150), ("body:150", "149", 148), ("body:150", "151", 150), ("body:152", "151", 150), ("body:154", "147", 146), ("body:154", "148", 147), ("body:154", "127", 126), ("body:154", "148", 147), ("body:159", "128", 127), ("body:159", "132", 131), ("body:159", "133", 132), ("body:159", "134", 133), ("body:159", "135", 134), ("body:159", "136", 135), ("body:159", "3", 2), ("body:159", "22", 21), ("body:159", "64", 63), ("body:159", "92", 91), ("body:162", "161", 160), ("body:164", "139", 138)]
def instr_801_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-X-1961", 87), ("body:2", "ORD-LVII-1962", 49), ("body:2", "Central Depository Act 1997", 962), ("body:2", "ACT-XLII-1997", 801), ("body:2", "ACT-XLII-1997", 801), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012", 962), ("body:2", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012", 962), ("body:21", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:46", "ACT-XIX-1997", 77), ("body:46", "ACT-XIX-1997", 77), ("body:46", "ACT-XIX-1997", 77), ("body:46", "ACT-XIX-1997", 77), ("body:48", "Companies Ordinance, 1984", 962), ("body:48", "ACT-XIX-1997", 77), ("body:50", "ACT-XIX-1997", 77), ("body:50", "ACT-XIX-1997", 77), ("body:54", "ACT-XIX-1997", 77), ("body:55", "ACT-XIX-1997", 77), ("body:57", "Act or the Central Depositories Act, 1997", 962), ("body:61", "ACT-XIX-1997", 77), ("body:64", "Companies Ordinance, 1984", 962), ("body:83", "Companies Ordinance, 1984", 962), ("body:109", "Companies Ordinance, 1984", 962), ("body:109", "ORD-LII-2000", 721), ("body:119", "Companies Ordinance, 1984", 962), ("body:119", "Companies Ordinance, 1984", 962), ("body:141", "ACT-V-1908", 108), ("body:141", "ACT-XLV-1860", 652), ("body:148", "Companies Ordinance, 1984", 962), ("body:148", "Companies Ordinance, 1984", 962), ("body:161", "ACT-XLII-1997", 801), ("body:162", "ACT-XLII-1997", 801), ("body:162", "ACT-V-1908", 108), ("body:162", "ACT-V-1908", 108), ("body:163", "ACT-V-1898", 109), ("body:164", "ACT-V-1898", 109), ("body:164", "ACT-V-1898", 109), ("body:164", "ACT-V-1898", 109), ("body:168", "ACT-IX-1872", 122), ("body:168", "ACT-XXVI-1881", 548), ("body:168", "ACT-IV-1882", 875), ("body:168", "Companies Ordinance, 1984", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "ORD-CIII-2002", 433), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962)]
def instr_801_externalRefs_1 : List (String × String × Nat) :=
  [("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "ORD-CIII-2002", 433)]
def instr_801_externalRefs : List (String × String × Nat) :=
  instr_801_externalRefs_0 ++ (instr_801_externalRefs_1)
def instr_801_defRefs : List (String × String × Nat) :=
  [("body:2", "company", 10)]
def instr_801 : Instr :=
  { code := "ACT-III-2015",
    title := "Securities Act, 2015",
    year := 2015,
    sections := instr_801_sections,
    defs := instr_801_defs,
    internalRefs := instr_801_internalRefs,
    externalRefs := instr_801_externalRefs,
    defRefs := instr_801_defRefs }
theorem instr_801_internal : internalFaults instr_801 = [] := by decide +kernel
theorem instr_801_omitted : omittedRefFaults instr_801 = [] := by decide +kernel
def instr_801_external_expected_0 : List (String × String) :=
  [("body:2", "Central Depository Act 1997"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012"), ("body:2", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012"), ("body:21", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:48", "Companies Ordinance, 1984"), ("body:57", "Act or the Central Depositories Act, 1997"), ("body:64", "Companies Ordinance, 1984"), ("body:83", "Companies Ordinance, 1984"), ("body:109", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:148", "Companies Ordinance, 1984"), ("body:148", "Companies Ordinance, 1984"), ("body:168", "Companies Ordinance, 1984"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969")]
theorem instr_801_external_0 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_801_externalRefs_0, []⟩ = instr_801_external_expected_0 := by decide +kernel
def instr_801_external_expected_1 : List (String × String) :=
  [("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969")]
theorem instr_801_external_1 : externalFaults statuteIndex ⟨"", "", 0, [], [], [], instr_801_externalRefs_1, []⟩ = instr_801_external_expected_1 := by decide +kernel
theorem instr_801_external : externalFaults statuteIndex instr_801 = instr_801_external_expected_0 ++ (instr_801_external_expected_1) :=
  ((splitExternal statuteIndex instr_801 instr_801_externalRefs_0 (instr_801_externalRefs_1) rfl).trans
    (appEq instr_801_external_0 instr_801_external_1))
theorem instr_801_defrefs : defRefFaults instr_801 = [] := by decide +kernel

-- ACT-XLII-1997: Securities and Exchange Commission of Pakistan Act, 1997
def instr_802_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(ia)", "cl:(j)", "scl:(ii)", "cl:(ja)", "cl:(k)", "cl:(ka)", "cl:(kb)", "cl:(l)", "cl:(la)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(pa)", "cl:(pb)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "ss:(2)", "def:appointed day", "def:administered legislation", "def:Authority", "def:Board", "def:Chairman", "def:civil servant", "def:clearing house", "def:Commission", "def:Commissioner", "def:committee", "def:Court", "def:dealing in securities", "def:document", "def:employee'", "def:financial services", "def:financial services market", "def:Fund", "def:Law of insurance", "def:Member", "def:NBFI", "def:Ordinance", "def:private sector person", "def:regulated activity", "def:regulated person", "def:regulations", "def:rules", "def:Schedule", "def:self regulatory organization", "def:specified", "def:subordinate legislation", "def:systemic risk"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "11A", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "scl:(iv)", "cl:(b)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "ss:(9)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(10)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(fb)", "cl:(fc)", "cl:(g)", "cl:(h)", "cl:(ha)", "scl:(i)", "cl:(ia)", "cl:(j)", "cl:(ja)", "cl:(jb)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "ss:(5)", "ss:(6)", "cl:(ba)", "cl:(fd)", "cl:(fe)", "ss:(7)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(db)", "cl:(e)", "cl:(f)", "ss:(5)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "28A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "ss:(3)", "cl:(e)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(1A)", "cl:(c)", "cl:(d)", "ss:(1B)", "ss:(1C)", "ss:(1D)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "31A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "32A", omitted := false, subs := [] },
   { ctx := "body", label := "32B", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "cl:(d)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36B", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "36C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "expl"] },
   { ctx := "body", label := "36D", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "cl:(f)", "ss:(5)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "36E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "36F", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "36G", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "36H", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "cl:(j)", "cl:(k)", "def:auditor", "def:audit firm", "def:AOB", "def:employee", "def:fund", "def:Institute", "def:member AOB", "def:nominating committee", "def:public interest company", "def:QAB", "def:registered audit firm", "def:specified"] },
   { ctx := "body", label := "36I", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36J", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(9)"] },
   { ctx := "body", label := "36K", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "36L", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36M", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "36N", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "36O", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36P", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "36Q", omitted := false, subs := [] },
   { ctx := "body", label := "36R", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36S", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36T", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "36U", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36V", omitted := false, subs := [] },
   { ctx := "body", label := "36W", omitted := false, subs := [] },
   { ctx := "body", label := "36X", omitted := false, subs := [] },
   { ctx := "body", label := "36Y", omitted := false, subs := [] },
   { ctx := "body", label := "36Z", omitted := false, subs := [] },
   { ctx := "body", label := "36AA", omitted := false, subs := [] },
   { ctx := "body", label := "36BB", omitted := false, subs := [] },
   { ctx := "body", label := "36CC", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "38A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "40A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40AA", omitted := false, subs := [] },
   { ctx := "body", label := "40B", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "41A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "41B", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "42C", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "42E", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ea)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "43A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] },
   { ctx := "sch1", label := "7", omitted := false, subs := [] },
   { ctx := "sch1", label := "8", omitted := false, subs := [] },
   { ctx := "sch1", label := "9", omitted := false, subs := [] }]
def instr_802_defs : List String :=
  ["appointed day", "administered legislation", "Authority", "Board", "Chairman", "civil servant", "clearing house", "Commission", "Commissioner", "committee", "Court", "dealing in securities", "document", "employee'", "financial services", "financial services market", "Fund", "Law of insurance", "Member", "NBFI", "Ordinance", "private sector person", "regulated activity", "regulated person", "regulations", "rules", "Schedule", "self regulatory organization", "specified", "subordinate legislation", "systemic risk", "auditor", "audit firm", "AOB", "employee", "fund", "Institute", "member AOB", "nominating committee", "public interest company", "QAB", "registered audit firm"]
def instr_802_internalRefs : List (String × String × Nat) :=
  [("body:1", "43", 88), ("body:1", "43", 88), ("body:2", "43", 88), ("body:2", "12", 13), ("body:2", "3", 2), ("body:2", "23", 24), ("body:16", "25", 26), ("body:18", "12", 13), ("body:19", "18", 19), ("body:19", "18", 19), ("body:20", "10", 10), ("body:21", "24", 25), ("body:31", "30", 32), ("body:32", "29", 31), ("body:32B", "34", 39), ("body:34", "32B", 37), ("body:36", "35", 40), ("body:36A", "36B", 43), ("body:36A", "28A", 30), ("body:36A", "29", 31), ("body:36B", "36A", 42), ("body:36G", "40B", 78), ("body:36H", "36", 41), ("body:36H", "36Z", 67), ("body:36K", "36T", 61), ("body:36K", "36T", 61), ("body:36N", "36Q", 58), ("body:36T", "36W", 64), ("body:38", "32", 35), ("body:40", "20", 21), ("body:40A", "39", 74), ("body:40A", "40", 75), ("body:42B", "34", 39), ("body:42B", "33", 38), ("body:42B", "34", 39)]
def instr_802_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-LXXI-1973", 102), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "ORD-LVII-1962", 49), ("body:2", "Companies Ordinance, 1984", 962), ("body:20", "Securities and Exchange Ordinance, 1969", 962), ("body:20", "ORD-XXXI-1980", 473), ("body:22", "ACT-X-1897", 287), ("body:23", "Securities and Exchange Ordinance, 1969", 962), ("body:23", "ORD-XXXI-1980", 473), ("body:27", "ACT-II-1882", 882), ("body:30", "ACT-V-1908", 108), ("body:30", "PO-X-1984", 755), ("body:30", "ACT-XLV-1860", 652), ("body:31A", "ORD-LVII-1962", 49), ("body:36H", "ORD-X-1961", 87), ("body:36H", "ACT-IX-1932", 674), ("body:36H", "ORD-X-1961", 87), ("body:36U", "ACT-V-1908", 108), ("body:37", "ACT-V-1898", 109), ("body:38", "ACT-V-1898", 109), ("body:38", "ACT-V-1898", 109), ("body:38", "ACT-V-1898", 109), ("body:41B", "ORD-XVIII-1999", 484), ("body:41B", "ACT-VIII-1975", 251), ("body:42", "ACT-XLV-1860", 652), ("body:42B", "ACT-V-1908", 108), ("body:42B", "ACT-V-1908", 108), ("body:42C", "ACT-V-1898", 109), ("body:42C", "PO-X-1984", 755), ("body:42D", "ORD-LVII-1962", 49), ("body:42D", "PO-X-1984", 755), ("sch1:1", "ACT-IV-1939", 476), ("sch1:2", "Securities and Exchange Ordinance, 1969", 962), ("sch1:3", "ACT-X-1974", 111), ("sch1:4", "ORD-XXXI-1980", 473), ("sch1:5", "Companies Ordinance, 1984", 962), ("sch1:6", "ACT-XIX-1997", 77), ("sch1:7", "Insurance Ordinance, 2000", 962), ("sch1:8", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012", 962), ("sch1:9", "ACT-III-2015", 800)]
def instr_802_defRefs : List (String × String × Nat) :=
  []
def instr_802 : Instr :=
  { code := "ACT-XLII-1997",
    title := "Securities and Exchange Commission of Pakistan Act, 1997",
    year := 1997,
    sections := instr_802_sections,
    defs := instr_802_defs,
    internalRefs := instr_802_internalRefs,
    externalRefs := instr_802_externalRefs,
    defRefs := instr_802_defRefs }
theorem instr_802_internal : internalFaults instr_802 = [] := by decide +kernel
theorem instr_802_omitted : omittedRefFaults instr_802 = [] := by decide +kernel
theorem instr_802_external : externalFaults statuteIndex instr_802 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Insurance Ordinance, 2000"), ("body:2", "Companies Ordinance, 1984"), ("body:20", "Securities and Exchange Ordinance, 1969"), ("body:23", "Securities and Exchange Ordinance, 1969"), ("sch1:2", "Securities and Exchange Ordinance, 1969"), ("sch1:5", "Companies Ordinance, 1984"), ("sch1:7", "Insurance Ordinance, 2000"), ("sch1:8", "Stock Exchanges (Corporatization, Demutualization and Integration) Act, 2012")] := by decide +kernel
theorem instr_802_defrefs : defRefFaults instr_802 = [] := by decide +kernel

-- ACT-XXXV-1952: Security of Pakistan Act, 1952
def instr_803_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Board", "def:Code", "def:document", "def:press"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(9)", "expl"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "3B", omitted := false, subs := [] },
   { ctx := "body", label := "3C", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := true, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)"] },
   { ctx := "body", label := "11B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "11C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := true, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] }]
def instr_803_defs : List String :=
  ["Board", "Code", "document", "press"]
def instr_803_internalRefs : List (String × String × Nat) :=
  [("body:3", "6A", 9), ("body:3", "6A", 9), ("body:4", "3", 2), ("body:6", "3", 2), ("body:6", "10", 13), ("body:6", "11", 14), ("body:6", "11A", 15), ("body:6", "3", 2), ("body:6A", "3", 2), ("body:6A", "3", 2), ("body:11A", "11B", 16), ("body:11B", "11A", 15), ("body:11C", "11A", 15), ("body:11C", "11A", 15), ("body:11C", "11A", 15), ("body:11C", "11A", 15), ("body:11C", "11B", 16), ("body:11C", "11A", 15), ("body:13", "11", 14), ("body:13", "12", 18), ("body:17", "3", 2), ("body:17", "3", 2), ("body:17", "4", 6), ("body:17", "13", 19)]
def instr_803_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-V-1898", 109), ("body:3B", "ACT-V-1898", 109), ("body:10", "Political Parties Act, 1962", 962), ("body:11A", "Pakistan (Amendment) Ordinance, 1961", 962), ("body:11B", "Companies Act, 1913", 962), ("body:11C", "Companies Act, 1913", 962), ("body:14", "ACT-XLV-1860", 652)]
def instr_803_defRefs : List (String × String × Nat) :=
  []
def instr_803 : Instr :=
  { code := "ACT-XXXV-1952",
    title := "Security of Pakistan Act, 1952",
    year := 1952,
    sections := instr_803_sections,
    defs := instr_803_defs,
    internalRefs := instr_803_internalRefs,
    externalRefs := instr_803_externalRefs,
    defRefs := instr_803_defRefs }
theorem instr_803_internal : internalFaults instr_803 = [] := by decide +kernel
theorem instr_803_omitted : omittedRefFaults instr_803 = [] := by decide +kernel
theorem instr_803_external : externalFaults statuteIndex instr_803 = [("body:2", "the Constitution"), ("body:10", "Political Parties Act, 1962"), ("body:11A", "Pakistan (Amendment) Ordinance, 1961"), ("body:11B", "Companies Act, 1913"), ("body:11C", "Companies Act, 1913")] := by decide +kernel
theorem instr_803_defrefs : defRefFaults instr_803 = [] := by decide +kernel

-- ACT-XXIX-1976: Seed Act, 1976
def instr_804_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "cl:(iia)", "scl:(iii)", "cl:(iiia)", "scl:(iv)", "cl:(iva)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xa)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxa)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "def:accredited laboratory", "def:approved seed", "def:Authority", "def:basic seed", "def:Board", "def:certified seed", "def:Chairperson", "def:enlisted variety", "def:Fund", "def:genetically modified variety", "def:horticulture nursery", "def:hybrid", "def:Member", "def:misbranded seed", "def:notified variety or species", "def:person", "def:postcontrol", "def:pre-basic seed", "def:prescribed", "def:President", "def:Provincial Seed Council", "def:registered grower", "def:registered variety", "def:regulations", "def:released variety", "def:rules", "def:seed", "def:Seed Analyst", "def:seed business", "def:Seed Certification Officer", "def:seed dealer", "def:Seed Inspector", "def:seed processing", "def:species", "def:terminator technology", "def:truthfully labeled seed", "def:variety", "def:variety evaluation committee"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "3B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3C", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "3D", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3E", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "ss:(2)", "prov"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "scl:(ii)", "scl:(iii)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "7", omitted := true, subs := [] },
   { ctx := "body", label := "8", omitted := true, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "22B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22C", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "22D", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "22E", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22F", omitted := false, subs := [] },
   { ctx := "body", label := "22G", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "22H", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "22I", omitted := true, subs := [] },
   { ctx := "body", label := "22J", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "24A", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "24C", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "28A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] }]
def instr_804_defs : List String :=
  ["accredited laboratory", "approved seed", "Authority", "basic seed", "Board", "certified seed", "Chairperson", "enlisted variety", "Fund", "genetically modified variety", "horticulture nursery", "hybrid", "Member", "misbranded seed", "notified variety or species", "person", "postcontrol", "pre-basic seed", "prescribed", "President", "Provincial Seed Council", "registered grower", "registered variety", "regulations", "released variety", "rules", "seed", "Seed Analyst", "seed business", "Seed Certification Officer", "seed dealer", "Seed Inspector", "seed processing", "species", "terminator technology", "truthfully labeled seed", "variety", "variety evaluation committee"]
def instr_804_internalRefs : List (String × String × Nat) :=
  [("body:2", "22A", 28), ("body:2", "5", 10), ("body:2", "10", 15), ("body:2", "9", 14), ("body:2", "22A", 28), ("body:2", "17", 22), ("body:2", "18", 23), ("body:2", "19", 24), ("body:11", "10", 15), ("body:15", "13", 18), ("body:16", "15", 20), ("body:21", "20", 25), ("body:21", "10", 15), ("body:21", "20", 25), ("body:22", "21", 26), ("body:22A", "22E", 32), ("body:22E", "22B", 29), ("body:22E", "22C", 30), ("body:22E", "22D", 31), ("body:24C", "24A", 40), ("body:29", "13", 18), ("body:29", "13", 18), ("body:29", "16", 21), ("body:29", "22", 27)]
def instr_804_externalRefs : List (String × String × Nat) :=
  [("body:3E", "the Constitution", 962), ("body:4", "ACT-LXXI-1973", 102), ("body:20", "ACT-V-1898", 109), ("body:25", "ACT-V-1898", 109), ("body:26", "Evidence Act, 1872", 962), ("body:31", "Seed (Amendment) Ordinance, 2024", 962), ("body:31", "Seed (Amendment) Act, 2024", 962)]
def instr_804_defRefs : List (String × String × Nat) :=
  []
def instr_804 : Instr :=
  { code := "ACT-XXIX-1976",
    title := "Seed Act, 1976",
    year := 1976,
    sections := instr_804_sections,
    defs := instr_804_defs,
    internalRefs := instr_804_internalRefs,
    externalRefs := instr_804_externalRefs,
    defRefs := instr_804_defRefs }
theorem instr_804_internal : internalFaults instr_804 = [] := by decide +kernel
theorem instr_804_omitted : omittedRefFaults instr_804 = [] := by decide +kernel
theorem instr_804_external : externalFaults statuteIndex instr_804 = [("body:3E", "the Constitution"), ("body:26", "Evidence Act, 1872"), ("body:31", "Seed (Amendment) Ordinance, 2024"), ("body:31", "Seed (Amendment) Act, 2024")] := by decide +kernel
theorem instr_804_defrefs : defRefFaults instr_804 = [] := by decide +kernel

-- ACT-XXII-2017: Senate Secretariat Services Act, 2017
def instr_805_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:BPS", "def:competent authority", "def:Chairman", "def:Constitution", "def:employee", "def:Finance Committee", "def:general parliamentary group", "def:Government", "def:initial appointment", "def:other categories", "def:pay and allowances", "def:post", "def:prescribed", "def:rules", "def:Secretariat", "def:Secretary", "def:specialized parliamentary group", "def:standing orders"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(c)", "ss:(1A)", "ss:(1B)", "prov", "ss:(1C)", "ss:(1D)", "ss:(1E)", "ss:(1F)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(l)", "ss:(2)"] }]
def instr_805_defs : List String :=
  ["BPS", "competent authority", "Chairman", "Constitution", "employee", "Finance Committee", "general parliamentary group", "Government", "initial appointment", "other categories", "pay and allowances", "post", "prescribed", "rules", "Secretariat", "Secretary", "specialized parliamentary group", "standing orders"]
def instr_805_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3)]
def instr_805_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:19", "ACT-LXX-1973", 805)]
def instr_805_defRefs : List (String × String × Nat) :=
  []
def instr_805 : Instr :=
  { code := "ACT-XXII-2017",
    title := "Senate Secretariat Services Act, 2017",
    year := 2017,
    sections := instr_805_sections,
    defs := instr_805_defs,
    internalRefs := instr_805_internalRefs,
    externalRefs := instr_805_externalRefs,
    defRefs := instr_805_defRefs }
theorem instr_805_internal : internalFaults instr_805 = [] := by decide +kernel
theorem instr_805_omitted : omittedRefFaults instr_805 = [] := by decide +kernel
theorem instr_805_external : externalFaults statuteIndex instr_805 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_805_defrefs : defRefFaults instr_805 = [] := by decide +kernel

-- ACT-LXX-1973: Service Tribunals Act, 1973
def instr_806_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:civil servant", "def:Tribunal"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "expl"] },
   { ctx := "body", label := "4A", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_806_defs : List String :=
  ["civil servant", "Tribunal"]
def instr_806_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:4", "3", 2)]
def instr_806_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 102), ("body:4", "ACT-LXXI-1973", 102), ("body:5", "ACT-V-1908", 108), ("body:7", "ACT-IX-1908", 431), ("body:8", "Repeal Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_806_defRefs : List (String × String × Nat) :=
  []
def instr_806 : Instr :=
  { code := "ACT-LXX-1973",
    title := "Service Tribunals Act, 1973",
    year := 1973,
    sections := instr_806_sections,
    defs := instr_806_defs,
    internalRefs := instr_806_internalRefs,
    externalRefs := instr_806_externalRefs,
    defRefs := instr_806_defRefs }
theorem instr_806_internal : internalFaults instr_806 = [] := by decide +kernel
theorem instr_806_omitted : omittedRefFaults instr_806 = [] := by decide +kernel
theorem instr_806_external : externalFaults statuteIndex instr_806 = [("body:8", "Repeal Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_806_defrefs : defRefFaults instr_806 = [] := by decide +kernel

-- ACT-VI-1972: Settlement Commissioners (Validation of Orders) Act, 1972
def instr_807_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_807_defs : List String :=
  []
def instr_807_internalRefs : List (String × String × Nat) :=
  []
def instr_807_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962)]
def instr_807_defRefs : List (String × String × Nat) :=
  []
def instr_807 : Instr :=
  { code := "ACT-VI-1972",
    title := "Settlement Commissioners (Validation of Orders) Act, 1972",
    year := 1972,
    sections := instr_807_sections,
    defs := instr_807_defs,
    internalRefs := instr_807_internalRefs,
    externalRefs := instr_807_externalRefs,
    defRefs := instr_807_defRefs }
theorem instr_807_internal : internalFaults instr_807 = [] := by decide +kernel
theorem instr_807_omitted : omittedRefFaults instr_807 = [] := by decide +kernel
theorem instr_807_external : externalFaults statuteIndex instr_807 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958")] := by decide +kernel
theorem instr_807_defrefs : defRefFaults instr_807 = [] := by decide +kernel

-- ACT-XV-2013: Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013
def instr_808_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(va)", "cl:(w)", "def:Academic Council", "def:Authority", "def:Chairman", "def:Chancellor", "def:Dean", "def:Director", "def:Faculty", "def:FMDC", "def:Government", "def:hospital", "def:prescribed", "def:Pro-Vice Chancellor", "def:registered graduate", "def:regulations", "def:constituent college or institution", "def:affiliated college", "def:college", "def:rules", "def:Schedule", "def:Senate", "def:Syndicate", "def:Teacher", "def:Teaching department", "def:University", "def:Vice Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(3B)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["prov"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "sch1", label := "10", omitted := false, subs := [] },
   { ctx := "sch1", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "sch1", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] }]
def instr_808_defs : List String :=
  ["Academic Council", "Authority", "Chairman", "Chancellor", "Dean", "Director", "Faculty", "FMDC", "Government", "hospital", "prescribed", "Pro-Vice Chancellor", "registered graduate", "regulations", "constituent college or institution", "affiliated college", "college", "rules", "Schedule", "Senate", "Syndicate", "Teacher", "Teaching department", "University", "Vice Chancellor"]
def instr_808_internalRefs : List (String × String × Nat) :=
  [("body:2", "26", 25), ("body:2", "20", 19), ("body:2", "9", 8), ("body:2", "14", 13), ("body:2", "31", 30), ("body:2", "30", 29), ("body:2", "21", 20), ("body:2", "24", 23), ("body:2", "3", 2), ("body:2", "12", 11), ("body:13", "22", 21), ("body:13", "24", 23), ("body:19", "34", 33), ("body:22", "30", 29), ("body:25", "30", 29), ("body:31", "7", 6)]
def instr_808_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 102), ("body:5", "Islamabad (Amendment) Act, 2018", 962), ("body:19", "ACT-LXXI-1973", 102), ("body:19", "ACT-LXXI-1973", 102), ("body:19", "Islamabad (Amendment) Act, 2018", 962), ("body:19", "ACT-LXXI-1973", 102), ("body:19", "ACT-LXXI-1973", 102), ("body:19", "ACT-LXXI-1973", 102), ("body:19", "ACT-LXXI-1973", 102), ("body:25", "ACT-II-1882", 882), ("body:34", "Islamabad (Amendment) Act, 2018", 962), ("body:37", "ACT-XIX-1925", 734)]
def instr_808_defRefs : List (String × String × Nat) :=
  []
def instr_808 : Instr :=
  { code := "ACT-XV-2013",
    title := "Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013",
    year := 2013,
    sections := instr_808_sections,
    defs := instr_808_defs,
    internalRefs := instr_808_internalRefs,
    externalRefs := instr_808_externalRefs,
    defRefs := instr_808_defRefs }
theorem instr_808_internal : internalFaults instr_808 = [] := by decide +kernel
theorem instr_808_omitted : omittedRefFaults instr_808 = [] := by decide +kernel
theorem instr_808_external : externalFaults statuteIndex instr_808 = [("body:5", "Islamabad (Amendment) Act, 2018"), ("body:19", "Islamabad (Amendment) Act, 2018"), ("body:34", "Islamabad (Amendment) Act, 2018")] := by decide +kernel
theorem instr_808_defrefs : defRefFaults instr_808 = [] := by decide +kernel

-- ACT-VII-2012: Shifa Tameer-e-Millat University Act, 2012
def instr_809_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:College", "def:Commission", "def:constituent college", "def:Dean", "def:department", "def:Director", "def:Faculty", "def:Government", "def:prescribed", "def:Principal", "def:Representation Committees", "def:Search Committee", "def:Senate", "def:rules", "def:Syndicate", "def:University teachers", "def:University", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] }]
def instr_809_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "prescribed", "Principal", "Representation Committees", "Search Committee", "Senate", "rules", "Syndicate", "University teachers", "University", "Vice-Chancellor"]
def instr_809_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "23", 22), ("body:2", "8", 7), ("body:2", "11", 10), ("body:3", "15", 14), ("body:8", "17", 16), ("body:16", "23", 22), ("body:17", "26", 25), ("body:17", "27", 26), ("body:19", "23", 22), ("body:21", "23", 22), ("body:23", "16", 15), ("body:23", "19", 18), ("body:23", "21", 20), ("body:26", "6", 5), ("body:38", "25", 24), ("body:38", "26", 25)]
def instr_809_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:20", "ACT-II-1882", 882)]
def instr_809_defRefs : List (String × String × Nat) :=
  []
def instr_809 : Instr :=
  { code := "ACT-VII-2012",
    title := "Shifa Tameer-e-Millat University Act, 2012",
    year := 2012,
    sections := instr_809_sections,
    defs := instr_809_defs,
    internalRefs := instr_809_internalRefs,
    externalRefs := instr_809_externalRefs,
    defRefs := instr_809_defRefs }
theorem instr_809_internal : internalFaults instr_809 = [] := by decide +kernel
theorem instr_809_omitted : omittedRefFaults instr_809 = [] := by decide +kernel
theorem instr_809_external : externalFaults statuteIndex instr_809 = [] := by decide +kernel
theorem instr_809_defrefs : defRefFaults instr_809 = [] := by decide +kernel

-- ACT-XXI-1973: Short Titles Act, 1973
def instr_810_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "30", omitted := false, subs := [] }]
def instr_810_defs : List String :=
  []
def instr_810_internalRefs : List (String × String × Nat) :=
  []
def instr_810_externalRefs : List (String × String × Nat) :=
  [("sch1:1", "Rawalpindi (Requisition of Property) Regulation, 1959", 962), ("sch1:2", "Pakistan Capital Regulation, 1960", 962), ("sch1:4", "West Pakistan Border Area Regulation, 1959", 962), ("sch1:5", "Income Tax (Correction of Returns and False Returns a n d F a l s e Declaration) Regulation, 1969", 962), ("sch1:6", "Property Regulation, 1969", 962), ("sch1:7", "Removal from Service (Special Provisions) Regulation, 1969", 962), ("sch1:11", "(High Denominations) Regulation, 1971", 962), ("sch1:12", "(Improvement of Management) Regulation, 1971", 962), ("sch1:14", "Peshawar Areas (Settlement of Disputes) District and the Tribal Areas of Regulation, 1971", 962), ("sch1:15", "Convention Muslim League League (Convention) and Awami and Awami League (Scrutiny of League. Funds) Regulation, 1971", 962), ("sch1:16", "Foreign Exchange Repatriation Regulation, 1972", 962), ("sch1:17", "Foreign Assets (Declaration) Regulation, 1972", 962), ("sch1:18", "Removal from Service (Special 114 The Removal from Civil Service Provisions) Regulation, 1972", 962), ("sch1:18", "(Special Provisions) Regulation, 1972", 962), ("sch1:19", "Land Reforms Regulation, 1972", 962), ("sch1:20", "Removal from Service (Review Petition) Regulation, 1972", 962), ("sch1:22", "Colleges (Taking Over) Regulation, 1972", 962), ("sch1:23", "Enemy Property (Revocation of Property Regulation, 1972. Sales) Regulation, 1972", 962), ("sch1:23", "Property Regulation, 1972", 962), ("sch1:27", "Reforms Order, 1972", 962), ("sch1:28", "National Press Trust the National Press Trust of (Suspension of Board of Trustees Pakistan. and Directors) Regulation, 1972", 962), ("sch1:29", "West Pakistan Co-operative Societies and Co-operative Banks (Repayment of Loans) Ordinance, 1966", 962), ("sch1:30", "ACT-VII-1925", 811)]
def instr_810_defRefs : List (String × String × Nat) :=
  []
def instr_810 : Instr :=
  { code := "ACT-XXI-1973",
    title := "Short Titles Act, 1973",
    year := 1973,
    sections := instr_810_sections,
    defs := instr_810_defs,
    internalRefs := instr_810_internalRefs,
    externalRefs := instr_810_externalRefs,
    defRefs := instr_810_defRefs }
theorem instr_810_internal : internalFaults instr_810 = [] := by decide +kernel
theorem instr_810_omitted : omittedRefFaults instr_810 = [] := by decide +kernel
theorem instr_810_external : externalFaults statuteIndex instr_810 = [("sch1:1", "Rawalpindi (Requisition of Property) Regulation, 1959"), ("sch1:2", "Pakistan Capital Regulation, 1960"), ("sch1:4", "West Pakistan Border Area Regulation, 1959"), ("sch1:5", "Income Tax (Correction of Returns and False Returns a n d F a l s e Declaration) Regulation, 1969"), ("sch1:6", "Property Regulation, 1969"), ("sch1:7", "Removal from Service (Special Provisions) Regulation, 1969"), ("sch1:11", "(High Denominations) Regulation, 1971"), ("sch1:12", "(Improvement of Management) Regulation, 1971"), ("sch1:14", "Peshawar Areas (Settlement of Disputes) District and the Tribal Areas of Regulation, 1971"), ("sch1:15", "Convention Muslim League League (Convention) and Awami and Awami League (Scrutiny of League. Funds) Regulation, 1971"), ("sch1:16", "Foreign Exchange Repatriation Regulation, 1972"), ("sch1:17", "Foreign Assets (Declaration) Regulation, 1972"), ("sch1:18", "Removal from Service (Special 114 The Removal from Civil Service Provisions) Regulation, 1972"), ("sch1:18", "(Special Provisions) Regulation, 1972"), ("sch1:19", "Land Reforms Regulation, 1972"), ("sch1:20", "Removal from Service (Review Petition) Regulation, 1972"), ("sch1:22", "Colleges (Taking Over) Regulation, 1972"), ("sch1:23", "Enemy Property (Revocation of Property Regulation, 1972. Sales) Regulation, 1972"), ("sch1:23", "Property Regulation, 1972"), ("sch1:27", "Reforms Order, 1972"), ("sch1:28", "National Press Trust the National Press Trust of (Suspension of Board of Trustees Pakistan. and Directors) Regulation, 1972"), ("sch1:29", "West Pakistan Co-operative Societies and Co-operative Banks (Repayment of Loans) Ordinance, 1966")] := by decide +kernel
theorem instr_810_defrefs : defRefFaults instr_810 = [] := by decide +kernel

-- ACT-XXIV-1925: Sikh Gurdwaras (Supplementary) Act, 1925
def instr_811_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] }]
def instr_811_defs : List String :=
  []
def instr_811_internalRefs : List (String × String × Nat) :=
  []
def instr_811_externalRefs : List (String × String × Nat) :=
  [("body:1", "Sikh Gurdwaras Act, 1925", 962), ("body:2", "Sikh Gurdwaras Act, 1925", 962)]
def instr_811_defRefs : List (String × String × Nat) :=
  []
def instr_811 : Instr :=
  { code := "ACT-XXIV-1925",
    title := "Sikh Gurdwaras (Supplementary) Act, 1925",
    year := 1925,
    sections := instr_811_sections,
    defs := instr_811_defs,
    internalRefs := instr_811_internalRefs,
    externalRefs := instr_811_externalRefs,
    defRefs := instr_811_defRefs }
theorem instr_811_internal : internalFaults instr_811 = [] := by decide +kernel
theorem instr_811_omitted : omittedRefFaults instr_811 = [] := by decide +kernel
theorem instr_811_external : externalFaults statuteIndex instr_811 = [("body:1", "Sikh Gurdwaras Act, 1925"), ("body:2", "Sikh Gurdwaras Act, 1925")] := by decide +kernel
theorem instr_811_defrefs : defRefFaults instr_811 = [] := by decide +kernel

-- ACT-VII-1925: Sind Co-operative Societies Act, 1925
def instr_812_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(ba)", "cl:(bb)", "cl:(bbb)", "cl:(c)", "cl:(d)", "cl:(da)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "def:beneficial owner", "def:by-laws", "def:Committee", "def:competent authority", "def:Financing Bank", "def:loan", "def:Member", "def:Officer", "def:prescribed", "def:Society", "def:Registrar", "def:Rules", "def:Resource society", "def:Producers' society", "def:Consumers' society", "def:Housing society", "def:General society"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "4A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov", "ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "17A", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18A", omitted := false, subs := ["cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20B", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "21A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "33A", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "44A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44B", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "expl"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "49A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "prov"] },
   { ctx := "body", label := "50A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov"] },
   { ctx := "body", label := "54A", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "prov", "scl:(iii)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := [] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "59A", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "59B", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:Collector", "def:defaulter"] },
   { ctx := "body", label := "59C", omitted := false, subs := [] },
   { ctx := "body", label := "59D", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "59E", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "59F", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "59G", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "59H", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "59I", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "59J", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "59K", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "59L", omitted := false, subs := [] },
   { ctx := "body", label := "59M", omitted := false, subs := [] },
   { ctx := "body", label := "59N", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "59O", omitted := false, subs := [] },
   { ctx := "body", label := "59P", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "59Q", omitted := false, subs := [] },
   { ctx := "body", label := "59R", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "59S", omitted := false, subs := [] },
   { ctx := "body", label := "59T", omitted := false, subs := [] },
   { ctx := "body", label := "59U", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "61A", omitted := false, subs := ["cl:(e)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "64A", omitted := false, subs := [] },
   { ctx := "body", label := "64AA", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "65B", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := [] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(ga)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(bb)", "cl:(cc)", "cl:(ccb)", "cl:(ccc)", "cl:(dd)", "cl:(ee)", "cl:(ff)", "cl:(gg)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "72", omitted := true, subs := [] },
   { ctx := "body", label := "72A", omitted := false, subs := [] },
   { ctx := "body", label := "72B", omitted := true, subs := [] },
   { ctx := "body", label := "73", omitted := true, subs := [] }]
def instr_812_defs : List String :=
  ["beneficial owner", "by-laws", "Committee", "competent authority", "Financing Bank", "loan", "Member", "Officer", "prescribed", "Society", "Registrar", "Rules", "Resource society", "Producers' society", "Consumers' society", "Housing society", "General society", "Collector", "defaulter"]
def instr_812_internalRefs : List (String × String × Nat) :=
  [("body:9", "7", 7), ("body:22A", "50A", 62), ("body:22A", "22", 27), ("body:22A", "50A", 62), ("body:22A", "22", 27), ("body:22A", "50A", 62), ("body:24", "34", 41), ("body:26", "25", 31), ("body:26", "41", 49), ("body:27", "25", 31), ("body:36", "34", 41), ("body:36", "35", 43), ("body:39", "37", 45), ("body:40", "38", 46), ("body:41", "37", 45), ("body:42", "39", 47), ("body:44B", "50A", 62), ("body:44B", "43", 51), ("body:44B", "44", 52), ("body:44B", "44A", 53), ("body:44B", "50A", 62), ("body:44B", "43", 51), ("body:44B", "44", 52), ("body:44B", "44A", 53), ("body:44B", "50A", 62), ("body:45", "43", 51), ("body:45", "44", 52), ("body:46", "45", 55), ("body:47", "43", 51), ("body:47", "44", 52), ("body:47", "44A", 53), ("body:49", "47", 57), ("body:49", "47", 57), ("body:50", "47", 57), ("body:50", "59", 72), ("body:50A", "34", 41), ("body:53", "52", 64), ("body:54", "34", 41), ("body:54A", "54", 66), ("body:54A", "59", 72), ("body:55", "54", 66), ("body:55", "50", 61), ("body:56", "54", 66), ("body:56", "54A", 67), ("body:56", "55", 68), ("body:57", "54", 66), ("body:57", "54A", 67), ("body:57", "56", 69), ("body:57", "64", 99), ("body:57", "64A", 100), ("body:58", "43", 51), ("body:58", "44", 52), ("body:59", "50", 61), ("body:59", "50A", 62), ("body:59", "50", 61), ("body:59", "54", 66), ("body:59", "54A", 67), ("body:59", "56", 69), ("body:59", "50", 61), ("body:59", "50A", 62), ("body:59", "54", 66), ("body:59", "54A", 67), ("body:59", "64A", 100), ("body:59", "44B", 54), ("body:59", "45", 55), ("body:59", "22A", 28), ("body:59", "50A", 62), ("body:59", "61", 95), ("body:59", "62", 97), ("body:59", "65", 102), ("body:59A", "59", 72), ("body:59A", "59", 72), ("body:59B", "59C", 75), ("body:59C", "34", 41), ("body:59E", "59C", 75), ("body:59S", "59P", 88), ("body:59T", "59C", 75), ("body:61A", "60", 94), ("body:61A", "60", 94), ("body:61A", "60", 94), ("body:64", "10", 10), ("body:64", "16", 16), ("body:64", "45", 55), ("body:64", "47", 57), ("body:64", "50", 61), ("body:64", "50A", 62), ("body:64", "54A", 67), ("body:64AA", "64", 99), ("body:64AA", "64A", 100), ("body:65", "28", 34), ("body:71", "6", 6), ("body:71", "47", 57), ("body:71", "47", 57), ("body:71", "55", 68), ("body:71", "59E", 77), ("body:71", "59F", 78), ("body:71", "59F", 78), ("body:71", "59A", 73)]
def instr_812_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-2010", 27), ("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:4A", "ACT-V-1898", 109), ("body:7", "Sind Co-operative Societies ( ***Amendment) Act, 1943", 962), ("body:17A", "Sind Land Revenue Act, 1967", 962), ("body:21A", "Cooperative Societies (Amendment) Act, 2020", 962), ("body:26", "ACT-V-1920", 737), ("body:32", "ACT-XVI-1908", 770), ("body:37", "Trusts Act, 1882", 962), ("body:42", "ACT-VI-1890", 85), ("body:50", "Sind Land Revenue Act, 1967", 962), ("body:52", "ACT-VI-1890", 85), ("body:58", "ACT-V-1908", 108), ("body:59", "Sind Land Revenue Act, 1967", 962), ("body:59", "ACT-IX-1908", 431), ("body:59B", "Sind Land Revenue Act, 1967", 962), ("body:59D", "ACT-V-1908", 108), ("body:59E", "ACT-XLV-1860", 652), ("body:59U", "VIII of the Sind Land Revenue Act, 1967", 962), ("body:63", "ACT-V-1898", 109), ("body:65A", "Sind Co-operative Societies ( * Second Amendment) Act, 1940", 962), ("body:65B", "ACT-XLV-1860", 652), ("body:70", "Co-operative Societies (Amendment) Ordinance, 1966", 962), ("body:72A", "ACT-II-1912", 105), ("body:72A", "ACT-II-1912", 105), ("body:72A", "ACT-II-1912", 105)]
def instr_812_defRefs : List (String × String × Nat) :=
  []
def instr_812 : Instr :=
  { code := "ACT-VII-1925",
    title := "Sind Co-operative Societies Act, 1925",
    year := 1925,
    sections := instr_812_sections,
    defs := instr_812_defs,
    internalRefs := instr_812_internalRefs,
    externalRefs := instr_812_externalRefs,
    defRefs := instr_812_defRefs }
theorem instr_812_internal : internalFaults instr_812 = [] := by decide +kernel
theorem instr_812_omitted : omittedRefFaults instr_812 = [] := by decide +kernel
theorem instr_812_external : externalFaults statuteIndex instr_812 = [("body:3", "Banking Tribunals Ordinance, 1984"), ("body:7", "Sind Co-operative Societies ( ***Amendment) Act, 1943"), ("body:17A", "Sind Land Revenue Act, 1967"), ("body:21A", "Cooperative Societies (Amendment) Act, 2020"), ("body:37", "Trusts Act, 1882"), ("body:50", "Sind Land Revenue Act, 1967"), ("body:59", "Sind Land Revenue Act, 1967"), ("body:59B", "Sind Land Revenue Act, 1967"), ("body:59U", "VIII of the Sind Land Revenue Act, 1967"), ("body:65A", "Sind Co-operative Societies ( * Second Amendment) Act, 1940"), ("body:70", "Co-operative Societies (Amendment) Ordinance, 1966")] := by decide +kernel
theorem instr_812_defrefs : defRefFaults instr_812 = [] := by decide +kernel

-- ORD-X-1949: Sind Textile Board Ordinance, 1949
def instr_813_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:cloth", "def:Director", "def:Government", "def:prescribed", "def:regulations", "def:scheduled bank", "def:wholesale dealer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_813_defs : List String :=
  ["cloth", "Director", "Government", "prescribed", "regulations", "scheduled bank", "wholesale dealer"]
def instr_813_internalRefs : List (String × String × Nat) :=
  [("body:2", "13", 12), ("body:15", "12", 11), ("body:18", "4", 3)]
def instr_813_externalRefs : List (String × String × Nat) :=
  [("body:2", "State Bank of Pakistan Order, 1948", 962), ("body:15", "Companies Act, 1913", 962), ("body:16", "Companies Act, 1913", 962)]
def instr_813_defRefs : List (String × String × Nat) :=
  []
def instr_813 : Instr :=
  { code := "ORD-X-1949",
    title := "Sind Textile Board Ordinance, 1949",
    year := 1949,
    sections := instr_813_sections,
    defs := instr_813_defs,
    internalRefs := instr_813_internalRefs,
    externalRefs := instr_813_externalRefs,
    defRefs := instr_813_defRefs }
theorem instr_813_internal : internalFaults instr_813 = [] := by decide +kernel
theorem instr_813_omitted : omittedRefFaults instr_813 = [] := by decide +kernel
theorem instr_813_external : externalFaults statuteIndex instr_813 = [("body:2", "State Bank of Pakistan Order, 1948"), ("body:15", "Companies Act, 1913"), ("body:16", "Companies Act, 1913")] := by decide +kernel
theorem instr_813_defrefs : defRefFaults instr_813 = [] := by decide +kernel

-- ACT-XX-1896: Sindh Incumbered Estates Act, 1896
def instr_814_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "def:Jagir land", "def:jagirdar", "def:zamindar", "def:Commissioner"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2a)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] }]
def instr_814_defs : List String :=
  ["Jagir land", "jagirdar", "zamindar", "Commissioner"]
def instr_814_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:5", "4", 3), ("body:5", "7", 6), ("body:5", "7", 6), ("body:6", "4", 3), ("body:8", "7", 6), ("body:9", "8", 7), ("body:9", "7", 6), ("body:11", "10", 9), ("body:11", "8", 7), ("body:14", "19", 18), ("body:14", "12", 11), ("body:15", "12", 11), ("body:15", "14", 13), ("body:17", "11", 10), ("body:19", "18", 17), ("body:19", "10", 9), ("body:19", "11", 10), ("body:19", "9", 8), ("body:19", "14", 13), ("body:20", "9", 8), ("body:22", "8", 7), ("body:23", "33", 32), ("body:25", "23", 22), ("body:25", "24", 23), ("body:27", "24", 23), ("body:27", "24", 23), ("body:27", "10", 9), ("body:27", "23", 22), ("body:27", "24", 23), ("body:28", "9", 8), ("body:29", "27", 26), ("body:31", "14", 13), ("body:31", "15", 14), ("body:31", "16", 15), ("body:31", "22", 21), ("body:31", "37", 36)]
def instr_814_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 652), ("body:29", "ACT-XIX-1883", 411), ("body:29", "Loans Act, 1884", 962), ("body:35", "ACT-XLV-1860", 652), ("body:36", "ACT-XLV-1860", 652), ("body:37", "ACT-V-1908", 108)]
def instr_814_defRefs : List (String × String × Nat) :=
  []
def instr_814 : Instr :=
  { code := "ACT-XX-1896",
    title := "Sindh Incumbered Estates Act, 1896",
    year := 1896,
    sections := instr_814_sections,
    defs := instr_814_defs,
    internalRefs := instr_814_internalRefs,
    externalRefs := instr_814_externalRefs,
    defRefs := instr_814_defRefs }
theorem instr_814_internal : internalFaults instr_814 = [] := by decide +kernel
theorem instr_814_omitted : omittedRefFaults instr_814 = [] := by decide +kernel
theorem instr_814_external : externalFaults statuteIndex instr_814 = [("body:29", "Loans Act, 1884")] := by decide +kernel
theorem instr_814_defrefs : defRefFaults instr_814 = [] := by decide +kernel

-- ACT-X-1876: Sindh Revenue Jurisdiction Act, 1876
def instr_815_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:land", "def:land-revenue", "def:Revenue-officer"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(c)", "cl:(d)", "ss:(1)", "ss:(2)", "cl:(e)", "ss:(3)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := true, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] }]
def instr_815_defs : List String :=
  ["land", "land-revenue", "Revenue-officer"]
def instr_815_internalRefs : List (String × String × Nat) :=
  [("body:5", "4", 3), ("body:5", "4", 3), ("body:14", "12", 11), ("body:14", "13", 12)]
def instr_815_externalRefs : List (String × String × Nat) :=
  []
def instr_815_defRefs : List (String × String × Nat) :=
  []
def instr_815 : Instr :=
  { code := "ACT-X-1876",
    title := "Sindh Revenue Jurisdiction Act, 1876",
    year := 1876,
    sections := instr_815_sections,
    defs := instr_815_defs,
    internalRefs := instr_815_internalRefs,
    externalRefs := instr_815_externalRefs,
    defRefs := instr_815_defRefs }
theorem instr_815_internal : internalFaults instr_815 = [] := by decide +kernel
theorem instr_815_omitted : omittedRefFaults instr_815 = [] := by decide +kernel
theorem instr_815_external : externalFaults statuteIndex instr_815 = [] := by decide +kernel
theorem instr_815_defrefs : defRefFaults instr_815 = [] := by decide +kernel

-- ACT-XXXII-2018: Sir Syed-CASE (Center for Advanced Studies in Engineering) lnstitute of Technology Islamabad Act 2018
def instr_816_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:Academic Council", "def:Authority", "def:Board of Governors", "def:Board of Trustees", "def:Chancellor", "def:Commission", "def:Dean", "def:Faculty", "def:Government", "def:Head", "def:Institute", "def:Patron", "def:Prescribed", "def:Rules", "def:Registrar", "def:Teachers", "def:Teaching Department"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "prov", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] }]
def instr_816_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Board of Trustees", "Chancellor", "Commission", "Dean", "Faculty", "Government", "Head", "Institute", "Patron", "Prescribed", "Rules", "Registrar", "Teachers", "Teaching Department"]
def instr_816_internalRefs : List (String × String × Nat) :=
  [("body:2", "20", 19), ("body:2", "17", 16), ("body:2", "15", 14), ("body:2", "9", 8), ("sch1:8", "17", 16), ("sch1:8", "20", 19)]
def instr_816_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311)]
def instr_816_defRefs : List (String × String × Nat) :=
  []
def instr_816 : Instr :=
  { code := "ACT-XXXII-2018",
    title := "Sir Syed-CASE (Center for Advanced Studies in Engineering) lnstitute of Technology Islamabad Act 2018",
    year := 2018,
    sections := instr_816_sections,
    defs := instr_816_defs,
    internalRefs := instr_816_internalRefs,
    externalRefs := instr_816_externalRefs,
    defRefs := instr_816_defRefs }
theorem instr_816_internal : internalFaults instr_816 = [] := by decide +kernel
theorem instr_816_omitted : omittedRefFaults instr_816 = [] := by decide +kernel
theorem instr_816_external : externalFaults statuteIndex instr_816 = [] := by decide +kernel
theorem instr_816_defrefs : defRefFaults instr_816 = [] := by decide +kernel

-- ORD-XXXIX-2002: Small and Medium Exterprises Development Authority Ordinance, 2002
def instr_817_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "def:Authority", "def:Board", "def:Chairman", "def:Chief Executive Officer", "def:Committee", "def:employee", "def:Executive Secretary", "def:Fund", "def:Member", "def:Person", "def:prescribed", "def:private sector", "def:regulations", "def:rules", "def:S.M.E.s"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] }]
def instr_817_defs : List String :=
  ["Authority", "Board", "Chairman", "Chief Executive Officer", "Committee", "employee", "Executive Secretary", "Fund", "Member", "Person", "prescribed", "private sector", "regulations", "rules", "S.M.E.s"]
def instr_817_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "5", 4), ("body:2", "22", 22), ("body:4", "7", 6), ("body:4", "11", 10), ("body:4", "15", 15), ("body:21", "14", 14)]
def instr_817_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-XVII-1967", 926), ("body:31", "ACT-XLV-1860", 652)]
def instr_817_defRefs : List (String × String × Nat) :=
  []
def instr_817 : Instr :=
  { code := "ORD-XXXIX-2002",
    title := "Small and Medium Exterprises Development Authority Ordinance, 2002",
    year := 2002,
    sections := instr_817_sections,
    defs := instr_817_defs,
    internalRefs := instr_817_internalRefs,
    externalRefs := instr_817_externalRefs,
    defRefs := instr_817_defRefs }
theorem instr_817_internal : internalFaults instr_817 = [] := by decide +kernel
theorem instr_817_omitted : omittedRefFaults instr_817 = [] := by decide +kernel
theorem instr_817_external : externalFaults statuteIndex instr_817 = [] := by decide +kernel
theorem instr_817_defrefs : defRefFaults instr_817 = [] := by decide +kernel

-- ORD-XXVI-2002: Small Claims and Minor Offences Courts Ordinance, 2002
def instr_818_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "def:amicable settlement", "def:award", "def:Court", "def:Government", "def:prescribed", "def:rules", "def:Salis"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "prov", "cl:(b)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_818_defs : List String :=
  ["amicable settlement", "award", "Court", "Government", "prescribed", "rules", "Salis"]
def instr_818_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "42", 41), ("body:9", "11", 10), ("body:26", "14", 13), ("body:42", "5", 4)]
def instr_818_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-1940", 33), ("body:2", "ACT-V-1908", 108), ("body:34", "ACT-V-1898", 109), ("body:34", "ACT-V-1898", 109), ("body:37", "ACT-V-1908", 108), ("body:39", "ACT-V-1898", 109), ("body:42", "Provincial Small Cause Courts Act, 1887", 962), ("body:42", "ACT-XLV-1860", 652)]
def instr_818_defRefs : List (String × String × Nat) :=
  []
def instr_818 : Instr :=
  { code := "ORD-XXVI-2002",
    title := "Small Claims and Minor Offences Courts Ordinance, 2002",
    year := 2002,
    sections := instr_818_sections,
    defs := instr_818_defs,
    internalRefs := instr_818_internalRefs,
    externalRefs := instr_818_externalRefs,
    defRefs := instr_818_defRefs }
theorem instr_818_internal : internalFaults instr_818 = [] := by decide +kernel
theorem instr_818_omitted : omittedRefFaults instr_818 = [] := by decide +kernel
theorem instr_818_external : externalFaults statuteIndex instr_818 = [("body:42", "Provincial Small Cause Courts Act, 1887")] := by decide +kernel
theorem instr_818_defrefs : defRefFaults instr_818 = [] := by decide +kernel

-- ACT-XXXIV-2022: Smart Institute of Science and Technology Act, 2022
def instr_819_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(aa)", "cl:(ab)", "def:Academic Council", "def:Authority", "def:Chancellor", "def:College", "def:Commission", "def:Constituent College", "def:Company", "def:Dean", "def:Department", "def:Director", "def:Syndicate", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:Prescribed", "def:Professor Emeritus", "def:Principal", "def:Registrar", "def:Review Panel", "def:Representation Committees", "def:Search Committees", "def:Rules", "def:Teacher", "def:Institute Teacher", "def:Vice-Chancellor", "def:Schedule"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "prov", "cl:(b)", "ss:(4)", "cl:(c)", "cl:(d)", "ss:(5)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(b)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(5)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(ix)", "ss:(4)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)", "ss:(5)", "prov", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "ss:(2)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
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
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] }]
def instr_819_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "Constituent College", "Company", "Dean", "Department", "Director", "Syndicate", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committees", "Rules", "Teacher", "Institute Teacher", "Vice-Chancellor", "Schedule"]
def instr_819_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "25", 24), ("body:19", "25", 24), ("body:20", "27", 26), ("body:20", "28", 27), ("body:21", "25", 24), ("body:28", "19", 18), ("body:28", "21", 20), ("body:28", "23", 22), ("body:31", "6", 5), ("body:44", "19", 18)]
def instr_819_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:3", "ORD-LIII-2002", 311), ("body:22", "ACT-II-1882", 882), ("body:39", "ACT-XIX-1925", 734)]
def instr_819_defRefs : List (String × String × Nat) :=
  []
def instr_819 : Instr :=
  { code := "ACT-XXXIV-2022",
    title := "Smart Institute of Science and Technology Act, 2022",
    year := 2022,
    sections := instr_819_sections,
    defs := instr_819_defs,
    internalRefs := instr_819_internalRefs,
    externalRefs := instr_819_externalRefs,
    defRefs := instr_819_defRefs }
theorem instr_819_internal : internalFaults instr_819 = [] := by decide +kernel
theorem instr_819_omitted : omittedRefFaults instr_819 = [] := by decide +kernel
theorem instr_819_external : externalFaults statuteIndex instr_819 = [] := by decide +kernel
theorem instr_819_defrefs : defRefFaults instr_819 = [] := by decide +kernel

-- ACT-XXI-1860: Societies Registration Act, 1860
def instr_820_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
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
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "expl", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] }]
def instr_820_defs : List String :=
  []
def instr_820_internalRefs : List (String × String × Nat) :=
  [("body:1", "20", 19), ("body:18", "2", 1)]
def instr_820_externalRefs : List (String × String × Nat) :=
  [("body:21", "Societies Registration (Amendment) Act, 2024", 962), ("body:21", "Societies Registration (Amendment) Act, 2024", 962), ("body:21", "Societies Registration (Amendment) Act, 2024", 962)]
def instr_820_defRefs : List (String × String × Nat) :=
  []
def instr_820 : Instr :=
  { code := "ACT-XXI-1860",
    title := "Societies Registration Act, 1860",
    year := 1860,
    sections := instr_820_sections,
    defs := instr_820_defs,
    internalRefs := instr_820_internalRefs,
    externalRefs := instr_820_externalRefs,
    defRefs := instr_820_defRefs }
theorem instr_820_internal : internalFaults instr_820 = [] := by decide +kernel
theorem instr_820_omitted : omittedRefFaults instr_820 = [] := by decide +kernel
theorem instr_820_external : externalFaults statuteIndex instr_820 = [("body:21", "Societies Registration (Amendment) Act, 2024"), ("body:21", "Societies Registration (Amendment) Act, 2024"), ("body:21", "Societies Registration (Amendment) Act, 2024")] := by decide +kernel
theorem instr_820_defrefs : defRefFaults instr_820 = [] := by decide +kernel

-- ACT-IV-1925: Soldiers (Litigation) Act, 1925
def instr_821_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "cl:(d)", "def:Court", "def:Northern Areas", "def:prescribed", "def:proceeding"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(c)", "expl"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14A", omitted := true, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] }]
def instr_821_defs : List String :=
  ["Court", "Northern Areas", "prescribed", "proceeding"]
def instr_821_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:7", "6", 5), ("body:8", "6", 5), ("body:9", "6", 5), ("body:9", "7", 6), ("body:11", "10", 9), ("body:12", "10", 9), ("body:12", "11", 10), ("body:13", "7", 6), ("body:14", "3", 2), ("body:14", "13", 12)]
def instr_821_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 584), ("body:2", "ACT-VI-1953", 578), ("body:2", "ORD-XXXV-1961", 646), ("body:10", "ACT-IX-1908", 431)]
def instr_821_defRefs : List (String × String × Nat) :=
  []
def instr_821 : Instr :=
  { code := "ACT-IV-1925",
    title := "Soldiers (Litigation) Act, 1925",
    year := 1925,
    sections := instr_821_sections,
    defs := instr_821_defs,
    internalRefs := instr_821_internalRefs,
    externalRefs := instr_821_externalRefs,
    defRefs := instr_821_defRefs }
theorem instr_821_internal : internalFaults instr_821 = [] := by decide +kernel
theorem instr_821_omitted : omittedRefFaults instr_821 = [] := by decide +kernel
theorem instr_821_external : externalFaults statuteIndex instr_821 = [] := by decide +kernel
theorem instr_821_defrefs : defRefFaults instr_821 = [] := by decide +kernel

-- ACT-VI-2013: South Asian Strategic Stability Institute University Islamabad Act, 2013
def instr_822_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "def:Academic Council", "def:Authority", "def:Affiliated institution", "def:Board", "def:Board of trustees", "def:Chancellor", "def:College", "def:Commission", "def:Constituent college", "def:Controller", "def:Dean", "def:Department", "def:Director", "def:Executive Committee", "def:Faculty", "def:Government", "def:Institute", "def:Officer", "def:Patron", "def:prescribed", "def:Professor Emeritus", "def:Principal", "def:Registrar", "def:Committee", "def:rules", "def:Trust", "def:University", "def:Vice-Chancellor"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "prov", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "scl:(ii)", "scl:(iii)", "cl:(o)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] }]
def instr_822_defs : List String :=
  ["Academic Council", "Authority", "Affiliated institution", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor Emeritus", "Principal", "Registrar", "Committee", "rules", "Trust", "University", "Vice-Chancellor"]
def instr_822_internalRefs : List (String × String × Nat) :=
  [("body:20", "27", 26), ("body:20", "28", 27), ("body:21", "25", 24), ("body:26", "6", 5)]
def instr_822_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-II-1882", 882)]
def instr_822_defRefs : List (String × String × Nat) :=
  []
def instr_822 : Instr :=
  { code := "ACT-VI-2013",
    title := "South Asian Strategic Stability Institute University Islamabad Act, 2013",
    year := 2013,
    sections := instr_822_sections,
    defs := instr_822_defs,
    internalRefs := instr_822_internalRefs,
    externalRefs := instr_822_externalRefs,
    defRefs := instr_822_defRefs }
theorem instr_822_internal : internalFaults instr_822 = [] := by decide +kernel
theorem instr_822_omitted : omittedRefFaults instr_822 = [] := by decide +kernel
theorem instr_822_external : externalFaults statuteIndex instr_822 = [] := by decide +kernel
theorem instr_822_defrefs : defRefFaults instr_822 = [] := by decide +kernel

-- ACT-XI-1996: Special Courts for Speedy Trials (Repeal) Act, 1996
def instr_823_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "prov"] }]
def instr_823_defs : List String :=
  []
def instr_823_internalRefs : List (String × String × Nat) :=
  []
def instr_823_externalRefs : List (String × String × Nat) :=
  [("body:2", "Special Courts for Speedy Trials Act, 1992", 962), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-V-1898", 109)]
def instr_823_defRefs : List (String × String × Nat) :=
  []
def instr_823 : Instr :=
  { code := "ACT-XI-1996",
    title := "Special Courts for Speedy Trials (Repeal) Act, 1996",
    year := 1996,
    sections := instr_823_sections,
    defs := instr_823_defs,
    internalRefs := instr_823_internalRefs,
    externalRefs := instr_823_externalRefs,
    defRefs := instr_823_defRefs }
theorem instr_823_internal : internalFaults instr_823 = [] := by decide +kernel
theorem instr_823_omitted : omittedRefFaults instr_823 = [] := by decide +kernel
theorem instr_823_external : externalFaults statuteIndex instr_823 = [("body:2", "Special Courts for Speedy Trials Act, 1992")] := by decide +kernel
theorem instr_823_defrefs : defRefFaults instr_823 = [] := by decide +kernel

-- ACT-XX-2012: Special Economic Zones Act, 2012
def instr_824_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "def:Approvals Committee", "def:arbitration", "def:BOA", "def:BOI", "def:capital equipment", "def:developer", "def:development agreement", "def:economic zone", "def:existing zones", "def:export processing zones", "def:extraterritorial zone", "def:free trade zone", "def:hybrid export processing zone", "def:multilateral economic zone", "def:reconstruction opportunity zone", "def:regional development zone", "def:sector development zone", "def:misconduct", "def:Provincial investment promotion authority", "def:SEZ Committee", "def:zone admission criteria", "def:zone application", "def:zone development plan", "def:zone enterprise", "def:zone regulations"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3A)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "prov", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "scl:(i)", "scl:(ii)", "ss:(7)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := true, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_824_defs : List String :=
  ["Approvals Committee", "arbitration", "BOA", "BOI", "capital equipment", "developer", "development agreement", "economic zone", "existing zones", "export processing zones", "extraterritorial zone", "free trade zone", "hybrid export processing zone", "multilateral economic zone", "reconstruction opportunity zone", "regional development zone", "sector development zone", "misconduct", "Provincial investment promotion authority", "SEZ Committee", "zone admission criteria", "zone application", "zone development plan", "zone enterprise", "zone regulations"]
def instr_824_internalRefs : List (String × String × Nat) :=
  [("body:3", "7", 6), ("body:3", "5", 4), ("body:3", "23", 22), ("body:6", "34", 33), ("body:8", "34", 33), ("body:11", "14", 13), ("body:13", "4", 3), ("body:14", "34", 33), ("body:17", "29", 28), ("body:17", "28", 27), ("body:34", "36", 35), ("body:34", "37", 36)]
def instr_824_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XV-2001", 58), ("body:3", "ORD-IV-1980", 236), ("body:10", "ACT-I-1894", 409), ("body:11", "ACT-I-1894", 409), ("body:15", "Special Economic Zones (Amendment) Ordinance, 2015", 962), ("body:27", "ACT-XL-1997", 772), ("body:38", "ACT-LXXI-1973", 102), ("body:38", "ACT-V-1908", 108)]
def instr_824_defRefs : List (String × String × Nat) :=
  []
def instr_824 : Instr :=
  { code := "ACT-XX-2012",
    title := "Special Economic Zones Act, 2012",
    year := 2012,
    sections := instr_824_sections,
    defs := instr_824_defs,
    internalRefs := instr_824_internalRefs,
    externalRefs := instr_824_externalRefs,
    defRefs := instr_824_defRefs }
theorem instr_824_internal : internalFaults instr_824 = [] := by decide +kernel
theorem instr_824_omitted : omittedRefFaults instr_824 = [] := by decide +kernel
theorem instr_824_external : externalFaults statuteIndex instr_824 = [("body:15", "Special Economic Zones (Amendment) Ordinance, 2015")] := by decide +kernel
theorem instr_824_defrefs : defRefFaults instr_824 = [] := by decide +kernel

-- ACT-III-1872: Special Marriage Act, 1872
def instr_825_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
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
   { ctx := "body", label := "13A", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] }]
def instr_825_defs : List String :=
  []
def instr_825_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3), ("body:6", "2", 1), ("body:8", "2", 1), ("body:9", "2", 1), ("body:9", "2", 1), ("body:10", "7", 6), ("body:17", "2", 1), ("body:18", "2", 1)]
def instr_825_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 652), ("body:16", "ACT-XLV-1860", 652), ("body:21", "ACT-XLV-1860", 652), ("body:23", "ACT-XXI-1850", 75), ("body:24", "ACT-XXXIX-1925", 838)]
def instr_825_defRefs : List (String × String × Nat) :=
  []
def instr_825 : Instr :=
  { code := "ACT-III-1872",
    title := "Special Marriage Act, 1872",
    year := 1872,
    sections := instr_825_sections,
    defs := instr_825_defs,
    internalRefs := instr_825_internalRefs,
    externalRefs := instr_825_externalRefs,
    defRefs := instr_825_defRefs }
theorem instr_825_internal : internalFaults instr_825 = [] := by decide +kernel
theorem instr_825_omitted : omittedRefFaults instr_825 = [] := by decide +kernel
theorem instr_825_external : externalFaults statuteIndex instr_825 = [] := by decide +kernel
theorem instr_825_defrefs : defRefFaults instr_825 = [] := by decide +kernel

-- ACT-XVII-2021: Special Technology Zones Authority Act, 2021
def instr_826_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "def:Administrator", "def:Authority", "def:Board", "def:Chairperson", "def:Capital Goods", "def:co-zone developer", "def:Division Concerned", "def:Development Agreement", "def:Master Plan", "def:Member", "def:One Window Facility", "def:Person", "def:Prescribed", "def:Regulations", "def:Research and Development", "def:Rules", "def:Special Technology Zones Appellate Tribunal", "def:Technology Sector", "def:zone developer", "def:zone enterprise", "def:zone"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "scl:(i)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(9)", "ss:(10)", "expl"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] }]
def instr_826_defs : List String :=
  ["Administrator", "Authority", "Board", "Chairperson", "Capital Goods", "co-zone developer", "Division Concerned", "Development Agreement", "Master Plan", "Member", "One Window Facility", "Person", "Prescribed", "Regulations", "Research and Development", "Rules", "Special Technology Zones Appellate Tribunal", "Technology Sector", "zone developer", "zone enterprise", "zone"]
def instr_826_internalRefs : List (String × String × Nat) :=
  [("body:2", "26", 24), ("body:2", "3", 2), ("body:2", "6", 5), ("body:18", "20", 18), ("body:18", "21", 19), ("body:20", "20", 18), ("body:23", "26", 24), ("body:23", "15", 14)]
def instr_826_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-LIII-1952", 608), ("body:16", "ACT-I-1894", 409), ("body:20", "ACT-VII-1990", 796), ("body:20", "ACT-IV-1969", 150), ("body:21", "ORD-XLIX-2001", 333), ("body:21", "ACT-VII-1990", 796), ("body:21", "ACT-IV-1969", 150), ("body:24", "ACT-V-1908", 108), ("body:24", "ACT-V-1908", 108), ("body:32", "ACT-XLV-1860", 652), ("body:41", "Special Technology Zones Authority Ordinance, 2020", 962)]
def instr_826_defRefs : List (String × String × Nat) :=
  []
def instr_826 : Instr :=
  { code := "ACT-XVII-2021",
    title := "Special Technology Zones Authority Act, 2021",
    year := 2021,
    sections := instr_826_sections,
    defs := instr_826_defs,
    internalRefs := instr_826_internalRefs,
    externalRefs := instr_826_externalRefs,
    defRefs := instr_826_defRefs }
theorem instr_826_internal : internalFaults instr_826 = [] := by decide +kernel
theorem instr_826_omitted : omittedRefFaults instr_826 = [] := by decide +kernel
theorem instr_826_external : externalFaults statuteIndex instr_826 = [("body:41", "Special Technology Zones Authority Ordinance, 2020")] := by decide +kernel
theorem instr_826_defrefs : defRefFaults instr_826 = [] := by decide +kernel

-- ACT-I-1877: Specific Relief Act, 1877
def instr_827_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:obligation", "def:trust", "def:trustee", "def:settlement"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(f)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(g)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "27A", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(h)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["cl:(j)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_827_defs : List String :=
  ["obligation", "trust", "trustee", "settlement"]
def instr_827_internalRefs : List (String × String × Nat) :=
  [("body:6", "5", 4), ("body:55", "54", 47), ("body:55", "54", 47), ("body:55", "54", 47), ("body:57", "56", 49)]
def instr_827_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1872", 122), ("body:8", "ACT-V-1908", 108), ("body:10", "ACT-V-1908", 108), ("body:10", "ACT-IX-1872", 122), ("body:21", "ACT-X-1940", 33), ("body:53", "ACT-V-1908", 108), ("body:55", "ACT-IX-1908", 431), ("body:55", "ACT-XLV-1860", 652)]
def instr_827_defRefs : List (String × String × Nat) :=
  []
def instr_827 : Instr :=
  { code := "ACT-I-1877",
    title := "Specific Relief Act, 1877",
    year := 1877,
    sections := instr_827_sections,
    defs := instr_827_defs,
    internalRefs := instr_827_internalRefs,
    externalRefs := instr_827_externalRefs,
    defRefs := instr_827_defRefs }
theorem instr_827_internal : internalFaults instr_827 = [] := by decide +kernel
theorem instr_827_omitted : omittedRefFaults instr_827 = [] := by decide +kernel
theorem instr_827_external : externalFaults statuteIndex instr_827 = [] := by decide +kernel
theorem instr_827_defrefs : defRefFaults instr_827 = [] := by decide +kernel

-- ORD-XVI-1962: Sports (Development and Control) Ordinance, 1962
def instr_828_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "def:Sports", "def:Board"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_828_defs : List String :=
  ["Sports", "Board"]
def instr_828_internalRefs : List (String × String × Nat) :=
  []
def instr_828_externalRefs : List (String × String × Nat) :=
  []
def instr_828_defRefs : List (String × String × Nat) :=
  []
def instr_828 : Instr :=
  { code := "ORD-XVI-1962",
    title := "Sports (Development and Control) Ordinance, 1962",
    year := 1962,
    sections := instr_828_sections,
    defs := instr_828_defs,
    internalRefs := instr_828_internalRefs,
    externalRefs := instr_828_externalRefs,
    defRefs := instr_828_defRefs }
theorem instr_828_internal : internalFaults instr_828 = [] := by decide +kernel
theorem instr_828_omitted : omittedRefFaults instr_828 = [] := by decide +kernel
theorem instr_828_external : externalFaults statuteIndex instr_828 = [] := by decide +kernel
theorem instr_828_defrefs : defRefFaults instr_828 = [] := by decide +kernel

-- ACT-XVI-1861: Stage-Carriages Act, 1861
def instr_829_sections : List Section :=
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
   { ctx := "body", label := "20A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] }]
def instr_829_defs : List String :=
  []
def instr_829_internalRefs : List (String × String × Nat) :=
  [("body:6", "3", 2), ("body:11", "5", 4), ("body:11", "5", 4), ("body:13", "8", 7), ("body:16", "11", 10)]
def instr_829_externalRefs : List (String × String × Nat) :=
  []
def instr_829_defRefs : List (String × String × Nat) :=
  []
def instr_829 : Instr :=
  { code := "ACT-XVI-1861",
    title := "Stage-Carriages Act, 1861",
    year := 1861,
    sections := instr_829_sections,
    defs := instr_829_defs,
    internalRefs := instr_829_internalRefs,
    externalRefs := instr_829_externalRefs,
    defRefs := instr_829_defRefs }
theorem instr_829_internal : internalFaults instr_829 = [] := by decide +kernel
theorem instr_829_omitted : omittedRefFaults instr_829 = [] := by decide +kernel
theorem instr_829_external : externalFaults statuteIndex instr_829 = [] := by decide +kernel
theorem instr_829_defrefs : defRefFaults instr_829 = [] := by decide +kernel

end PkLaw.Gen
