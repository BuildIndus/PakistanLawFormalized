-- shard-weight: 89482 heavy=false
-- Generated shard pk-acts-16 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XVII-1996, ACT-L-1950, ORD-I-1968, ACT-XXVI-1976, ACT-XIV-2012, ACT-III-1996, ACT-XXXI-1958, ACT-III-1936, ACT-IV-1893, ACT-IX-1932, ACT-XX-1974, ORD-LXI-2000, ACT-XXXI-1973, ACT-IV-1936, ACT-IV-2007-3, ACT-XIX-2024, ACT-XXIII-1871, ACT-XXX-1934, ORD-XXV-1961, ACT-XI-1967, ACT-XXV-2023, ACT-L-2016, ACT-XII-1919, ACT-XXII-1922, ACT-V-1861, ACT-III-1888, PO-22-2002, ORD-XIV-1981, ORD-IX-1962, ACT-XLIII-1973, ACT-XV-1908, ACT-VI-1898, ORD-XLII-1944, ORD-LIX-1959, ACT-VII-1882, ACT-VII-2004, ACT-IX-1975, ACT-LVIII-1975, ORD-XCVII-2002, ORD-XCVIII-2002, ACT-VII-1974, ACT-II-1947, ACT-XI-1890, ACT-XL-2016, ACT-XXVIII-1977, ACT-X-1911, ACT-XXII-1977, ACT-XXVIII-2018, ACT-XXXIV-2018, ACT-XXIX-1977, ACT-LIX-1975, ACT-III-1900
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

-- ACT-XVII-1996: Pakistan Telecommunication (Re-organization) Act, 1996
def instr_666_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(ab)", "scl:(i)", "scl:(ii)", "cl:(ac)", "cl:(ad)", "cl:(b)", "scl:(iii)", "scl:(iv)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(ma)", "cl:(mb)", "cl:(mc)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(qa)", "cl:(qb)", "cl:(qc)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(va)", "cl:(w)", "scl:(x)", "cl:(xa)", "cl:(y)", "cl:(z)", "def:appropriate Government", "def:Approved Crypto Apparatus", "def:Authority", "def:basic telephone service", "def:Board", "def:Company", "def:Corporation", "def:Federal Government", "def:intelligence", "def:licence", "def:international telephony service", "def:licencee", "def:network termination point", "def:National Telecommunication Corporation", "def:prescribed", "def:Private Right of way", "def:Public Right of way", "def:public switched network", "def:public fixed switched network", "def:public mobile switched network", "def:regulations", "def:R&D Fund", "def:Right of Way", "def:scarce resources", "def:telecommunication equipment", "def:terminal equipment", "def:telecommunication employees", "def:telecommunication system", "def:telecommunication service", "def:Tribunal", "def:Trust", "def:trustees", "def:USF", "def:video"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "expl", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7A", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(d)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "prov", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "7B", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(aa)", "cl:(b)", "cl:(c)", "ss:(2A)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "expl"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(4)", "expl"] },
   { ctx := "body", label := "23A", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27A", omitted := false, subs := ["ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "33B", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33C", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "33D", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "33E", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "37A", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(12)", "ss:(13)", "ss:(14)", "ss:(15)", "ss:(16)", "ss:(17)", "ss:(18)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "prov", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := true, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(ab)", "cl:(ac)", "cl:(ad)", "cl:(ae)", "cl:(af)", "cl:(ag)", "cl:(ah)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_666_defs : List String :=
  ["appropriate Government", "Approved Crypto Apparatus", "Authority", "basic telephone service", "Board", "Company", "Corporation", "Federal Government", "intelligence", "licence", "international telephony service", "licencee", "network termination point", "National Telecommunication Corporation", "prescribed", "Private Right of way", "Public Right of way", "public switched network", "public fixed switched network", "public mobile switched network", "regulations", "R&D Fund", "Right of Way", "scarce resources", "telecommunication equipment", "terminal equipment", "telecommunication employees", "telecommunication system", "telecommunication service", "Tribunal", "Trust", "trustees", "USF", "video"]
def instr_666_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "42", 51), ("body:2", "34", 42), ("body:2", "35", 43), ("body:2", "41", 50), ("body:2", "33C", 39), ("body:2", "36", 44), ("body:2", "7A", 7), ("body:2", "44", 54), ("body:2", "33A", 37), ("body:3", "10", 11), ("body:3", "10", 11), ("body:5", "4", 3), ("body:5", "21", 22), ("body:5", "22", 23), ("body:5", "25", 27), ("body:5", "26", 28), ("body:5", "29", 32), ("body:5", "23", 24), ("body:9", "5", 4), ("body:18", "15", 16), ("body:21", "20", 21), ("body:21", "8", 9), ("body:21", "54", 64), ("body:21", "39", 48), ("body:24", "23", 24), ("body:25", "26", 28), ("body:25", "5", 4), ("body:27A", "8", 9), ("body:31", "29", 32), ("body:35", "41", 50), ("body:36", "35", 43), ("body:36", "45", 55), ("body:38", "35", 43), ("body:39", "35", 43), ("body:40", "39", 48), ("body:41", "39", 48), ("body:45", "35", 43), ("body:57", "20", 21)]
def instr_666_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LI-2002", 200), ("body:2", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:2", "ACT-XVII-1933", 953), ("body:7A", "ACT-XL-2016", 708), ("body:7A", "ACT-LXXI-1973", 102), ("body:7A", "ACT-XL-2016", 708), ("body:7A", "ACT-V-1908", 108), ("body:7A", "Act and the Pervention of Electronic Crime Act, 2016", 962), ("body:7A", "Establishment of Telecommunication Appellate Tribunal Ordinance, 2023", 962), ("body:7A", "ACT-XLV-1860", 652), ("body:11", "ACT-XLV-1860", 652), ("body:16", "ACT-IX-1914", 436), ("body:22", "ACT-V-1908", 108), ("body:27", "ACT-V-1882", 195), ("body:27", "ACT-XIII-1885", 856), ("body:27", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:27", "ACT-I-1894", 409), ("body:27A", "Pakistan Telecommunication (Re- organization) (Amendment) Act, 2006", 962), ("body:31", "ACT-XVII-1933", 953), ("body:31", "Companies Ordinance, 1984", 962), ("body:31", "ACT-V-1898", 109), ("body:33A", "Pakistan Telecommunication (Amendment) Act, 2006", 962), ("body:33E", "ORD-X-1961", 87), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Pakistan Telecommunication Act, 1991", 962), ("body:35", "Companies Ordinance, 1984", 962), ("body:37", "Companies Ordinance, 1984", 962), ("body:37A", "Companies Ordinance, 1984", 962), ("body:38", "Pakistan (Audit and Accounts) Order, 1973", 962), ("body:38", "Companies Ordinance, 1984", 962), ("body:41", "ACT-XLV-1860", 652), ("body:41", "Income Tax Ordinance 1979", 962), ("body:41", "ACT-VII-1990", 796), ("body:52", "Application of Trusts Act, 1882", 962), ("body:52", "VII of the Trusts Act, 1882", 962), ("body:52", "Trusts Act, 1882", 962), ("body:58", "ACT-XIII-1885", 856), ("body:58", "ACT-XVII-1933", 953), ("body:59", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1995", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962)]
def instr_666_defRefs : List (String × String × Nat) :=
  []
def instr_666 : Instr :=
  { code := "ACT-XVII-1996",
    title := "Pakistan Telecommunication (Re-organization) Act, 1996",
    year := 1996,
    sections := instr_666_sections,
    defs := instr_666_defs,
    internalRefs := instr_666_internalRefs,
    externalRefs := instr_666_externalRefs,
    defRefs := instr_666_defRefs }
theorem instr_666_internal : internalFaults instr_666 = [] := by decide +kernel
theorem instr_666_omitted : omittedRefFaults instr_666 = [] := by decide +kernel
theorem instr_666_external : externalFaults statuteIndex instr_666 = [("body:2", "Pakistan Telecommunication Corporation Act, 1991"), ("body:7A", "Act and the Pervention of Electronic Crime Act, 2016"), ("body:7A", "Establishment of Telecommunication Appellate Tribunal Ordinance, 2023"), ("body:27", "Pakistan Telecommunication Corporation Act, 1991"), ("body:27A", "Pakistan Telecommunication (Re- organization) (Amendment) Act, 2006"), ("body:31", "Companies Ordinance, 1984"), ("body:33A", "Pakistan Telecommunication (Amendment) Act, 2006"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Pakistan Telecommunication Act, 1991"), ("body:35", "Companies Ordinance, 1984"), ("body:37", "Companies Ordinance, 1984"), ("body:37A", "Companies Ordinance, 1984"), ("body:38", "Pakistan (Audit and Accounts) Order, 1973"), ("body:38", "Companies Ordinance, 1984"), ("body:41", "Income Tax Ordinance 1979"), ("body:52", "Application of Trusts Act, 1882"), ("body:52", "VII of the Trusts Act, 1882"), ("body:52", "Trusts Act, 1882"), ("body:59", "Pakistan Telecommunication Corporation Act, 1991"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1995"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996")] := by decide +kernel
theorem instr_666_defrefs : defRefFaults instr_666 = [] := by decide +kernel

-- ACT-L-1950: Pakistan Territorial Force Act, 1950
def instr_667_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:enrolled", "def:non-commissioned officer", "def:officer", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := true, subs := [] }]
def instr_667_defs : List String :=
  ["enrolled", "non-commissioned officer", "officer", "prescribed"]
def instr_667_internalRefs : List (String × String × Nat) :=
  [("body:7", "4", 3), ("body:8", "7", 6), ("body:9", "8", 7), ("body:12", "11", 10), ("body:13", "11", 10), ("body:16", "6", 5), ("body:16", "7", 6), ("body:16", "8", 7), ("body:16", "9", 8), ("body:16", "10", 9), ("body:16", "6", 5), ("body:19", "16", 15)]
def instr_667_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XXXIX-1952", 584), ("body:13", "ACT-XXXIX-1952", 584), ("body:13", "ACT-XXXIX-1952", 584), ("body:14", "ACT-XXXIX-1952", 584)]
def instr_667_defRefs : List (String × String × Nat) :=
  []
def instr_667 : Instr :=
  { code := "ACT-L-1950",
    title := "Pakistan Territorial Force Act, 1950",
    year := 1950,
    sections := instr_667_sections,
    defs := instr_667_defs,
    internalRefs := instr_667_internalRefs,
    externalRefs := instr_667_externalRefs,
    defRefs := instr_667_defRefs }
theorem instr_667_internal : internalFaults instr_667 = [] := by decide +kernel
theorem instr_667_omitted : omittedRefFaults instr_667 = [] := by decide +kernel
theorem instr_667_external : externalFaults statuteIndex instr_667 = [] := by decide +kernel
theorem instr_667_defrefs : defRefFaults instr_667 = [] := by decide +kernel

-- ORD-I-1968: Pakistan Tobacco Board Ordinance, 1968
def instr_668_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Board", "def:Committee", "def:export", "def:owner", "def:prescribed", "def:tobacco", "def:tobacco seed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(1B)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "20A", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_668_defs : List String :=
  ["Board", "Committee", "export", "owner", "prescribed", "tobacco", "tobacco seed"]
def instr_668_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "12", 11), ("body:4", "3", 2), ("body:10", "9", 8), ("body:12", "3", 2), ("body:12", "3", 2), ("body:12", "3", 2), ("body:24", "18", 17)]
def instr_668_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-IV-1969", 150)]
def instr_668_defRefs : List (String × String × Nat) :=
  []
def instr_668 : Instr :=
  { code := "ORD-I-1968",
    title := "Pakistan Tobacco Board Ordinance, 1968",
    year := 1968,
    sections := instr_668_sections,
    defs := instr_668_defs,
    internalRefs := instr_668_internalRefs,
    externalRefs := instr_668_externalRefs,
    defRefs := instr_668_defRefs }
theorem instr_668_internal : internalFaults instr_668 = [] := by decide +kernel
theorem instr_668_omitted : omittedRefFaults instr_668 = [] := by decide +kernel
theorem instr_668_external : externalFaults statuteIndex instr_668 = [] := by decide +kernel
theorem instr_668_defrefs : defRefFaults instr_668 = [] := by decide +kernel

-- ACT-XXVI-1976: Pakistan Tourist Guides Act, 1976
def instr_669_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:Committee", "def:licence", "def:prescribed", "def:rules", "def:tourist guide"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_669_defs : List String :=
  ["Committee", "licence", "prescribed", "rules", "tourist guide"]
def instr_669_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "4", 3), ("body:4", "6", 5), ("body:9", "8", 7)]
def instr_669_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 109)]
def instr_669_defRefs : List (String × String × Nat) :=
  []
def instr_669 : Instr :=
  { code := "ACT-XXVI-1976",
    title := "Pakistan Tourist Guides Act, 1976",
    year := 1976,
    sections := instr_669_sections,
    defs := instr_669_defs,
    internalRefs := instr_669_internalRefs,
    externalRefs := instr_669_externalRefs,
    defRefs := instr_669_defRefs }
theorem instr_669_internal : internalFaults instr_669 = [] := by decide +kernel
theorem instr_669_omitted : omittedRefFaults instr_669 = [] := by decide +kernel
theorem instr_669_external : externalFaults statuteIndex instr_669 = [] := by decide +kernel
theorem instr_669_defrefs : defRefFaults instr_669 = [] := by decide +kernel

-- ACT-XIV-2012: Pakistan Trade Control of Wiled Fauna and Flora Act, 2012
def instr_670_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "def:Convention", "def:designated authority", "def:exotic", "def:export", "def:indigenous", "def:Management Authority", "def:person", "def:Scientific Authority"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] }]
def instr_670_defs : List String :=
  ["Convention", "designated authority", "exotic", "export", "indigenous", "Management Authority", "person", "Scientific Authority"]
def instr_670_internalRefs : List (String × String × Nat) :=
  [("body:2", "15", 14), ("body:2", "16", 15), ("body:3", "5", 4), ("body:3", "6", 5), ("body:3", "7", 6), ("body:3", "9", 8), ("body:11", "3", 2), ("body:11", "9", 8), ("body:12", "3", 2), ("body:12", "9", 8), ("body:13", "3", 2), ("body:13", "9", 8), ("body:14", "3", 2), ("body:14", "9", 8), ("body:14", "11", 10), ("body:14", "12", 11), ("body:14", "13", 12), ("body:19", "3", 2)]
def instr_670_externalRefs : List (String × String × Nat) :=
  [("body:23", "ACT-XLV-1860", 652)]
def instr_670_defRefs : List (String × String × Nat) :=
  []
def instr_670 : Instr :=
  { code := "ACT-XIV-2012",
    title := "Pakistan Trade Control of Wiled Fauna and Flora Act, 2012",
    year := 2012,
    sections := instr_670_sections,
    defs := instr_670_defs,
    internalRefs := instr_670_internalRefs,
    externalRefs := instr_670_externalRefs,
    defRefs := instr_670_defRefs }
theorem instr_670_internal : internalFaults instr_670 = [] := by decide +kernel
theorem instr_670_omitted : omittedRefFaults instr_670 = [] := by decide +kernel
theorem instr_670_external : externalFaults statuteIndex instr_670 = [] := by decide +kernel
theorem instr_670_defrefs : defRefFaults instr_670 = [] := by decide +kernel

-- ACT-III-1996: Pakistan Veterinary Medical Council Act, 1996
def instr_671_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:Council", "def:Member", "def:Register", "def:Regulation", "def:Prescribed", "def:Veterinary Medicine", "def:Veterinary"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "scl:(i)", "scl:(ii)", "prov", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch2", label := "1", omitted := false, subs := [] },
   { ctx := "sch2", label := "2", omitted := false, subs := [] },
   { ctx := "sch2", label := "3", omitted := false, subs := [] },
   { ctx := "sch2", label := "4", omitted := false, subs := [] },
   { ctx := "sch2", label := "5", omitted := false, subs := [] }]
def instr_671_defs : List String :=
  ["Council", "Member", "Register", "Regulation", "Prescribed", "Veterinary Medicine", "Veterinary"]
def instr_671_internalRefs : List (String × String × Nat) :=
  [("body:2", "16", 15), ("body:2", "23", 22), ("body:17", "16", 15)]
def instr_671_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXI-1860", 819), ("body:7", "ACT-XLV-1860", 652), ("body:25", "ACT-V-1908", 108)]
def instr_671_defRefs : List (String × String × Nat) :=
  []
def instr_671 : Instr :=
  { code := "ACT-III-1996",
    title := "Pakistan Veterinary Medical Council Act, 1996",
    year := 1996,
    sections := instr_671_sections,
    defs := instr_671_defs,
    internalRefs := instr_671_internalRefs,
    externalRefs := instr_671_externalRefs,
    defRefs := instr_671_defRefs }
theorem instr_671_internal : internalFaults instr_671 = [] := by decide +kernel
theorem instr_671_omitted : omittedRefFaults instr_671 = [] := by decide +kernel
theorem instr_671_external : externalFaults statuteIndex instr_671 = [] := by decide +kernel
theorem instr_671_defrefs : defRefFaults instr_671 = [] := by decide +kernel

-- ACT-XXXI-1958: Pakistan Water and Power Development Authority Act, 1958
def instr_672_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "def:Authority", "def:Chairman", "def:controlled station", "def:Government", "def:land", "def:local body", "def:Member", "def:power", "def:Regulations"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9A", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10A", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "prov", "ss:(1A)", "expl", "ss:(1B)", "ss:(1C)", "ss:(1D)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17A", omitted := true, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(dd)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] }]
def instr_672_defs : List String :=
  ["Authority", "Chairman", "controlled station", "Government", "land", "local body", "Member", "power", "Regulations"]
def instr_672_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "11", 13), ("body:9", "8", 8), ("body:9", "8", 8), ("body:9", "8", 8), ("body:21", "28", 31), ("body:22", "8", 8)]
def instr_672_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-IX-1910", 198), ("body:13", "ACT-I-1894", 409), ("body:17", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:17", "ACT-LXX-1973", 805), ("body:17", "West Pakistan Water and Power Development Authority (Amendment) Ordinance, 1979", 962), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:19", "ACT-XLV-1860", 652), ("body:23", "ACT-IX-1914", 436), ("body:30", "West Pakistan Water and Power Development Authority Ordinance, 1958", 962)]
def instr_672_defRefs : List (String × String × Nat) :=
  []
def instr_672 : Instr :=
  { code := "ACT-XXXI-1958",
    title := "Pakistan Water and Power Development Authority Act, 1958",
    year := 1958,
    sections := instr_672_sections,
    defs := instr_672_defs,
    internalRefs := instr_672_internalRefs,
    externalRefs := instr_672_externalRefs,
    defRefs := instr_672_defRefs }
theorem instr_672_internal : internalFaults instr_672 = [] := by decide +kernel
theorem instr_672_omitted : omittedRefFaults instr_672 = [] := by decide +kernel
theorem instr_672_external : externalFaults statuteIndex instr_672 = [("body:17", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:17", "West Pakistan Water and Power Development Authority (Amendment) Ordinance, 1979"), ("body:17", "Industrial Relations Ordinance, 1969"), ("body:30", "West Pakistan Water and Power Development Authority Ordinance, 1958")] := by decide +kernel
theorem instr_672_defrefs : defRefFaults instr_672 = [] := by decide +kernel

-- ACT-III-1936: Parsi Marriage and Divorce Act, 1936
def instr_673_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:Chief Justice", "def:Court", "def:grievous hurt", "def:husband", "def:marriage", "def:Parsi", "def:priest", "def:wife"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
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
   { ctx := "body", label := "22", omitted := true, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(ii)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := true, subs := [] },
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
   { ctx := "sch1", label := "33", omitted := false, subs := [] }]
def instr_673_defs : List String :=
  ["Chief Justice", "Court", "grievous hurt", "husband", "marriage", "Parsi", "priest", "wife"]
def instr_673_internalRefs : List (String × String × Nat) :=
  [("body:8", "6", 5), ("body:10", "7", 6), ("body:11", "4", 3), ("body:11", "4", 3), ("body:12", "6", 5), ("body:12", "6", 5), ("body:13", "6", 5), ("body:15", "6", 5), ("body:17", "6", 5), ("body:27", "20", 19), ("body:27", "24", 23), ("body:27", "20", 19), ("body:27", "24", 23), ("body:35", "30", 29), ("body:35", "31", 30), ("body:35", "32", 31), ("body:35", "34", 33), ("body:44", "19", 71), ("body:44", "20", 19), ("body:47", "29", 28)]
def instr_673_externalRefs : List (String × String × Nat) :=
  [("body:4", "Parsi Marriage and Divorce Act, 1865", 962), ("body:5", "ACT-XLV-1860", 652), ("body:14", "ACT-XLV-1860", 652), ("body:16", "ACT-XLV-1860", 652), ("body:25", "ACT-XLV-1860", 652), ("body:26", "ACT-XLV-1860", 652), ("body:32", "ACT-XLV-1860", 652), ("body:40", "ACT-V-1908", 108), ("body:40", "Parsi Marriage and Divorce Act, 1865", 962), ("body:45", "ACT-V-1908", 108), ("body:45", "ACT-V-1908", 108), ("body:51", "the Constitution", 962), ("body:52", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_673_defRefs : List (String × String × Nat) :=
  []
def instr_673 : Instr :=
  { code := "ACT-III-1936",
    title := "Parsi Marriage and Divorce Act, 1936",
    year := 1936,
    sections := instr_673_sections,
    defs := instr_673_defs,
    internalRefs := instr_673_internalRefs,
    externalRefs := instr_673_externalRefs,
    defRefs := instr_673_defRefs }
theorem instr_673_internal : internalFaults instr_673 = [] := by decide +kernel
theorem instr_673_omitted : omittedRefFaults instr_673 = [] := by decide +kernel
theorem instr_673_external : externalFaults statuteIndex instr_673 = [("body:4", "Parsi Marriage and Divorce Act, 1865"), ("body:40", "Parsi Marriage and Divorce Act, 1865"), ("body:51", "the Constitution"), ("body:52", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_673_defrefs : defRefFaults instr_673 = [] := by decide +kernel

-- ACT-IV-1893: Partition Act, 1893
def instr_674_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_674_defs : List String :=
  []
def instr_674_internalRefs : List (String × String × Nat) :=
  [("body:6", "2", 1), ("body:8", "2", 1), ("body:8", "3", 2), ("body:8", "4", 3)]
def instr_674_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1908", 108), ("body:8", "ACT-V-1908", 108)]
def instr_674_defRefs : List (String × String × Nat) :=
  []
def instr_674 : Instr :=
  { code := "ACT-IV-1893",
    title := "Partition Act, 1893",
    year := 1893,
    sections := instr_674_sections,
    defs := instr_674_defs,
    internalRefs := instr_674_internalRefs,
    externalRefs := instr_674_externalRefs,
    defRefs := instr_674_defRefs }
theorem instr_674_internal : internalFaults instr_674 = [] := by decide +kernel
theorem instr_674_omitted : omittedRefFaults instr_674 = [] := by decide +kernel
theorem instr_674_external : externalFaults statuteIndex instr_674 = [] := by decide +kernel
theorem instr_674_defrefs : defRefFaults instr_674 = [] := by decide +kernel

-- ACT-IX-1932: Partnership Act, 1932
def instr_675_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "def:act of a firm", "def:business", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "cl:(f)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(a)", "cl:(b)", "ss:(8)", "cl:(c)", "ss:(9)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "51", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(3B)", "ss:(3C)", "prov"] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "73", omitted := true, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] }]
def instr_675_defs : List String :=
  ["act of a firm", "business", "prescribed"]
def instr_675_internalRefs : List (String × String × Nat) :=
  [("body:1", "69", 69), ("body:19", "22", 22), ("body:30", "48", 48), ("body:30", "28", 28), ("body:31", "30", 30), ("body:31", "30", 30), ("body:33", "32", 32), ("body:50", "16", 16), ("body:59", "58", 58), ("body:60", "58", 58), ("body:60", "59", 59), ("body:61", "59", 59), ("body:62", "61", 61), ("body:63", "59", 59), ("body:69", "56", 56), ("body:71", "60", 60), ("body:71", "61", 61), ("body:71", "62", 62), ("body:71", "63", 63), ("body:72", "63", 63)]
def instr_675_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1872", 122), ("body:3", "ACT-IX-1872", 122), ("body:6A", "Tribunals Ordinance, 1984", 962), ("body:11", "ACT-IX-1872", 122), ("body:36", "ACT-IX-1872", 122), ("body:44", "ACT-V-1908", 108), ("body:54", "ACT-IX-1872", 122), ("body:55", "ACT-IX-1872", 122), ("body:57", "ACT-XLV-1860", 652), ("body:69", "ACT-V-1920", 737), ("body:69", "Provincial Small Cause Courts Act, 1887", 962)]
def instr_675_defRefs : List (String × String × Nat) :=
  []
def instr_675 : Instr :=
  { code := "ACT-IX-1932",
    title := "Partnership Act, 1932",
    year := 1932,
    sections := instr_675_sections,
    defs := instr_675_defs,
    internalRefs := instr_675_internalRefs,
    externalRefs := instr_675_externalRefs,
    defRefs := instr_675_defRefs }
theorem instr_675_internal : internalFaults instr_675 = [] := by decide +kernel
theorem instr_675_omitted : omittedRefFaults instr_675 = [] := by decide +kernel
theorem instr_675_external : externalFaults statuteIndex instr_675 = [("body:6A", "Tribunals Ordinance, 1984"), ("body:69", "Provincial Small Cause Courts Act, 1887")] := by decide +kernel
theorem instr_675_defrefs : defRefFaults instr_675 = [] := by decide +kernel

-- ACT-XX-1974: Passports Act, 1974
def instr_676_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:passport", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := true, subs := [] }]
def instr_676_defs : List String :=
  ["passport", "Prescribed"]
def instr_676_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:7", "3", 2), ("body:7", "5", 4), ("body:7", "3", 2), ("body:9", "3", 2)]
def instr_676_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 109), ("body:6", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:14", "ORD-XVIII-1979", 202), ("body:14", "ACT-VII-1947", 276), ("body:14", "Pakistan (Control of Entry) Act, 1952", 962)]
def instr_676_defRefs : List (String × String × Nat) :=
  []
def instr_676 : Instr :=
  { code := "ACT-XX-1974",
    title := "Passports Act, 1974",
    year := 1974,
    sections := instr_676_sections,
    defs := instr_676_defs,
    internalRefs := instr_676_internalRefs,
    externalRefs := instr_676_externalRefs,
    defRefs := instr_676_defRefs }
theorem instr_676_internal : internalFaults instr_676 = [] := by decide +kernel
theorem instr_676_omitted : omittedRefFaults instr_676 = [] := by decide +kernel
theorem instr_676_external : externalFaults statuteIndex instr_676 = [("body:14", "Pakistan (Control of Entry) Act, 1952")] := by decide +kernel
theorem instr_676_defrefs : defRefFaults instr_676 = [] := by decide +kernel

-- ORD-LXI-2000: Patents Ordinance, 2000
def instr_677_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(ka)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "def:assignee", "def:Controller", "def:Convention application", "def:Convention country", "def:exclusive licence", "def:invention", "def:inventor", "def:legal representative", "def:mail box", "def:patent agent", "def:patent of addition", "def:Patent Office", "def:person", "def:person interested", "def:prescribed", "def:process", "def:product", "def:published", "def:Register", "def:rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "ss:(2B)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(5)", "ss:(4)"] },
   { ctx := "body", label := "19", omitted := true, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "expl", "ss:(3)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(9)", "prov", "ss:(4A)", "ss:(5)", "cl:(c)", "cl:(d)", "cl:(f)", "ss:(6)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "prov"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "ss:(11)", "ss:(12)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)", "scl:(i)", "scl:(ii)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := [] },
   { ctx := "body", label := "73", omitted := false, subs := ["expl", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "74", omitted := false, subs := [] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := [] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := [] },
   { ctx := "body", label := "80", omitted := false, subs := [] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "prov"] },
   { ctx := "body", label := "82", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "85", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "87", omitted := false, subs := [] },
   { ctx := "body", label := "88", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := [] },
   { ctx := "body", label := "92", omitted := false, subs := [] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "99", omitted := false, subs := [] },
   { ctx := "body", label := "100", omitted := false, subs := [] },
   { ctx := "body", label := "101", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := [] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "ss:(3)"] },
   { ctx := "body", label := "106", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "107", omitted := false, subs := [] },
   { ctx := "body", label := "108", omitted := false, subs := [] }]
def instr_677_defs : List String :=
  ["assignee", "Controller", "Convention application", "Convention country", "exclusive licence", "invention", "inventor", "legal representative", "mail box", "patent agent", "patent of addition", "Patent Office", "person", "person interested", "prescribed", "process", "product", "published", "Register", "rules"]
def instr_677_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2), ("body:2", "86", 87), ("body:2", "13", 12), ("body:2", "39", 39), ("body:2", "4", 3), ("body:2", "54", 55), ("body:9", "8", 7), ("body:13", "15", 14), ("body:15", "11", 10), ("body:16", "1", 0), ("body:17", "16", 15), ("body:24", "21", 20), ("body:25", "58", 59), ("body:26", "25", 24), ("body:30", "59", 60), ("body:30", "13", 12), ("body:32", "31", 31), ("body:33", "23", 22), ("body:33", "46", 47), ("body:33", "47", 48), ("body:33", "23", 22), ("body:34", "35", 35), ("body:34", "35", 35), ("body:35", "39", 39), ("body:57", "55", 56), ("body:57", "54", 55), ("body:58", "30", 30), ("body:58", "59", 60), ("body:59", "58", 59), ("body:71", "25", 24), ("body:71", "26", 25), ("body:76", "20", 19), ("body:76", "20", 19), ("body:77", "82", 83), ("body:84", "77", 78), ("body:87", "88", 89), ("body:98", "60", 61), ("body:105", "68", 69), ("body:105", "7", 6)]
def instr_677_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 108), ("body:4", "Patents and Designs Act, 1911", 962), ("body:50", "ACT-V-1908", 108), ("body:54", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962)]
def instr_677_defRefs : List (String × String × Nat) :=
  [("body:74", "Patent Office", 11), ("body:74", "Patent Office", 11)]
def instr_677 : Instr :=
  { code := "ORD-LXI-2000",
    title := "Patents Ordinance, 2000",
    year := 2000,
    sections := instr_677_sections,
    defs := instr_677_defs,
    internalRefs := instr_677_internalRefs,
    externalRefs := instr_677_externalRefs,
    defRefs := instr_677_defRefs }
theorem instr_677_internal : internalFaults instr_677 = [] := by decide +kernel
theorem instr_677_omitted : omittedRefFaults instr_677 = [] := by decide +kernel
theorem instr_677_external : externalFaults statuteIndex instr_677 = [("body:4", "Patents and Designs Act, 1911"), ("body:54", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911")] := by decide +kernel
theorem instr_677_defrefs : defRefFaults instr_677 = [] := by decide +kernel

-- ACT-XXXI-1973: Pay-As-You-Earn Scheme Act, 1973
def instr_678_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Prescribed", "def:Scheme"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] }]
def instr_678_defs : List String :=
  ["Prescribed", "Scheme"]
def instr_678_internalRefs : List (String × String × Nat) :=
  [("body:2", "3", 2)]
def instr_678_externalRefs : List (String × String × Nat) :=
  []
def instr_678_defRefs : List (String × String × Nat) :=
  []
def instr_678 : Instr :=
  { code := "ACT-XXXI-1973",
    title := "Pay-As-You-Earn Scheme Act, 1973",
    year := 1973,
    sections := instr_678_sections,
    defs := instr_678_defs,
    internalRefs := instr_678_internalRefs,
    externalRefs := instr_678_externalRefs,
    defRefs := instr_678_defRefs }
theorem instr_678_internal : internalFaults instr_678 = [] := by decide +kernel
theorem instr_678_omitted : omittedRefFaults instr_678 = [] := by decide +kernel
theorem instr_678_external : externalFaults statuteIndex instr_678 = [] := by decide +kernel
theorem instr_678_defrefs : defRefFaults instr_678 = [] := by decide +kernel

-- ACT-IV-1936: Payment of Wages Act, 1936
def instr_679_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "cl:(ia)", "scl:(ii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "def:commercial establishment", "def:factory", "def:industrial establishment", "def:plantation", "def:prescribed", "def:wages"] },
   { ctx := "body", label := "3", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(4)", "cl:(a)", "prov", "cl:(b)", "cl:(c)", "ss:(1A)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := true, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(4)", "ss:(5)"] }]
def instr_679_defs : List String :=
  ["commercial establishment", "factory", "industrial establishment", "plantation", "prescribed", "wages"]
def instr_679_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:8", "3", 2), ("body:9", "7", 6), ("body:10", "7", 6), ("body:10", "3", 2), ("body:11", "7", 6), ("body:12", "7", 6), ("body:13", "7", 6), ("body:15", "3", 2), ("body:16", "5", 4), ("body:16", "15", 14), ("body:16", "15", 14), ("body:16", "15", 14), ("body:17", "15", 14), ("body:17", "15", 14), ("body:18", "15", 14), ("body:18", "15", 14), ("body:19", "15", 14), ("body:19", "17", 16), ("body:19", "3", 2), ("body:19", "15", 14), ("body:19", "17", 16), ("body:20", "5", 4), ("body:20", "7", 6), ("body:20", "13", 12), ("body:20", "4", 3), ("body:20", "6", 5), ("body:20", "25", 24), ("body:21", "20", 19), ("body:21", "15", 14), ("body:21", "20", 19), ("body:21", "15", 14), ("body:21", "4", 3), ("body:21", "6", 5), ("body:21", "26", 25), ("body:21", "20", 19), ("body:21", "15", 14), ("body:22", "15", 14), ("body:22", "17", 16), ("body:22", "15", 14), ("body:22", "15", 14), ("body:22", "15", 14), ("body:26", "15", 14), ("body:26", "17", 16), ("body:26", "8", 7), ("body:26", "8", 7), ("body:26", "10", 9), ("body:26", "9", 8), ("body:26", "12", 11), ("body:26", "25", 24)]
def instr_679_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Industrial and Commercial (Standing Orders) Ordinance, 1968", 962), ("body:2", "ACT-XXV-1934", 240), ("body:2", "ACT-IX-1890", 762), ("body:3", "ACT-XXV-1934", 240), ("body:7", "ACT-IX-1890", 762), ("body:7", "ACT-XIX-1925", 734), ("body:7", "Income Tax Ordinance, 1979", 962), ("body:14", "ACT-XXV-1934", 240), ("body:14", "ACT-XLV-1860", 652), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:17", "Labour Laws (Amendment) Act, 1975", 962), ("body:18", "ACT-V-1908", 108), ("body:18", "ACT-V-1898", 109), ("body:26", "ACT-X-1897", 287)]
def instr_679_defRefs : List (String × String × Nat) :=
  []
def instr_679 : Instr :=
  { code := "ACT-IV-1936",
    title := "Payment of Wages Act, 1936",
    year := 1936,
    sections := instr_679_sections,
    defs := instr_679_defs,
    internalRefs := instr_679_internalRefs,
    externalRefs := instr_679_externalRefs,
    defRefs := instr_679_defRefs }
theorem instr_679_internal : internalFaults instr_679 = [] := by decide +kernel
theorem instr_679_omitted : omittedRefFaults instr_679 = [] := by decide +kernel
theorem instr_679_external : externalFaults statuteIndex instr_679 = [("body:2", "West Pakistan Industrial and Commercial (Standing Orders) Ordinance, 1968"), ("body:7", "Income Tax Ordinance, 1979"), ("body:17", "Industrial Relations Ordinance, 1969"), ("body:17", "Labour Laws (Amendment) Act, 1975")] := by decide +kernel
theorem instr_679_defrefs : defRefFaults instr_679 = [] := by decide +kernel

-- ACT-IV-2007-3: Payment Systems and Electronic Fund Transfers Act, 2007
def instr_680_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)", "cl:(y)", "cl:(z)", "cl:(za)", "cl:(zb)", "cl:(zc)", "cl:(zd)", "cl:(ze)", "cl:(zf)", "cl:(zg)", "cl:(zh)", "cl:(zi)", "cl:(zj)", "cl:(zk)", "cl:(zl)", "def:Accepted Card", "def:Access Code", "def:Account", "def:Authorized", "def:Authorized Party", "def:Bank", "def:Book Entry Government Securities", "def:Business Day", "def:Card", "def:Cheque in the Electronic Form", "def:Clearing House", "def:Consumer", "def:Debit Instrument", "def:Designated Payment Instrument", "def:Designated Payment System", "def:Electronic Fund or Electronic Money", "def:Electronic Fund Transfer", "def:Electronic Money Institution", "def:Electronic Payment System", "def:Electronic Terminal", "def:Financial Institution", "def:Government", "def:Netting", "def:Operator", "def:Participant", "def:Payment Instrument", "def:Person", "def:Preauthorized Electronic Fund Transfer", "def:Prescribed", "def:Real Time Gross Settlement System", "def:Service Provider", "def:State Bank", "def:Systemic Risk", "def:Truncated Cheque"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "scl:(iii)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["scl:(i)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "scl:(ii)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(s)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "expl"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "ss:(2)", "prov"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)", "scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)"] }]
def instr_680_defs : List String :=
  ["Accepted Card", "Access Code", "Account", "Authorized", "Authorized Party", "Bank", "Book Entry Government Securities", "Business Day", "Card", "Cheque in the Electronic Form", "Clearing House", "Consumer", "Debit Instrument", "Designated Payment Instrument", "Designated Payment System", "Electronic Fund or Electronic Money", "Electronic Fund Transfer", "Electronic Money Institution", "Electronic Payment System", "Electronic Terminal", "Financial Institution", "Government", "Netting", "Operator", "Participant", "Payment Instrument", "Person", "Preauthorized Electronic Fund Transfer", "Prescribed", "Real Time Gross Settlement System", "Service Provider", "State Bank", "Systemic Risk", "Truncated Cheque"]
def instr_680_internalRefs : List (String × String × Nat) :=
  [("body:2", "12", 11), ("body:2", "4", 3), ("body:9", "8", 7), ("body:12", "13", 12), ("body:26", "29", 28), ("body:28", "26", 25), ("body:29", "3", 2), ("body:30", "29", 28), ("body:30", "36", 35), ("body:31", "29", 28), ("body:34", "31", 30), ("body:34", "32", 31), ("body:36", "37", 36), ("body:39", "50", 49), ("body:39", "37", 36), ("body:43", "44", 43), ("body:44", "43", 42), ("body:45", "43", 42), ("body:47", "46", 45), ("body:51", "50", 49), ("body:52", "50", 49), ("body:52", "50", 49), ("body:53", "39", 38), ("body:69", "24", 23)]
def instr_680_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 49), ("body:2", "ORD-LI-2002", 200), ("body:2", "ORD-XLVI-2001", 265), ("body:2", "ACT-XXVI-1881", 548), ("body:2", "ACT-XXXIII-1956", 833), ("body:7", "ORD-LI-2002", 200), ("body:17", "ACT-XXVI-1881", 548), ("body:62", "ACT-V-1898", 109), ("body:62", "ACT-V-1898", 109), ("body:62", "ACT-V-1898", 109), ("body:63", "ACT-V-1898", 109), ("body:65", "ACT-V-1898", 109), ("body:66", "ACT-V-1898", 109)]
def instr_680_defRefs : List (String × String × Nat) :=
  []
def instr_680 : Instr :=
  { code := "ACT-IV-2007-3",
    title := "Payment Systems and Electronic Fund Transfers Act, 2007",
    year := 2007,
    sections := instr_680_sections,
    defs := instr_680_defs,
    internalRefs := instr_680_internalRefs,
    externalRefs := instr_680_externalRefs,
    defRefs := instr_680_defRefs }
theorem instr_680_internal : internalFaults instr_680 = [] := by decide +kernel
theorem instr_680_omitted : omittedRefFaults instr_680 = [] := by decide +kernel
theorem instr_680_external : externalFaults statuteIndex instr_680 = [] := by decide +kernel
theorem instr_680_defrefs : defRefFaults instr_680 = [] := by decide +kernel

-- ACT-XIX-2024: Peaceful Assembly and Public Order Act, 2024
def instr_681_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:Assembly", "def:Authorized member", "def:Chief Commissioner", "def:Code", "def:District Magistrate", "def:Designated area", "def:Event Coordinator", "def:Government", "def:Organization", "def:Prescribed", "def:Regulation", "def:Rules"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] }]
def instr_681_defs : List String :=
  ["Assembly", "Authorized member", "Chief Commissioner", "Code", "District Magistrate", "Designated area", "Event Coordinator", "Government", "Organization", "Prescribed", "Regulation", "Rules"]
def instr_681_internalRefs : List (String × String × Nat) :=
  []
def instr_681_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109)]
def instr_681_defRefs : List (String × String × Nat) :=
  []
def instr_681 : Instr :=
  { code := "ACT-XIX-2024",
    title := "Peaceful Assembly and Public Order Act, 2024",
    year := 2024,
    sections := instr_681_sections,
    defs := instr_681_defs,
    internalRefs := instr_681_internalRefs,
    externalRefs := instr_681_externalRefs,
    defRefs := instr_681_defRefs }
theorem instr_681_internal : internalFaults instr_681 = [] := by decide +kernel
theorem instr_681_omitted : omittedRefFaults instr_681 = [] := by decide +kernel
theorem instr_681_external : externalFaults statuteIndex instr_681 = [] := by decide +kernel
theorem instr_681_defrefs : defRefFaults instr_681 = [] := by decide +kernel

-- ACT-XXIII-1871: Pensions Act, 1871
def instr_682_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := true, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := ["def:grant of money or land revenue"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["def:the appropriate Government'"] },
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
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(l)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] }]
def instr_682_defs : List String :=
  ["grant of money or land revenue", "the appropriate Government'"]
def instr_682_internalRefs : List (String × String × Nat) :=
  [("body:7", "4", 4), ("body:7", "6", 6), ("body:9", "4", 4), ("body:9", "8", 8), ("body:12", "11", 11)]
def instr_682_externalRefs : List (String × String × Nat) :=
  []
def instr_682_defRefs : List (String × String × Nat) :=
  []
def instr_682 : Instr :=
  { code := "ACT-XXIII-1871",
    title := "Pensions Act, 1871",
    year := 1871,
    sections := instr_682_sections,
    defs := instr_682_defs,
    internalRefs := instr_682_internalRefs,
    externalRefs := instr_682_externalRefs,
    defRefs := instr_682_defRefs }
theorem instr_682_internal : internalFaults instr_682 = [] := by decide +kernel
theorem instr_682_omitted : omittedRefFaults instr_682 = [] := by decide +kernel
theorem instr_682_external : externalFaults statuteIndex instr_682 = [] := by decide +kernel
theorem instr_682_defrefs : defRefFaults instr_682 = [] := by decide +kernel

-- ACT-XXX-1934: Petroleum Act, 1934
def instr_683_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(ba)", "cl:(bb)", "cl:(bc)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "def:petroleum", "def:petroleum class A", "def:petroleum class B", "def:petroleum class C", "def:excluded petroleum", "def:to transport", "def:motor conveyance", "def:prescribed", "def:illegal sale of petroleum", "def:oil marketing company"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(kk)", "cl:(l)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "ss:(3)", "ss:(3A)", "ss:(3B)", "prov", "ss:(3C)", "ss:(3D)", "ss:(3E)", "ss:(4)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] }]
def instr_683_defs : List String :=
  ["petroleum", "petroleum class A", "petroleum class B", "petroleum class C", "excluded petroleum", "to transport", "motor conveyance", "prescribed", "illegal sale of petroleum", "oil marketing company"]
def instr_683_internalRefs : List (String × String × Nat) :=
  [("body:3", "4", 3), ("body:3", "4", 3), ("body:9", "8", 7), ("body:15", "21", 20), ("body:16", "15", 14), ("body:18", "16", 15), ("body:18", "21", 20), ("body:20", "14", 13), ("body:20", "19", 18), ("body:21", "20", 19), ("body:22", "21", 20), ("body:23", "4", 3), ("body:23", "5", 4), ("body:23", "4", 3), ("body:23", "13", 12), ("body:23", "14", 13), ("body:23", "27", 26), ("body:23", "4", 3), ("body:23", "4", 3), ("body:23", "4", 3), ("body:24", "23", 22)]
def instr_683_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 469), ("body:10", "ACT-IX-1890", 762), ("body:23", "ACT-IV-1969", 150), ("body:23", "ACT-IV-1969", 150), ("body:26", "ACT-V-1898", 109), ("body:28", "ACT-V-1898", 109)]
def instr_683_defRefs : List (String × String × Nat) :=
  []
def instr_683 : Instr :=
  { code := "ACT-XXX-1934",
    title := "Petroleum Act, 1934",
    year := 1934,
    sections := instr_683_sections,
    defs := instr_683_defs,
    internalRefs := instr_683_internalRefs,
    externalRefs := instr_683_externalRefs,
    defRefs := instr_683_defRefs }
theorem instr_683_internal : internalFaults instr_683 = [] := by decide +kernel
theorem instr_683_omitted : omittedRefFaults instr_683 = [] := by decide +kernel
theorem instr_683_external : externalFaults statuteIndex instr_683 = [] := by decide +kernel
theorem instr_683_defrefs : defRefFaults instr_683 = [] := by decide +kernel

-- ORD-XXV-1961: Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961
def instr_684_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(1A)", "ss:(2)", "def:Company", "def:depot"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(4)", "cl:(a)", "cl:(b)", "ss:(4A)", "ss:(4B)", "ss:(4C)", "ss:(4D)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(aa)", "cl:(aaa)", "cl:(b)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "11", omitted := true, subs := [] },
   { ctx := "sch1", label := "12", omitted := false, subs := [] },
   { ctx := "sch1", label := "13", omitted := true, subs := [] },
   { ctx := "sch1", label := "14", omitted := false, subs := [] },
   { ctx := "sch1", label := "15", omitted := false, subs := [] },
   { ctx := "sch1", label := "16", omitted := true, subs := [] },
   { ctx := "sch1", label := "17", omitted := false, subs := [] },
   { ctx := "sch1", label := "18", omitted := false, subs := [] },
   { ctx := "sch1", label := "19", omitted := false, subs := [] },
   { ctx := "sch1", label := "20", omitted := false, subs := [] },
   { ctx := "sch1", label := "21", omitted := false, subs := [] },
   { ctx := "sch1", label := "22", omitted := false, subs := [] },
   { ctx := "sch1", label := "23", omitted := false, subs := [] },
   { ctx := "sch1", label := "24", omitted := false, subs := [] },
   { ctx := "sch1", label := "25", omitted := false, subs := [] },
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
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] },
   { ctx := "sch1", label := "4", omitted := false, subs := [] },
   { ctx := "sch1", label := "5", omitted := false, subs := [] },
   { ctx := "sch1", label := "6", omitted := false, subs := [] }]
def instr_684_defs : List String :=
  ["Company", "depot"]
def instr_684_internalRefs : List (String × String × Nat) :=
  [("body:3", "6", 6), ("body:3", "6", 6), ("body:3", "6", 6), ("body:5", "3", 2), ("sch1:12", "2", 11)]
def instr_684_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-IV-1969", 150), ("body:3A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:3A", "ACT-IV-1969", 150), ("body:3A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 248), ("body:4", "ACT-XXIX-1977", 714), ("body:5", "ORD-XLIX-2001", 333)]
def instr_684_defRefs : List (String × String × Nat) :=
  []
def instr_684 : Instr :=
  { code := "ORD-XXV-1961",
    title := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961",
    year := 1961,
    sections := instr_684_sections,
    defs := instr_684_defs,
    internalRefs := instr_684_internalRefs,
    externalRefs := instr_684_externalRefs,
    defRefs := instr_684_defRefs }
theorem instr_684_internal : internalFaults instr_684 = [] := by decide +kernel
theorem instr_684_omitted : omittedRefFaults instr_684 = [] := by decide +kernel
theorem instr_684_external : externalFaults statuteIndex instr_684 = [] := by decide +kernel
theorem instr_684_defrefs : defRefFaults instr_684 = [] := by decide +kernel

-- ACT-XI-1967: Pharmacy Act, 1967
def instr_685_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "def:approved", "def:Central Council", "def:Council", "def:Medical Institution", "def:Pakistan Pharmacists Association", "def:Pharmacist", "def:Provincial Council"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(b)", "cl:(d)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "ss:(1A)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "ss:(3)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "prov"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] }]
def instr_685_defs : List String :=
  ["approved", "Central Council", "Council", "Medical Institution", "Pakistan Pharmacists Association", "Pharmacist", "Provincial Council"]
def instr_685_internalRefs : List (String × String × Nat) :=
  [("body:2", "18", 17), ("body:2", "19", 18), ("body:2", "3", 2), ("body:2", "3", 2), ("body:2", "24", 23), ("body:2", "3", 2), ("body:6", "5", 4), ("body:20", "18", 17), ("body:20", "19", 18), ("body:24", "25", 24), ("body:26", "24", 23), ("body:26", "25", 24), ("body:27", "26", 25), ("body:28", "25", 24), ("body:30", "29", 28), ("body:30", "24", 23), ("body:30", "29", 28)]
def instr_685_externalRefs : List (String × String × Nat) :=
  [("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:2", "ACT-XXI-1860", 819), ("body:2", "Pharmacy (Amendment) Act, 1973", 962), ("body:25", "Pharmacy (Amendment) Act, 1973", 962), ("body:25", "ACT-XXXI-1976", 191), ("body:28", "ACT-XII-1919", 687), ("body:28", "Dangerous Drugs Act, 1930", 962), ("body:28", "ACT-XXXI-1976", 191), ("body:31", "Medical and Dental Council Ordinance, 1962", 962), ("body:31", "ORD-LXV-1962", 21), ("body:31", "Drugs Act, 1940", 962), ("body:31", "Pharmacy (Amendment) Act, 1973", 962), ("body:32", "ACT-XXXI-1976", 191)]
def instr_685_defRefs : List (String × String × Nat) :=
  []
def instr_685 : Instr :=
  { code := "ACT-XI-1967",
    title := "Pharmacy Act, 1967",
    year := 1967,
    sections := instr_685_sections,
    defs := instr_685_defs,
    internalRefs := instr_685_internalRefs,
    externalRefs := instr_685_externalRefs,
    defRefs := instr_685_defRefs }
theorem instr_685_internal : internalFaults instr_685 = [] := by decide +kernel
theorem instr_685_omitted : omittedRefFaults instr_685 = [] := by decide +kernel
theorem instr_685_external : externalFaults statuteIndex instr_685 = [("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:2", "Pharmacy (Amendment) Act, 1973"), ("body:25", "Pharmacy (Amendment) Act, 1973"), ("body:28", "Dangerous Drugs Act, 1930"), ("body:31", "Medical and Dental Council Ordinance, 1962"), ("body:31", "Drugs Act, 1940"), ("body:31", "Pharmacy (Amendment) Act, 1973")] := by decide +kernel
theorem instr_685_defrefs : defRefFaults instr_685 = [] := by decide +kernel

-- ACT-XXV-2023: Pir Roshaan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023
def instr_686_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)", "def:Academic Council", "def:Affiliated College", "def:Authority", "def:Board", "def:Campus", "def:College", "def:Chancellor", "def:Chairperson", "def:Commission", "def:Constituent College", "def:Controller of Examination", "def:Dean", "def:department", "def:Director", "def:employees", "def:Government", "def:PIPST", "def:Minister", "def:Ministry", "def:Principal", "def:Pro-Chancellor", "def:Representation Committees", "def:Rector", "def:Registered Graduate", "def:Registrar", "def:Review Panel", "def:Schedule", "def:Search Committee", "def:Rules", "def:Syndicate", "def:Teachers", "def:Institute Teacher"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxi)", "cl:(xxxv)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "prov"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(4)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(2)", "ss:(3)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(vi)", "scl:(v)", "scl:(vii)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "prov", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)", "ss:(1)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "prov", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "scl:(ii)", "scl:(iii)", "cl:(n)", "ss:(3)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "scl:(x)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)", "cl:(m)", "cl:(n)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "sch1", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "sch1", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "sch1", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "7", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(3)", "ss:(4)"] },
   { ctx := "sch1", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "sch1", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "sch1", label := "11", omitted := false, subs := [] }]
def instr_686_defs : List String :=
  ["Academic Council", "Affiliated College", "Authority", "Board", "Campus", "College", "Chancellor", "Chairperson", "Commission", "Constituent College", "Controller of Examination", "Dean", "department", "Director", "employees", "Government", "PIPST", "Minister", "Ministry", "Principal", "Pro-Chancellor", "Representation Committees", "Rector", "Registered Graduate", "Registrar", "Review Panel", "Schedule", "Search Committee", "Rules", "Syndicate", "Teachers", "Institute Teacher"]
def instr_686_internalRefs : List (String × String × Nat) :=
  [("body:2", "24", 22), ("body:2", "32", 30), ("body:2", "9", 7), ("body:2", "14", 12), ("body:9", "30", 28), ("body:25", "33", 31), ("body:28", "32", 30), ("body:32", "25", 23), ("body:32", "28", 26), ("body:32", "30", 28)]
def instr_686_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 311), ("body:4", "ORD-LIII-2002", 311), ("body:29", "ACT-II-1882", 882), ("body:35", "ACT-XIX-1925", 734), ("body:45", "the Constitution of the Islamic Republic of Pakistan, 1973", 962)]
def instr_686_defRefs : List (String × String × Nat) :=
  []
def instr_686 : Instr :=
  { code := "ACT-XXV-2023",
    title := "Pir Roshaan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023",
    year := 2023,
    sections := instr_686_sections,
    defs := instr_686_defs,
    internalRefs := instr_686_internalRefs,
    externalRefs := instr_686_externalRefs,
    defRefs := instr_686_defRefs }
theorem instr_686_internal : internalFaults instr_686 = [] := by decide +kernel
theorem instr_686_omitted : omittedRefFaults instr_686 = [] := by decide +kernel
theorem instr_686_external : externalFaults statuteIndex instr_686 = [("body:45", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_686_defrefs : defRefFaults instr_686 = [] := by decide +kernel

-- ACT-L-2016: Plant Breeders´ Rights Act, 2016
def instr_687_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(a)", "cl:(b)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(c)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "def:applicant", "def:breeder", "def:Committee", "def:certificate", "def:commercial", "def:Convener", "def:Director General", "def:Department", "def:essentially derived variety", "def:farmer", "def:genetically modified plant variety", "def:hybrid", "def:invention", "def:Local communities", "def:Ministry", "def:National Bio-safety Committee", "def:plant", "def:Plant Breeders' Rights Journal", "def:plant variety", "def:prescribed", "def:protected variety", "def:public sector research institution", "def:register", "def:Registrar", "def:Registry", "def:rules", "def:terminator technology"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "prov", "ss:(8)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "prov"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "28", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] }]
def instr_687_defs : List String :=
  ["applicant", "breeder", "Committee", "certificate", "commercial", "Convener", "Director General", "Department", "essentially derived variety", "farmer", "genetically modified plant variety", "hybrid", "invention", "Local communities", "Ministry", "National Bio-safety Committee", "plant", "Plant Breeders' Rights Journal", "plant variety", "prescribed", "protected variety", "public sector research institution", "register", "Registrar", "Registry", "rules", "terminator technology"]
def instr_687_internalRefs : List (String × String × Nat) :=
  [("body:1", "10", 9), ("body:2", "10", 9), ("body:2", "20", 19), ("body:2", "21", 20), ("body:2", "10", 9), ("body:2", "15", 14), ("body:2", "9", 8), ("body:2", "5", 4), ("body:2", "3", 2), ("body:5", "3", 2), ("body:11", "13", 12), ("body:13", "15", 14), ("body:16", "13", 12), ("body:19", "18", 17), ("body:19", "24", 23), ("body:20", "13", 12), ("body:20", "15", 14), ("body:20", "18", 17), ("body:23", "22", 21), ("body:24", "29", 28), ("body:25", "20", 19), ("body:38", "22", 21), ("body:39", "38", 37), ("body:45", "13", 12)]
def instr_687_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXII-2012", 348), ("body:7", "ACT-V-1908", 108), ("body:14", "ORD-XIX-2001", 866), ("body:25", "ACT-XXIX-1976", 803), ("body:37", "ACT-XXIX-1976", 803), ("body:37", "ACT-XXIX-1976", 803)]
def instr_687_defRefs : List (String × String × Nat) :=
  [("body:20", "essentially derived variety", 8), ("body:20", "essentially derived variety", 8)]
def instr_687 : Instr :=
  { code := "ACT-L-2016",
    title := "Plant Breeders´ Rights Act, 2016",
    year := 2016,
    sections := instr_687_sections,
    defs := instr_687_defs,
    internalRefs := instr_687_internalRefs,
    externalRefs := instr_687_externalRefs,
    defRefs := instr_687_defRefs }
theorem instr_687_internal : internalFaults instr_687 = [] := by decide +kernel
theorem instr_687_omitted : omittedRefFaults instr_687 = [] := by decide +kernel
theorem instr_687_external : externalFaults statuteIndex instr_687 = [] := by decide +kernel
theorem instr_687_defrefs : defRefFaults instr_687 = [] := by decide +kernel

-- ACT-XII-1919: Poisons Act, 1919
def instr_688_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := true, subs := [] }]
def instr_688_defs : List String :=
  []
def instr_688_internalRefs : List (String × String × Nat) :=
  [("body:6", "2", 1), ("body:6", "3", 2), ("body:6", "3", 2), ("body:8", "3", 2), ("body:9", "3", 2)]
def instr_688_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 109)]
def instr_688_defRefs : List (String × String × Nat) :=
  []
def instr_688 : Instr :=
  { code := "ACT-XII-1919",
    title := "Poisons Act, 1919",
    year := 1919,
    sections := instr_688_sections,
    defs := instr_688_defs,
    internalRefs := instr_688_internalRefs,
    externalRefs := instr_688_externalRefs,
    defRefs := instr_688_defRefs }
theorem instr_688_internal : internalFaults instr_688 = [] := by decide +kernel
theorem instr_688_omitted : omittedRefFaults instr_688 = [] := by decide +kernel
theorem instr_688_external : externalFaults statuteIndex instr_688 = [] := by decide +kernel
theorem instr_688_defrefs : defRefFaults instr_688 = [] := by decide +kernel

-- ACT-XXII-1922: Police (Incitement to Disaffection) Act, 1922
def instr_689_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:member of a police-force"] },
   { ctx := "body", label := "3", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_689_defs : List String :=
  ["member of a police-force"]
def instr_689_internalRefs : List (String × String × Nat) :=
  [("body:6", "2", 1)]
def instr_689_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-V-1898", 109), ("body:6", "V The Police Act, 1861", 962), ("body:6", "III The Police Act, 1888", 962), ("body:6", "V The Bengal Military Police Act, 1892", 962), ("body:6", "Bombay District Police Act, 1890", 962), ("body:6", "II The Eastern Frontier Rifles (Bengal Battalion) Act, 1920", 962)]
def instr_689_defRefs : List (String × String × Nat) :=
  []
def instr_689 : Instr :=
  { code := "ACT-XXII-1922",
    title := "Police (Incitement to Disaffection) Act, 1922",
    year := 1922,
    sections := instr_689_sections,
    defs := instr_689_defs,
    internalRefs := instr_689_internalRefs,
    externalRefs := instr_689_externalRefs,
    defRefs := instr_689_defRefs }
theorem instr_689_internal : internalFaults instr_689 = [] := by decide +kernel
theorem instr_689_omitted : omittedRefFaults instr_689 = [] := by decide +kernel
theorem instr_689_external : externalFaults statuteIndex instr_689 = [("body:6", "V The Police Act, 1861"), ("body:6", "III The Police Act, 1888"), ("body:6", "V The Bengal Military Police Act, 1892"), ("body:6", "Bombay District Police Act, 1890"), ("body:6", "II The Eastern Frontier Rifles (Bengal Battalion) Act, 1920")] := by decide +kernel
theorem instr_689_defrefs : defRefFaults instr_689 = [] := by decide +kernel

-- ACT-V-1861: Police Act 1861
def instr_690_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := true, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "30A", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := [] },
   { ctx := "body", label := "32", omitted := false, subs := [] },
   { ctx := "body", label := "33A", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "34A", omitted := false, subs := [] },
   { ctx := "body", label := "34B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := true, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := true, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(3A)", "ss:(3B)", "ss:(4)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "54A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "55A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] }]
def instr_690_defs : List String :=
  []
def instr_690_internalRefs : List (String × String × Nat) :=
  [("body:8", "4", 2), ("body:27", "26", 52), ("body:32", "30", 18), ("body:32", "30A", 19), ("body:32", "31", 20), ("body:34A", "33", 52), ("body:34A", "33A", 22), ("body:34B", "34", 23), ("body:34B", "34", 23), ("body:37", "34", 23), ("body:48", "50", 41), ("body:50", "48", 39), ("body:52", "50", 41), ("body:52", "48", 39), ("body:52", "58", 51), ("body:54", "50", 41), ("body:54", "51", 42)]
def instr_690_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-V-1898", 109), ("body:37", "ACT-XLV-1860", 652), ("body:37", "ACT-V-1898", 109), ("body:55", "ACT-V-1898", 109)]
def instr_690_defRefs : List (String × String × Nat) :=
  []
def instr_690 : Instr :=
  { code := "ACT-V-1861",
    title := "Police Act 1861",
    year := 1861,
    sections := instr_690_sections,
    defs := instr_690_defs,
    internalRefs := instr_690_internalRefs,
    externalRefs := instr_690_externalRefs,
    defRefs := instr_690_defRefs }
theorem instr_690_internal : internalFaults instr_690 = [("body:27", "26"), ("body:34A", "33")] := by decide +kernel
theorem instr_690_omitted : omittedRefFaults instr_690 = [] := by decide +kernel
theorem instr_690_external : externalFaults statuteIndex instr_690 = [] := by decide +kernel
theorem instr_690_defrefs : defRefFaults instr_690 = [] := by decide +kernel

-- ACT-III-1888: Police Act, 1888
def instr_691_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] }]
def instr_691_defs : List String :=
  []
def instr_691_internalRefs : List (String × String × Nat) :=
  []
def instr_691_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1861", 689)]
def instr_691_defRefs : List (String × String × Nat) :=
  []
def instr_691 : Instr :=
  { code := "ACT-III-1888",
    title := "Police Act, 1888",
    year := 1888,
    sections := instr_691_sections,
    defs := instr_691_defs,
    internalRefs := instr_691_internalRefs,
    externalRefs := instr_691_externalRefs,
    defRefs := instr_691_defRefs }
theorem instr_691_internal : internalFaults instr_691 = [] := by decide +kernel
theorem instr_691_omitted : omittedRefFaults instr_691 = [] := by decide +kernel
theorem instr_691_external : externalFaults statuteIndex instr_691 = [] := by decide +kernel
theorem instr_691_defrefs : defRefFaults instr_691 = [] := by decide +kernel

-- PO-22-2002: Police Order, 2002
def instr_692_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(a)", "cl:(b)", "cl:(xv)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxvi)", "ss:(2)", "def:Administration", "def:Capital City Police Officer", "def:City Police Officer", "def:Code", "def:Commission", "def:District", "def:District Police Officer", "def:Federal Law Enforcement Agencies", "def:General Police Area", "def:Government", "def:Head of District Police", "def:junior ranks", "def:person", "def:Place", "def:place of public amusement", "def:place of public entertainment", "def:Provincial Police Officer", "def:Police Officer", "def:Police or Police Establishment", "def:prescribed", "def:property", "def:public place", "def:rules", "def:schedule", "def:senior ranks", "def:street", "def:vehicle"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov", "ss:(6)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := [] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "prov", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(iii)", "cl:(j)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["cl:(a)", "prov", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(iii)", "cl:(j)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "66", omitted := false, subs := [] },
   { ctx := "body", label := "67", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "68", omitted := false, subs := ["cl:(a)", "prov", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(iii)", "cl:(j)"] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "70", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "73", omitted := false, subs := [] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "75", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "76", omitted := false, subs := [] },
   { ctx := "body", label := "77", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "78", omitted := false, subs := [] },
   { ctx := "body", label := "79", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "80", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "scl:(i)", "scl:(ii)", "cl:(g)", "cl:(h)", "scl:(iii)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)"] },
   { ctx := "body", label := "81", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "82", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "83", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "84", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "85", omitted := false, subs := [] },
   { ctx := "body", label := "86", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "87", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "88", omitted := false, subs := [] },
   { ctx := "body", label := "89", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "90", omitted := false, subs := [] },
   { ctx := "body", label := "91", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "92", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "scl:(i)", "scl:(ii)", "cl:(e)", "cl:(f)", "cl:(g)", "scl:(iii)", "cl:(h)", "cl:(j)", "cl:(k)", "cl:(m)", "cl:(n)"] },
   { ctx := "body", label := "93", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "94", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)"] },
   { ctx := "body", label := "95", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "96", omitted := false, subs := [] },
   { ctx := "body", label := "97", omitted := false, subs := [] },
   { ctx := "body", label := "98", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "99", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "100", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "ss:(1)"] },
   { ctx := "body", label := "101", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "102", omitted := false, subs := [] },
   { ctx := "body", label := "103", omitted := false, subs := [] },
   { ctx := "body", label := "104", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "105", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "106", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)"] },
   { ctx := "body", label := "107", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "108", omitted := false, subs := [] },
   { ctx := "body", label := "109", omitted := false, subs := [] },
   { ctx := "body", label := "110", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "111", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(2)"] },
   { ctx := "body", label := "112", omitted := false, subs := [] },
   { ctx := "body", label := "113", omitted := false, subs := [] },
   { ctx := "body", label := "114", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "115", omitted := false, subs := [] },
   { ctx := "body", label := "116", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)"] },
   { ctx := "body", label := "117", omitted := false, subs := [] },
   { ctx := "body", label := "118", omitted := false, subs := [] },
   { ctx := "body", label := "119", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(c)"] },
   { ctx := "body", label := "120", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "121", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "122", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "123", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "124", omitted := false, subs := [] },
   { ctx := "body", label := "125", omitted := false, subs := [] },
   { ctx := "body", label := "126", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "127", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "128", omitted := false, subs := [] },
   { ctx := "body", label := "129", omitted := false, subs := [] },
   { ctx := "body", label := "130", omitted := false, subs := [] },
   { ctx := "body", label := "131", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl"] },
   { ctx := "body", label := "132", omitted := false, subs := [] },
   { ctx := "body", label := "133", omitted := false, subs := [] },
   { ctx := "body", label := "134", omitted := false, subs := [] },
   { ctx := "body", label := "135", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "136", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "137", omitted := false, subs := [] },
   { ctx := "body", label := "138", omitted := false, subs := [] },
   { ctx := "body", label := "139", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "140", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "141", omitted := false, subs := [] },
   { ctx := "body", label := "142", omitted := false, subs := [] },
   { ctx := "body", label := "143", omitted := false, subs := [] },
   { ctx := "body", label := "144", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "145", omitted := false, subs := [] },
   { ctx := "body", label := "146", omitted := false, subs := [] },
   { ctx := "body", label := "147", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "148", omitted := false, subs := [] },
   { ctx := "body", label := "149", omitted := false, subs := [] },
   { ctx := "body", label := "150", omitted := false, subs := [] },
   { ctx := "body", label := "151", omitted := false, subs := [] },
   { ctx := "body", label := "152", omitted := false, subs := [] },
   { ctx := "body", label := "153", omitted := false, subs := [] },
   { ctx := "body", label := "154", omitted := false, subs := [] },
   { ctx := "body", label := "155", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)"] },
   { ctx := "body", label := "156", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "157", omitted := false, subs := [] },
   { ctx := "body", label := "158", omitted := false, subs := [] },
   { ctx := "body", label := "159", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "160", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "161", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "162", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "163", omitted := false, subs := [] },
   { ctx := "body", label := "164", omitted := false, subs := [] },
   { ctx := "body", label := "165", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "166", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "167", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "168", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "169", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "cl:(c)"] },
   { ctx := "body", label := "170", omitted := false, subs := [] },
   { ctx := "body", label := "171", omitted := false, subs := [] },
   { ctx := "body", label := "172", omitted := false, subs := [] },
   { ctx := "body", label := "173", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "174", omitted := false, subs := [] },
   { ctx := "body", label := "175", omitted := false, subs := [] },
   { ctx := "body", label := "176", omitted := false, subs := [] },
   { ctx := "body", label := "177", omitted := false, subs := [] },
   { ctx := "body", label := "178", omitted := false, subs := [] },
   { ctx := "body", label := "179", omitted := false, subs := [] },
   { ctx := "body", label := "180", omitted := false, subs := [] },
   { ctx := "body", label := "181", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "182", omitted := false, subs := [] },
   { ctx := "body", label := "183", omitted := false, subs := [] },
   { ctx := "body", label := "184", omitted := false, subs := [] },
   { ctx := "body", label := "185", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "186", omitted := false, subs := [] },
   { ctx := "body", label := "187", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)"] },
   { ctx := "sch1", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] }]
def instr_692_defs : List String :=
  ["Administration", "Capital City Police Officer", "City Police Officer", "Code", "Commission", "District", "District Police Officer", "Federal Law Enforcement Agencies", "General Police Area", "Government", "Head of District Police", "junior ranks", "person", "Place", "place of public amusement", "place of public entertainment", "Provincial Police Officer", "Police Officer", "Police or Police Establishment", "prescribed", "property", "public place", "rules", "schedule", "senior ranks", "street", "vehicle"]
def instr_692_internalRefs : List (String × String × Nat) :=
  []
def instr_692_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:18", "ACT-XLV-1860", 652), ("body:173", "ACT-V-1908", 108), ("body:173", "ACT-V-1908", 108), ("body:185", "ACT-V-1861", 689)]
def instr_692_defRefs : List (String × String × Nat) :=
  []
def instr_692 : Instr :=
  { code := "PO-22-2002",
    title := "Police Order, 2002",
    year := 2002,
    sections := instr_692_sections,
    defs := instr_692_defs,
    internalRefs := instr_692_internalRefs,
    externalRefs := instr_692_externalRefs,
    defRefs := instr_692_defRefs }
theorem instr_692_internal : internalFaults instr_692 = [] := by decide +kernel
theorem instr_692_omitted : omittedRefFaults instr_692 = [] := by decide +kernel
theorem instr_692_external : externalFaults statuteIndex instr_692 = [] := by decide +kernel
theorem instr_692_defrefs : defRefFaults instr_692 = [] := by decide +kernel

-- ORD-XIV-1981: Population Welfare Planning Programme (Appointment and Temination of Service) Ordinance, 1981
def instr_693_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "def:appointing authority", "def:Board", "def:Commission", "def:Council", "def:Departmental Selection Committee", "def:Employee", "def:Population Programme", "def:Prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_693_defs : List String :=
  ["appointing authority", "Board", "Commission", "Council", "Departmental Selection Committee", "Employee", "Population Programme", "Prescribed"]
def instr_693_internalRefs : List (String × String × Nat) :=
  [("body:3", "4", 3), ("body:5", "4", 3), ("body:6", "3", 2), ("body:7", "6", 5), ("body:8", "3", 2), ("body:9", "3", 2)]
def instr_693_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 102), ("body:4", "ORD-XLV-1977", 257), ("body:4", "ACT-LXXI-1973", 102), ("body:5", "ACT-LXXI-1973", 102), ("body:9", "ACT-LXXI-1973", 102)]
def instr_693_defRefs : List (String × String × Nat) :=
  []
def instr_693 : Instr :=
  { code := "ORD-XIV-1981",
    title := "Population Welfare Planning Programme (Appointment and Temination of Service) Ordinance, 1981",
    year := 1981,
    sections := instr_693_sections,
    defs := instr_693_defs,
    internalRefs := instr_693_internalRefs,
    externalRefs := instr_693_externalRefs,
    defRefs := instr_693_defRefs }
theorem instr_693_internal : internalFaults instr_693 = [] := by decide +kernel
theorem instr_693_omitted : omittedRefFaults instr_693 = [] := by decide +kernel
theorem instr_693_external : externalFaults statuteIndex instr_693 = [] := by decide +kernel
theorem instr_693_defrefs : defRefFaults instr_693 = [] := by decide +kernel

-- ORD-IX-1962: Port Authorities Lands And Buildings (Recovery Of Possession) Ordinance, 1962
def instr_694_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "def:allotment", "def:Authorized Officer", "def:land or building", "def:major port", "def:port authority", "def:prescribed", "def:unauthorized occupant"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] }]
def instr_694_defs : List String :=
  ["allotment", "Authorized Officer", "land or building", "major port", "port authority", "prescribed", "unauthorized occupant"]
def instr_694_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:4", "5", 4), ("body:5", "4", 3), ("body:6", "3", 2), ("body:6", "4", 3), ("body:7", "3", 2), ("body:7", "4", 3)]
def instr_694_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 875), ("body:2", "ACT-XV-1908", 695)]
def instr_694_defRefs : List (String × String × Nat) :=
  []
def instr_694 : Instr :=
  { code := "ORD-IX-1962",
    title := "Port Authorities Lands And Buildings (Recovery Of Possession) Ordinance, 1962",
    year := 1962,
    sections := instr_694_sections,
    defs := instr_694_defs,
    internalRefs := instr_694_internalRefs,
    externalRefs := instr_694_externalRefs,
    defRefs := instr_694_defRefs }
theorem instr_694_internal : internalFaults instr_694 = [] := by decide +kernel
theorem instr_694_omitted : omittedRefFaults instr_694 = [] := by decide +kernel
theorem instr_694_external : externalFaults statuteIndex instr_694 = [] := by decide +kernel
theorem instr_694_defrefs : defRefFaults instr_694 = [] := by decide +kernel

-- ACT-XLIII-1973: Port Qasim Authority (PQA) Act, 1973
def instr_695_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "def:agency", "def:Authority", "def:building", "def:Board", "def:Chairman", "def:Deputy Commissioner", "def:division concerned", "def:goods", "def:high-water mark", "def:land", "def:local body", "def:market value", "def:member", "def:port area", "def:regulations", "def:rules", "def:scheme"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "prov", "cl:(k)", "cl:(l)", "ss:(3)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "ss:(4)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["prov", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "29", omitted := false, subs := [] },
   { ctx := "body", label := "30", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "46", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "ss:(2)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)"] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "56A", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "60A", omitted := false, subs := [] },
   { ctx := "body", label := "61", omitted := false, subs := [] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "71A", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "71B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "71C", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "72", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] }]
def instr_695_defs : List String :=
  ["agency", "Authority", "building", "Board", "Chairman", "Deputy Commissioner", "division concerned", "goods", "high-water mark", "land", "local body", "market value", "member", "port area", "regulations", "rules", "scheme"]
def instr_695_internalRefs : List (String × String × Nat) :=
  [("body:2", "4", 3), ("body:2", "6", 5), ("body:12", "11", 10), ("body:13", "11", 10), ("body:14", "13", 12), ("body:19", "15", 14), ("body:20", "19", 18), ("body:23", "15", 14), ("body:23", "16", 15), ("body:23", "17", 16), ("body:23", "18", 17), ("body:23", "19", 18), ("body:23", "20", 19), ("body:23", "21", 20), ("body:23", "22", 21), ("body:25", "26", 25), ("body:30", "11", 10), ("body:36", "35", 34), ("body:38", "37", 36), ("body:39", "35", 34), ("body:40", "39", 38), ("body:41", "42", 41), ("body:41", "43", 42), ("body:44", "40", 39), ("body:45", "39", 38), ("body:49", "48", 47), ("body:49", "48", 47), ("body:60", "25", 24)]
def instr_695_externalRefs : List (String × String × Nat) :=
  [("body:13", "Companies Ordinance, 1984", 962), ("body:13", "ACT-XV-1908", 695), ("body:24", "ACT-XV-1908", 695), ("body:25", "ACT-XV-1908", 695), ("body:49", "ACT-V-1908", 108), ("body:49", "ACT-V-1898", 109), ("body:49", "ACT-XLV-1860", 652), ("body:52", "ACT-XLV-1860", 652), ("body:55", "ACT-XV-1908", 695), ("body:57", "ORD-X-1961", 87), ("body:59", "ACT-XLV-1860", 652)]
def instr_695_defRefs : List (String × String × Nat) :=
  []
def instr_695 : Instr :=
  { code := "ACT-XLIII-1973",
    title := "Port Qasim Authority (PQA) Act, 1973",
    year := 1973,
    sections := instr_695_sections,
    defs := instr_695_defs,
    internalRefs := instr_695_internalRefs,
    externalRefs := instr_695_externalRefs,
    defRefs := instr_695_defRefs }
theorem instr_695_internal : internalFaults instr_695 = [] := by decide +kernel
theorem instr_695_omitted : omittedRefFaults instr_695 = [] := by decide +kernel
theorem instr_695_external : externalFaults statuteIndex instr_695 = [("body:13", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_695_defrefs : defRefFaults instr_695 = [] := by decide +kernel

-- ACT-XV-1908: Ports Act, 1908
def instr_696_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "def:Magistrate", "def:pilot", "def:port", "def:ton", "def:vessel", "def:major port"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(ee)", "cl:(eee)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(jj)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "cl:(q)", "ss:(2)", "prov", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(5)", "cl:(d)", "cl:(e)", "ss:(6)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := [] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := [] },
   { ctx := "body", label := "59", omitted := false, subs := [] },
   { ctx := "body", label := "60", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "63", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "64", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "65", omitted := false, subs := [] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := [] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "68A", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "68B", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := true, subs := [] },
   { ctx := "sch1", label := "partII", omitted := true, subs := [] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partV", omitted := true, subs := [] }]
def instr_696_defs : List String :=
  ["Magistrate", "pilot", "port", "ton", "vessel", "major port"]
def instr_696_internalRefs : List (String × String × Nat) :=
  [("body:1", "31", 30), ("body:1", "32", 31), ("body:3", "17", 16), ("body:4", "31", 30), ("body:4", "32", 31), ("body:4", "31", 30), ("body:4", "32", 31), ("body:8", "6", 5), ("body:21", "6", 5), ("body:34", "36", 35), ("body:36", "14", 13), ("body:37", "34", 33), ("body:44", "42", 41), ("body:44", "42", 41), ("body:44", "59", 58), ("body:45", "43", 42), ("body:45", "44", 43), ("body:49", "36", 35), ("body:50", "36", 35), ("body:64", "10", 9), ("body:64", "21", 20), ("body:64", "10", 9), ("body:64", "21", 20), ("body:64", "55", 54), ("body:64", "57", 56), ("body:64", "21", 20), ("body:68B", "68A", 68)]
def instr_696_externalRefs : List (String × String × Nat) :=
  [("body:1", "(for the Regulation of Ports and Port-dues) or to the Indian Ports Act, 1875", 962), ("body:1", "Indian Ports Act, 1889", 962), ("body:3", "ACT-V-1898", 109), ("body:6", "Indian Ports Act, 1889", 962), ("body:17", "Merchant Shipping Act, 1923", 962), ("body:41", "Registration of Ships Act, 1841", 962), ("body:41", "Registration of Ships Act, 1841", 962), ("body:43", "Merchant Shipping Act, 1894", 962), ("body:62", "Merchant Shipping Act, 1894", 962), ("body:63", "Merchant Shipping Act, 1894", 962)]
def instr_696_defRefs : List (String × String × Nat) :=
  []
def instr_696 : Instr :=
  { code := "ACT-XV-1908",
    title := "Ports Act, 1908",
    year := 1908,
    sections := instr_696_sections,
    defs := instr_696_defs,
    internalRefs := instr_696_internalRefs,
    externalRefs := instr_696_externalRefs,
    defRefs := instr_696_defRefs }
theorem instr_696_internal : internalFaults instr_696 = [] := by decide +kernel
theorem instr_696_omitted : omittedRefFaults instr_696 = [] := by decide +kernel
theorem instr_696_external : externalFaults statuteIndex instr_696 = [("body:1", "(for the Regulation of Ports and Port-dues) or to the Indian Ports Act, 1875"), ("body:1", "Indian Ports Act, 1889"), ("body:6", "Indian Ports Act, 1889"), ("body:17", "Merchant Shipping Act, 1923"), ("body:41", "Registration of Ships Act, 1841"), ("body:41", "Registration of Ships Act, 1841"), ("body:43", "Merchant Shipping Act, 1894"), ("body:62", "Merchant Shipping Act, 1894"), ("body:63", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_696_defrefs : defRefFaults instr_696 = [] := by decide +kernel

-- ACT-VI-1898: Post Office Act, 1898
def instr_697_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "prov", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "cl:(k)", "def:Director General", "def:mail bag", "def:mail ship", "def:officer of the Post Office", "def:postage", "def:postage stamp", "def:post office", "def:postal article", "def:Post Master General", "def:Post Office"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(3)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)", "prov", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "24A", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := [] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "expl"] },
   { ctx := "body", label := "27A", omitted := false, subs := [] },
   { ctx := "body", label := "27B", omitted := false, subs := ["cl:(l)", "cl:(a)", "scl:(ii)", "cl:(b)", "ss:(2)", "ss:(3)", "prov", "ss:(4)"] },
   { ctx := "body", label := "27C", omitted := false, subs := [] },
   { ctx := "body", label := "27D", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "33", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "34", omitted := false, subs := ["prov", "expl"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["cl:(a)", "cl:(b)", "prov", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "49", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "50", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "54", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "55", omitted := false, subs := [] },
   { ctx := "body", label := "56", omitted := false, subs := [] },
   { ctx := "body", label := "57", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "58", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "59", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "60", omitted := false, subs := ["cl:(a)", "ss:(3)", "cl:(b)"] },
   { ctx := "body", label := "61", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "62", omitted := false, subs := [] },
   { ctx := "body", label := "63", omitted := false, subs := [] },
   { ctx := "body", label := "64", omitted := false, subs := [] },
   { ctx := "body", label := "65", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "66", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "67", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "68", omitted := false, subs := [] },
   { ctx := "body", label := "69", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "70", omitted := false, subs := [] },
   { ctx := "body", label := "71", omitted := false, subs := [] },
   { ctx := "body", label := "72", omitted := false, subs := ["cl:(b)"] },
   { ctx := "body", label := "73", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "74", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "75", omitted := false, subs := [] },
   { ctx := "body", label := "76", omitted := true, subs := [] },
   { ctx := "body", label := "77", omitted := true, subs := [] }]
def instr_697_defs : List String :=
  ["Director General", "mail bag", "mail ship", "officer of the Post Office", "postage", "postage stamp", "post office", "postal article", "Post Master General", "Post Office"]
def instr_697_internalRefs : List (String × String × Nat) :=
  [("body:4", "5", 4), ("body:16", "16", 15), ("body:23", "20", 18), ("body:23", "21", 19), ("body:23", "19", 17), ("body:23", "20", 18), ("body:27C", "27B", 28), ("body:27D", "27B", 28), ("body:32", "30", 33), ("body:38", "37", 40), ("body:41", "4", 3), ("body:44", "43", 46), ("body:58", "4", 3), ("body:58", "4", 3), ("body:59", "5", 4), ("body:59", "5", 4), ("body:60", "16", 15), ("body:60", "16", 15), ("body:60", "16", 15), ("body:61", "19", 17), ("body:61", "20", 18), ("body:61", "19", 17), ("body:61", "20", 18), ("body:61", "19", 17), ("body:61", "20", 18), ("body:65", "40", 43), ("body:65", "41", 44), ("body:65", "40", 43), ("body:65", "41", 44), ("body:66", "4", 3), ("body:72", "51", 54), ("body:72", "53", 56), ("body:72", "54", 57)]
def instr_697_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 652), ("body:16", "ACT-XLV-1860", 652), ("body:24A", "ACT-IV-1969", 150), ("body:25", "ACT-IV-1969", 150), ("body:27A", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27B", "ACT-XLV-1860", 652), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27C", "ACT-V-1898", 109), ("body:57", "ACT-V-1898", 109), ("body:67", "ACT-V-1898", 109)]
def instr_697_defRefs : List (String × String × Nat) :=
  []
def instr_697 : Instr :=
  { code := "ACT-VI-1898",
    title := "Post Office Act, 1898",
    year := 1898,
    sections := instr_697_sections,
    defs := instr_697_defs,
    internalRefs := instr_697_internalRefs,
    externalRefs := instr_697_externalRefs,
    defRefs := instr_697_defRefs }
theorem instr_697_internal : internalFaults instr_697 = [] := by decide +kernel
theorem instr_697_omitted : omittedRefFaults instr_697 = [] := by decide +kernel
theorem instr_697_external : externalFaults statuteIndex instr_697 = [("body:27A", "West Pakistan Press and Publications Ordinance, 1963"), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963"), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963")] := by decide +kernel
theorem instr_697_defrefs : defRefFaults instr_697 = [] := by decide +kernel

-- ORD-XLII-1944: Post Office National Savings Certificates Ordinance, 1944
def instr_698_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:minor", "def:savings certificate", "def:transfer"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "ss:(3)"] }]
def instr_698_defs : List String :=
  ["minor", "savings certificate", "transfer"]
def instr_698_internalRefs : List (String × String × Nat) :=
  [("body:2", "1", 0), ("body:5", "1", 0), ("body:6", "1", 0)]
def instr_698_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 439), ("body:4", "ACT-V-1873", 298)]
def instr_698_defRefs : List (String × String × Nat) :=
  []
def instr_698 : Instr :=
  { code := "ORD-XLII-1944",
    title := "Post Office National Savings Certificates Ordinance, 1944",
    year := 1944,
    sections := instr_698_sections,
    defs := instr_698_defs,
    internalRefs := instr_698_internalRefs,
    externalRefs := instr_698_externalRefs,
    defRefs := instr_698_defRefs }
theorem instr_698_internal : internalFaults instr_698 = [] := by decide +kernel
theorem instr_698_omitted : omittedRefFaults instr_698 = [] := by decide +kernel
theorem instr_698_external : externalFaults statuteIndex instr_698 = [] := by decide +kernel
theorem instr_698_defrefs : defRefFaults instr_698 = [] := by decide +kernel

-- ORD-LIX-1959: Power Alcohol Ordinance, 1959
def instr_699_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "def:molasses", "def:petrol", "def:power alcohol"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] }]
def instr_699_defs : List String :=
  ["molasses", "petrol", "power alcohol"]
def instr_699_internalRefs : List (String × String × Nat) :=
  [("body:1", "2", 1), ("body:6", "3", 2), ("body:6", "5", 4)]
def instr_699_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-1934", 682)]
def instr_699_defRefs : List (String × String × Nat) :=
  []
def instr_699 : Instr :=
  { code := "ORD-LIX-1959",
    title := "Power Alcohol Ordinance, 1959",
    year := 1959,
    sections := instr_699_sections,
    defs := instr_699_defs,
    internalRefs := instr_699_internalRefs,
    externalRefs := instr_699_externalRefs,
    defRefs := instr_699_defRefs }
theorem instr_699_internal : internalFaults instr_699 = [] := by decide +kernel
theorem instr_699_omitted : omittedRefFaults instr_699 = [] := by decide +kernel
theorem instr_699_external : externalFaults statuteIndex instr_699 = [] := by decide +kernel
theorem instr_699_defrefs : defRefFaults instr_699 = [] := by decide +kernel

-- ACT-VII-1882: Powers-of-Attorney Act, 1882
def instr_700_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := [] },
   { ctx := "body", label := "2", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] }]
def instr_700_defs : List String :=
  []
def instr_700_internalRefs : List (String × String × Nat) :=
  []
def instr_700_externalRefs : List (String × String × Nat) :=
  []
def instr_700_defRefs : List (String × String × Nat) :=
  []
def instr_700 : Instr :=
  { code := "ACT-VII-1882",
    title := "Powers-of-Attorney Act, 1882",
    year := 1882,
    sections := instr_700_sections,
    defs := instr_700_defs,
    internalRefs := instr_700_internalRefs,
    externalRefs := instr_700_externalRefs,
    defRefs := instr_700_defRefs }
theorem instr_700_internal : internalFaults instr_700 = [] := by decide +kernel
theorem instr_700_omitted : omittedRefFaults instr_700 = [] := by decide +kernel
theorem instr_700_external : externalFaults statuteIndex instr_700 = [] := by decide +kernel
theorem instr_700_defrefs : defRefFaults instr_700 = [] := by decide +kernel

-- ACT-VII-2004: President to hold Another Office Act, 2004
def instr_701_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["prov"] }]
def instr_701_defs : List String :=
  []
def instr_701_internalRefs : List (String × String × Nat) :=
  []
def instr_701_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_701_defRefs : List (String × String × Nat) :=
  []
def instr_701 : Instr :=
  { code := "ACT-VII-2004",
    title := "President to hold Another Office Act, 2004",
    year := 2004,
    sections := instr_701_sections,
    defs := instr_701_defs,
    internalRefs := instr_701_internalRefs,
    externalRefs := instr_701_externalRefs,
    defRefs := instr_701_defRefs }
theorem instr_701_internal : internalFaults instr_701 = [] := by decide +kernel
theorem instr_701_omitted : omittedRefFaults instr_701 = [] := by decide +kernel
theorem instr_701_external : externalFaults statuteIndex instr_701 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_701_defrefs : defRefFaults instr_701 = [] := by decide +kernel

-- ACT-IX-1975: President's Pension Act, 1974
def instr_702_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := true, subs := [] }]
def instr_702_defs : List String :=
  []
def instr_702_internalRefs : List (String × String × Nat) :=
  []
def instr_702_externalRefs : List (String × String × Nat) :=
  []
def instr_702_defRefs : List (String × String × Nat) :=
  []
def instr_702 : Instr :=
  { code := "ACT-IX-1975",
    title := "President's Pension Act, 1974",
    year := 1974,
    sections := instr_702_sections,
    defs := instr_702_defs,
    internalRefs := instr_702_internalRefs,
    externalRefs := instr_702_externalRefs,
    defRefs := instr_702_defRefs }
theorem instr_702_internal : internalFaults instr_702 = [] := by decide +kernel
theorem instr_702_omitted : omittedRefFaults instr_702 = [] := by decide +kernel
theorem instr_702_external : externalFaults statuteIndex instr_702 = [] := by decide +kernel
theorem instr_702_defrefs : defRefFaults instr_702 = [] := by decide +kernel

-- ACT-LVIII-1975: President's Salary, Allowances and Privileges Act, 1975
def instr_703_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "def:family of the President", "def:furniture", "def:Government", "def:aircraft", "def:official residence", "def:prescribed", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "16A", omitted := true, subs := [] },
   { ctx := "body", label := "17", omitted := true, subs := [] }]
def instr_703_defs : List String :=
  ["family of the President", "furniture", "Government", "aircraft", "official residence", "prescribed", "year"]
def instr_703_internalRefs : List (String × String × Nat) :=
  []
def instr_703_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_703_defRefs : List (String × String × Nat) :=
  []
def instr_703 : Instr :=
  { code := "ACT-LVIII-1975",
    title := "President's Salary, Allowances and Privileges Act, 1975",
    year := 1975,
    sections := instr_703_sections,
    defs := instr_703_defs,
    internalRefs := instr_703_internalRefs,
    externalRefs := instr_703_externalRefs,
    defRefs := instr_703_defRefs }
theorem instr_703_internal : internalFaults instr_703 = [] := by decide +kernel
theorem instr_703_omitted : omittedRefFaults instr_703 = [] := by decide +kernel
theorem instr_703_external : externalFaults statuteIndex instr_703 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_703_defrefs : defRefFaults instr_703 = [] := by decide +kernel

-- ORD-XCVII-2002: Press Council of Pakistan Ordinance, 2002
def instr_704_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "def:Chairman", "def:Commission", "def:Council", "def:document", "def:editor", "def:Government", "def:journalist", "def:member", "def:newspaper", "def:news agency", "def:prescribed", "def:publisher", "def:Registrar"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "prov", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(11)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "20", omitted := false, subs := [] },
   { ctx := "body", label := "21", omitted := false, subs := [] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["ss:(1)"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] }]
def instr_704_defs : List String :=
  ["Chairman", "Commission", "Council", "document", "editor", "Government", "journalist", "member", "newspaper", "news agency", "prescribed", "publisher", "Registrar"]
def instr_704_internalRefs : List (String × String × Nat) :=
  [("body:2", "9", 8), ("body:2", "3", 2), ("body:7", "6", 5), ("body:7", "6", 5), ("body:7", "6", 5), ("body:20", "5", 4)]
def instr_704_externalRefs : List (String × String × Nat) :=
  [("body:5", "ORD-X-1961", 87), ("body:21", "ACT-XLV-1860", 652)]
def instr_704_defRefs : List (String × String × Nat) :=
  []
def instr_704 : Instr :=
  { code := "ORD-XCVII-2002",
    title := "Press Council of Pakistan Ordinance, 2002",
    year := 2002,
    sections := instr_704_sections,
    defs := instr_704_defs,
    internalRefs := instr_704_internalRefs,
    externalRefs := instr_704_externalRefs,
    defRefs := instr_704_defRefs }
theorem instr_704_internal : internalFaults instr_704 = [] := by decide +kernel
theorem instr_704_omitted : omittedRefFaults instr_704 = [] := by decide +kernel
theorem instr_704_external : externalFaults statuteIndex instr_704 = [] := by decide +kernel
theorem instr_704_defrefs : defRefFaults instr_704 = [] := by decide +kernel

-- ORD-XCVIII-2002: Press Newspapers, News Agencies and Books Registration Ordinance, 2002
def instr_705_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)", "cl:(w)", "def:authenticated declaration", "def:book", "def:editor", "def:form", "def:Federal Government", "def:Government", "def:newspaper", "def:news-sheet", "def:paper", "def:prescribed", "def:printer", "def:printing press", "def:Press Registrar", "def:printed", "def:Province", "def:publisher", "def:Page In-charge", "def:Register", "def:rules", "def:unauthorised newspaper", "def:unauthorised news-sheet", "def:unauthorised press", "def:unauthorised news agency"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "ss:(4)", "ss:(5)", "ss:(6)", "prov"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "9", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(3)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(4)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "19", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["cl:(a)", "cl:(b)", "ss:(2)"] },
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
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := [] },
   { ctx := "body", label := "40", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "44", omitted := false, subs := [] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "sch1", label := "1", omitted := false, subs := [] },
   { ctx := "sch1", label := "2", omitted := false, subs := [] },
   { ctx := "sch1", label := "3", omitted := false, subs := [] }]
def instr_705_defs : List String :=
  ["authenticated declaration", "book", "editor", "form", "Federal Government", "Government", "newspaper", "news-sheet", "paper", "prescribed", "printer", "printing press", "Press Registrar", "printed", "Province", "publisher", "Page In-charge", "Register", "rules", "unauthorised newspaper", "unauthorised news-sheet", "unauthorised press", "unauthorised news agency"]
def instr_705_internalRefs : List (String × String × Nat) :=
  [("body:2", "6", 5), ("body:2", "10", 9), ("body:2", "6", 5), ("body:2", "6", 5), ("body:2", "39", 38), ("body:2", "6", 5), ("body:2", "40", 39), ("body:2", "6", 5), ("body:2", "4", 3), ("body:2", "6", 5), ("body:5", "3", 2), ("body:7", "6", 5), ("body:8", "6", 5), ("body:8", "6", 5), ("body:9", "6", 5), ("body:10", "6", 5), ("body:11", "6", 5), ("body:11", "10", 9), ("body:11", "6", 5), ("body:11", "6", 5), ("body:11", "6", 5), ("body:13", "10", 9), ("body:13", "10", 9), ("body:16", "6", 5), ("body:17", "6", 5), ("body:17", "14", 13), ("body:18", "15", 14), ("body:22", "21", 20), ("body:23", "21", 20), ("body:25", "3", 2), ("body:25", "3", 2), ("body:26", "4", 3), ("body:26", "4", 3), ("body:29", "16", 15), ("body:31", "21", 20), ("body:32", "24", 23), ("body:33", "31", 30), ("body:33", "32", 31), ("body:33", "31", 30), ("body:33", "32", 31), ("body:37", "21", 20), ("body:43", "6", 5)]
def instr_705_externalRefs : List (String × String × Nat) :=
  [("body:6", "ORD-XCVII-2002", 703), ("body:33", "ACT-V-1898", 109), ("body:33", "ACT-XLV-1860", 652), ("body:43", "ACT-V-1898", 109), ("body:45", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:45", "West Pakistan Press and Publications Ordinance, 1963", 962)]
def instr_705_defRefs : List (String × String × Nat) :=
  []
def instr_705 : Instr :=
  { code := "ORD-XCVIII-2002",
    title := "Press Newspapers, News Agencies and Books Registration Ordinance, 2002",
    year := 2002,
    sections := instr_705_sections,
    defs := instr_705_defs,
    internalRefs := instr_705_internalRefs,
    externalRefs := instr_705_externalRefs,
    defRefs := instr_705_defRefs }
theorem instr_705_internal : internalFaults instr_705 = [] := by decide +kernel
theorem instr_705_omitted : omittedRefFaults instr_705 = [] := by decide +kernel
theorem instr_705_external : externalFaults statuteIndex instr_705 = [("body:45", "West Pakistan Press and Publications Ordinance, 1963"), ("body:45", "West Pakistan Press and Publications Ordinance, 1963")] := by decide +kernel
theorem instr_705_defrefs : defRefFaults instr_705 = [] := by decide +kernel

-- ACT-VII-1974: Prevention of Anti-National Activities Act, 1974
def instr_706_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:association", "def:prescribed", "def:secession of a part of the territory of Pakistan from the Federation", "def:Tribunal", "def:anti-national association"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(6)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "ss:(2)"] }]
def instr_706_defs : List String :=
  ["association", "prescribed", "secession of a part of the territory of Pakistan from the Federation", "Tribunal", "anti-national association"]
def instr_706_internalRefs : List (String × String × Nat) :=
  [("body:2", "5", 4), ("body:4", "3", 2), ("body:4", "9", 8), ("body:4", "3", 2), ("body:5", "9", 8), ("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "3", 2), ("body:7", "3", 2), ("body:8", "3", 2), ("body:9", "4", 3), ("body:9", "7", 6), ("body:9", "8", 7), ("body:10", "3", 2), ("body:11", "7", 6), ("body:12", "8", 7), ("body:12", "8", 7), ("body:13", "3", 2), ("body:15", "3", 2), ("body:15", "7", 6), ("body:15", "8", 7), ("body:18", "7", 6), ("body:18", "8", 7)]
def instr_706_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1908", 108), ("body:5", "ACT-XLV-1860", 652), ("body:5", "ACT-V-1898", 109), ("body:7", "ACT-V-1898", 109), ("body:9", "ACT-V-1908", 108), ("body:11", "ACT-V-1898", 109), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973", 962), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973", 962)]
def instr_706_defRefs : List (String × String × Nat) :=
  []
def instr_706 : Instr :=
  { code := "ACT-VII-1974",
    title := "Prevention of Anti-National Activities Act, 1974",
    year := 1974,
    sections := instr_706_sections,
    defs := instr_706_defs,
    internalRefs := instr_706_internalRefs,
    externalRefs := instr_706_externalRefs,
    defRefs := instr_706_defRefs }
theorem instr_706_internal : internalFaults instr_706 = [] := by decide +kernel
theorem instr_706_omitted : omittedRefFaults instr_706 = [] := by decide +kernel
theorem instr_706_external : externalFaults statuteIndex instr_706 = [("body:21", "Prevention of Anti-National Activities Ordinance, 1973"), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973")] := by decide +kernel
theorem instr_706_defrefs : defRefFaults instr_706 = [] := by decide +kernel

-- ACT-II-1947: Prevention of Corruption Act, 1947
def instr_707_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["def:public servant"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "5B", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5C", omitted := false, subs := ["ss:(2)"] },
   { ctx := "body", label := "6", omitted := true, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := ["prov", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "scl:(iii)"] }]
def instr_707_defs : List String :=
  ["public servant"]
def instr_707_internalRefs : List (String × String × Nat) :=
  [("body:7", "5", 4)]
def instr_707_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-XLV-1860", 652), ("body:3", "ACT-V-1898", 109), ("body:4", "ACT-XLV-1860", 652), ("body:4", "ACT-XLV-1860", 652), ("body:5", "ACT-XLV-1860", 652), ("body:5", "ACT-V-1898", 109), ("body:5", "ACT-XLV-1860", 652), ("body:5C", "ACT-IX-1872", 122), ("body:7", "ACT-XLV-1860", 652)]
def instr_707_defRefs : List (String × String × Nat) :=
  []
def instr_707 : Instr :=
  { code := "ACT-II-1947",
    title := "Prevention of Corruption Act, 1947",
    year := 1947,
    sections := instr_707_sections,
    defs := instr_707_defs,
    internalRefs := instr_707_internalRefs,
    externalRefs := instr_707_externalRefs,
    defRefs := instr_707_defRefs }
theorem instr_707_internal : internalFaults instr_707 = [] := by decide +kernel
theorem instr_707_omitted : omittedRefFaults instr_707 = [] := by decide +kernel
theorem instr_707_external : externalFaults statuteIndex instr_707 = [] := by decide +kernel
theorem instr_707_defrefs : defRefFaults instr_707 = [] := by decide +kernel

-- ACT-XI-1890: Prevention of Cruelty to Animals Act, 1890
def instr_708_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "def:animal", "def:Street"] },
   { ctx := "body", label := "3", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)"] },
   { ctx := "body", label := "3A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "5A", omitted := false, subs := [] },
   { ctx := "body", label := "5B", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "6A", omitted := false, subs := [] },
   { ctx := "body", label := "6B", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "prov", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "6C", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "7A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(3)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_708_defs : List String :=
  ["animal", "Street"]
def instr_708_internalRefs : List (String × String × Nat) :=
  [("body:5B", "5", 5), ("body:5B", "5A", 6), ("body:6A", "3A", 3), ("body:6A", "6", 8), ("body:6A", "4", 4), ("body:6B", "15", 21), ("body:6B", "15", 21), ("body:7A", "5", 5), ("body:12", "1", 0), ("body:12", "1", 0), ("body:12", "9", 15), ("body:12", "10", 16), ("body:12", "6A", 9), ("body:12", "7A", 13), ("body:12", "8", 14), ("body:12", "15", 21), ("body:12", "4", 4), ("body:13", "4", 4), ("body:14", "15", 21), ("body:15", "4", 4), ("body:15", "4", 4), ("body:16", "14", 20), ("body:16", "14", 20)]
def instr_708_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 109), ("body:13", "ACT-V-1898", 109), ("body:16", "ACT-XLV-1860", 652), ("body:17", "ACT-XLV-1860", 652)]
def instr_708_defRefs : List (String × String × Nat) :=
  []
def instr_708 : Instr :=
  { code := "ACT-XI-1890",
    title := "Prevention of Cruelty to Animals Act, 1890",
    year := 1890,
    sections := instr_708_sections,
    defs := instr_708_defs,
    internalRefs := instr_708_internalRefs,
    externalRefs := instr_708_externalRefs,
    defRefs := instr_708_defRefs }
theorem instr_708_internal : internalFaults instr_708 = [] := by decide +kernel
theorem instr_708_omitted : omittedRefFaults instr_708 = [] := by decide +kernel
theorem instr_708_external : externalFaults statuteIndex instr_708 = [] := by decide +kernel
theorem instr_708_defrefs : defRefFaults instr_708 = [] := by decide +kernel

-- ACT-XL-2016: Prevention of Electronic Crimes Act, 2016
def instr_709_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "scl:(i)", "cl:(a)", "cl:(b)", "scl:(ii)", "scl:(iii)", "cl:(iiia)", "scl:(iv)", "scl:(v)", "prov", "scl:(vi)", "cl:(via)", "scl:(vii)", "cl:(viia)", "scl:(viii)", "scl:(ix)", "scl:(x)", "cl:(xi)", "cl:(xii)", "cl:(xiii)", "cl:(xiv)", "cl:(xv)", "cl:(c)", "cl:(d)", "cl:(xvi)", "cl:(xvii)", "cl:(xix)", "scl:(xx)", "cl:(xxi)", "cl:(xxii)", "cl:(xxiv)", "cl:(xxv)", "cl:(xxva)", "cl:(xxvb)", "cl:(xxvi)", "cl:(xxix)", "scl:(xxx)", "cl:(xxxa)", "cl:(xxxi)", "ss:(2)", "def:act", "def:access to data", "def:access to information system", "def:aspersion", "def:Authority", "def:authorization", "def:authorized officer", "def:complainant", "def:inquiry", "def:Code", "def:content data", "def:Court", "def:critical infrastructure", "def:critical infrastructure information system or data", "def:damage to an information system", "def:data", "def:data damage", "def:device", "def:dishonest intention", "def:electronic", "def:identity information", "def:information", "def:information system", "def:integrity", "def:interference with information system or data", "def:investigation agency", "def:minor", "def:offence", "def:Unlawful or offensive content", "def:person", "def:prescribed", "def:rules", "def:sexually explicit conduct", "def:service provider", "def:social media platform", "def:subscriber information", "def:traffic data", "def:Tribunal", "def:unauthorized access", "def:unauthorized interception", "def:unsolicited information"] },
   { ctx := "body", label := "2A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2B", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)", "cl:(r)", "cl:(s)", "cl:(t)", "cl:(u)", "scl:(v)"] },
   { ctx := "body", label := "2C", omitted := false, subs := [] },
   { ctx := "body", label := "2D", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "2E", omitted := false, subs := ["ss:(1)", "expl", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2F", omitted := false, subs := ["ss:(1)", "ss:(2)", "expl", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "2G", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "2H", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "2I", omitted := false, subs := [] },
   { ctx := "body", label := "2J", omitted := false, subs := [] },
   { ctx := "body", label := "2K", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "2L", omitted := false, subs := [] },
   { ctx := "body", label := "2M", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2N", omitted := false, subs := [] },
   { ctx := "body", label := "2O", omitted := false, subs := [] },
   { ctx := "body", label := "2P", omitted := false, subs := [] },
   { ctx := "body", label := "2Q", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2R", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2S", omitted := false, subs := [] },
   { ctx := "body", label := "2T", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "expl", "ss:(8)"] },
   { ctx := "body", label := "2U", omitted := false, subs := [] },
   { ctx := "body", label := "2V", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)", "ss:(4)", "ss:(5)", "expl", "ss:(6)", "ss:(7)", "ss:(8)"] },
   { ctx := "body", label := "2W", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2X", omitted := false, subs := [] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "expl"] },
   { ctx := "body", label := "10", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "17", omitted := false, subs := [] },
   { ctx := "body", label := "18", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "19", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "22", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)"] },
   { ctx := "body", label := "22A", omitted := false, subs := [] },
   { ctx := "body", label := "22B", omitted := false, subs := [] },
   { ctx := "body", label := "22C", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := ["expl"] },
   { ctx := "body", label := "24", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "prov", "ss:(3)"] },
   { ctx := "body", label := "24A", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "26", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "26A", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "prov", "ss:(9)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "30A", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30B", omitted := false, subs := ["cl:(l)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "scl:(vii)", "scl:(viii)", "ss:(2)"] },
   { ctx := "body", label := "30C", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30D", omitted := false, subs := [] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "prov", "ss:(2)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "33", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov"] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "expl", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "scl:(iii)", "ss:(2)", "ss:(3)", "cl:(c)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "42", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "ss:(7)"] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "43A", omitted := false, subs := [] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "prov"] },
   { ctx := "body", label := "45A", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)", "prov"] },
   { ctx := "body", label := "49", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "50A", omitted := false, subs := [] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)", "cl:(k)", "cl:(l)", "cl:(m)", "cl:(n)", "cl:(o)", "cl:(p)", "cl:(q)"] },
   { ctx := "body", label := "51A", omitted := false, subs := [] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := false, subs := [] },
   { ctx := "body", label := "54", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "55", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_709_defs : List String :=
  ["act", "access to data", "access to information system", "aspersion", "Authority", "authorization", "authorized officer", "complainant", "inquiry", "Code", "content data", "Court", "critical infrastructure", "critical infrastructure information system or data", "damage to an information system", "data", "data damage", "device", "dishonest intention", "electronic", "identity information", "information", "information system", "integrity", "interference with information system or data", "investigation agency", "minor", "offence", "Unlawful or offensive content", "person", "prescribed", "rules", "sexually explicit conduct", "service provider", "social media platform", "subscriber information", "traffic data", "Tribunal", "unauthorized access", "unauthorized interception", "unsolicited information"]
def instr_709_internalRefs : List (String × String × Nat) :=
  [("body:2", "2A", 2), ("body:2", "2R", 19), ("body:10", "6", 29), ("body:10", "7", 30), ("body:10", "8", 31), ("body:10", "9", 32), ("body:22B", "8", 31), ("body:33", "10", 33), ("body:43", "17", 40), ("body:43", "10", 33), ("body:43", "21", 44), ("body:43A", "10", 33), ("body:43A", "21", 44), ("body:43A", "21A", 92), ("body:43A", "21B", 92), ("body:43A", "21C", 92), ("body:43A", "21D", 92), ("body:43A", "21E", 92), ("body:43A", "2", 1)]
def instr_709_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "Pakistan Telecommunication (Reorganization) Act, 1996", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XVII-1996", 665), ("body:2", "Establishment of Telecommunication Appellate Tribunal Act, 2024", 962), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-V-1898", 109), ("body:2", "PO-X-1984", 755), ("body:2A", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:2I", "the Constitution", 962), ("body:2J", "ACT-XLV-1860", 652), ("body:2M", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2M", "Chartered Accountants Act, 1961", 962), ("body:20", "ORD-XIII-2002", 605), ("body:28", "ACT-XLV-1860", 652), ("body:28", "ACT-XLV-1860", 652), ("body:29", "PO-22-2002", 691), ("body:29", "ACT-LXXI-1973", 102), ("body:29", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:32", "ORD-LI-2002", 200), ("body:32", "ACT-XVII-1996", 665), ("body:39", "ACT-I-2013", 358), ("body:42", "the Constitution", 962), ("body:44", "Juvenile Justice System Ordinance, 2000", 962), ("body:44", "PO-X-1984", 755), ("body:48", "ACT-XVII-1996", 665), ("body:50", "ACT-XLV-1860", 652), ("body:50", "ACT-V-1898", 109), ("body:50", "PO-X-1984", 755), ("body:50", "ACT-X-2014", 732), ("body:50", "ACT-I-2013", 358), ("body:50A", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:54", "ORD-LI-2002", 200), ("body:54", "ORD-LI-2002", 200), ("body:54", "ORD-LI-2002", 200), ("body:55", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:55", "(Amendment) Act, 2025", 962)]
def instr_709_defRefs : List (String × String × Nat) :=
  []
def instr_709 : Instr :=
  { code := "ACT-XL-2016",
    title := "Prevention of Electronic Crimes Act, 2016",
    year := 2016,
    sections := instr_709_sections,
    defs := instr_709_defs,
    internalRefs := instr_709_internalRefs,
    externalRefs := instr_709_externalRefs,
    defRefs := instr_709_defRefs }
theorem instr_709_internal : internalFaults instr_709 = [("body:43A", "21A"), ("body:43A", "21B"), ("body:43A", "21C"), ("body:43A", "21D"), ("body:43A", "21E")] := by decide +kernel
theorem instr_709_omitted : omittedRefFaults instr_709 = [] := by decide +kernel
theorem instr_709_external : externalFaults statuteIndex instr_709 = [("body:2", "Pakistan Telecommunication (Reorganization) Act, 1996"), ("body:2", "Establishment of Telecommunication Appellate Tribunal Act, 2024"), ("body:2A", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:2I", "the Constitution"), ("body:2M", "the Constitution of the Islamic Republic of Pakistan"), ("body:2M", "Chartered Accountants Act, 1961"), ("body:29", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:42", "the Constitution"), ("body:44", "Juvenile Justice System Ordinance, 2000"), ("body:50A", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:55", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:55", "(Amendment) Act, 2025")] := by decide +kernel
theorem instr_709_defrefs : defRefFaults instr_709 = [] := by decide +kernel

-- ACT-XXVIII-1977: Prevention of Gambling Act, 1977
def instr_710_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "scl:(i)", "scl:(ii)", "cl:(b)", "cl:(c)", "cl:(d)", "def:common gaming-house", "def:gaming", "def:instruments of gaming", "def:prescribed"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := [] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)"] }]
def instr_710_defs : List String :=
  ["common gaming-house", "gaming", "instruments of gaming", "prescribed"]
def instr_710_internalRefs : List (String × String × Nat) :=
  [("body:8", "6", 5), ("body:9", "8", 7)]
def instr_710_externalRefs : List (String × String × Nat) :=
  []
def instr_710_defRefs : List (String × String × Nat) :=
  []
def instr_710 : Instr :=
  { code := "ACT-XXVIII-1977",
    title := "Prevention of Gambling Act, 1977",
    year := 1977,
    sections := instr_710_sections,
    defs := instr_710_defs,
    internalRefs := instr_710_internalRefs,
    externalRefs := instr_710_externalRefs,
    defRefs := instr_710_defRefs }
theorem instr_710_internal : internalFaults instr_710 = [] := by decide +kernel
theorem instr_710_omitted : omittedRefFaults instr_710 = [] := by decide +kernel
theorem instr_710_external : externalFaults statuteIndex instr_710 = [] := by decide +kernel
theorem instr_710_defrefs : defRefFaults instr_710 = [] := by decide +kernel

-- ACT-X-1911: Prevention of Seditious Meetings Act, 1911
def instr_711_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "def:public meeting"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := true, subs := [] }]
def instr_711_defs : List String :=
  ["public meeting"]
def instr_711_internalRefs : List (String × String × Nat) :=
  [("body:6", "4", 3), ("body:6", "5", 4), ("body:7", "4", 3)]
def instr_711_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 652), ("body:6", "ACT-V-1898", 109)]
def instr_711_defRefs : List (String × String × Nat) :=
  []
def instr_711 : Instr :=
  { code := "ACT-X-1911",
    title := "Prevention of Seditious Meetings Act, 1911",
    year := 1911,
    sections := instr_711_sections,
    defs := instr_711_defs,
    internalRefs := instr_711_internalRefs,
    externalRefs := instr_711_externalRefs,
    defRefs := instr_711_defRefs }
theorem instr_711_internal : internalFaults instr_711 = [] := by decide +kernel
theorem instr_711_omitted : omittedRefFaults instr_711 = [] := by decide +kernel
theorem instr_711_external : externalFaults statuteIndex instr_711 = [] := by decide +kernel
theorem instr_711_defrefs : defRefFaults instr_711 = [] := by decide +kernel

-- ACT-XXII-1977: Prevention of Smuggling Act, 1977
def instr_712_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["ss:(1)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "scl:(v)", "scl:(vi)", "cl:(b)", "cl:(c)", "cl:(d)", "expl", "cl:(e)", "scl:(vii)", "cl:(f)", "cl:(g)", "cl:(h)", "ss:(2)", "def:prescribed", "def:property", "def:property acquired by smuggling", "def:value", "def:Special Appellate Court", "def:Special Judge"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "prov", "ss:(7)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)", "ss:(8)", "ss:(9)", "ss:(10)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "prov", "expl"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "ss:(3)", "prov", "ss:(2)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "prov", "cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "scl:(i)", "scl:(ii)", "prov", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "18", omitted := false, subs := [] },
   { ctx := "body", label := "19", omitted := false, subs := [] },
   { ctx := "body", label := "20", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "21", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)", "ss:(7)"] },
   { ctx := "body", label := "22", omitted := false, subs := [] },
   { ctx := "body", label := "23", omitted := false, subs := [] },
   { ctx := "body", label := "24", omitted := false, subs := [] },
   { ctx := "body", label := "25", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "prov", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "26", omitted := false, subs := [] },
   { ctx := "body", label := "27", omitted := false, subs := [] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "31", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "32", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "35", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "36", omitted := false, subs := [] },
   { ctx := "body", label := "37", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)"] },
   { ctx := "body", label := "38", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)"] },
   { ctx := "body", label := "40", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "45", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "46", omitted := false, subs := ["ss:(2)", "ss:(3)", "ss:(4)", "ss:(5)", "ss:(6)"] },
   { ctx := "body", label := "47", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "48", omitted := false, subs := [] },
   { ctx := "body", label := "49", omitted := false, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["ss:(1)", "ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "51", omitted := true, subs := [] },
   { ctx := "body", label := "52", omitted := true, subs := [] }]
def instr_712_defs : List String :=
  ["prescribed", "property", "property acquired by smuggling", "value", "Special Appellate Court", "Special Judge"]
def instr_712_internalRefs : List (String × String × Nat) :=
  [("body:2", "46", 45), ("body:2", "44", 43), ("body:4", "3", 2), ("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "3", 2), ("body:6", "5", 4), ("body:9", "8", 7), ("body:9", "8", 7), ("body:10", "8", 7), ("body:11", "10", 9), ("body:12", "10", 9), ("body:13", "10", 9), ("body:14", "10", 9), ("body:16", "15", 14), ("body:17", "15", 14), ("body:18", "15", 14), ("body:18", "17", 16), ("body:18", "15", 14), ("body:18", "17", 16), ("body:19", "15", 14), ("body:21", "15", 14), ("body:21", "15", 14), ("body:23", "20", 19), ("body:23", "22", 21), ("body:23", "20", 19), ("body:23", "21", 20), ("body:23", "22", 21), ("body:23", "17", 16), ("body:26", "25", 24), ("body:27", "25", 24), ("body:28", "15", 14), ("body:28", "17", 16), ("body:29", "14", 13), ("body:29", "15", 14), ("body:29", "17", 16), ("body:29", "20", 19), ("body:29", "21", 20), ("body:29", "25", 24), ("body:32", "31", 30), ("body:32", "31", 30), ("body:33", "31", 30), ("body:34", "32", 31), ("body:34", "32", 31), ("body:35", "31", 30), ("body:35", "32", 31), ("body:39", "34", 33), ("body:39", "32", 31), ("body:43", "31", 30), ("body:43", "32", 31), ("body:43", "34", 33)]
def instr_712_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 150), ("body:2", "ACT-V-1898", 109), ("body:2", "ACT-IV-1969", 150), ("body:4", "ACT-V-1898", 109), ("body:4", "ACT-V-1898", 109), ("body:5", "the Constitution", 962), ("body:6", "ACT-X-1897", 287), ("body:11", "ACT-V-1898", 109), ("body:14", "ACT-V-1898", 109), ("body:25", "ACT-V-1898", 109), ("body:29", "ACT-IX-1908", 431), ("body:32", "Companies Act, 1913", 962), ("body:37", "ACT-V-1908", 108), ("body:38", "Income-Tax Ordinance, 1979", 962), ("body:43", "ACT-IX-1908", 431), ("body:46", "ACT-IV-1969", 150), ("body:47", "ORD-VII-1970", 80)]
def instr_712_defRefs : List (String × String × Nat) :=
  []
def instr_712 : Instr :=
  { code := "ACT-XXII-1977",
    title := "Prevention of Smuggling Act, 1977",
    year := 1977,
    sections := instr_712_sections,
    defs := instr_712_defs,
    internalRefs := instr_712_internalRefs,
    externalRefs := instr_712_externalRefs,
    defRefs := instr_712_defRefs }
theorem instr_712_internal : internalFaults instr_712 = [] := by decide +kernel
theorem instr_712_omitted : omittedRefFaults instr_712 = [] := by decide +kernel
theorem instr_712_external : externalFaults statuteIndex instr_712 = [("body:5", "the Constitution"), ("body:32", "Companies Act, 1913"), ("body:38", "Income-Tax Ordinance, 1979")] := by decide +kernel
theorem instr_712_defrefs : defRefFaults instr_712 = [] := by decide +kernel

-- ACT-XXVIII-2018: Prevention Of Smuggling Of Migrants Act, 2018
def instr_713_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)", "cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "scl:(ii)", "cl:(j)", "def:benefit", "def:Code", "def:Government", "def:illegal entry", "def:migrant", "def:organized criminal group", "def:Penal Code", "def:smuggling of migrants", "def:smuggled migrant"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(l)", "cl:(a)", "cl:(b)", "ss:(2)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := [] },
   { ctx := "body", label := "12", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_713_defs : List String :=
  ["benefit", "Code", "Government", "illegal entry", "migrant", "organized criminal group", "Penal Code", "smuggling of migrants", "smuggled migrant"]
def instr_713_internalRefs : List (String × String × Nat) :=
  [("body:1", "3", 2), ("body:1", "4", 3), ("body:1", "5", 4), ("body:1", "6", 5), ("body:1", "7", 6), ("body:2", "3", 2), ("body:2", "4", 3), ("body:2", "5", 4), ("body:2", "6", 5), ("body:2", "7", 6), ("body:6", "3", 2), ("body:6", "4", 3), ("body:6", "5", 4), ("body:7", "3", 2), ("body:7", "4", 3), ("body:7", "5", 4), ("body:7", "6", 5), ("body:8", "3", 2), ("body:8", "4", 3), ("body:8", "5", 4), ("body:8", "6", 5), ("body:8", "7", 6), ("body:12", "11", 10)]
def instr_713_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XXXI-1946", 279), ("body:2", "ACT-II-1951", 591), ("body:7", "ACT-XLV-1860", 652), ("body:7", "ACT-XLV-1860", 652), ("body:17", "Prevention of Smuggling of Migrants Ordinance, 2018", 962)]
def instr_713_defRefs : List (String × String × Nat) :=
  []
def instr_713 : Instr :=
  { code := "ACT-XXVIII-2018",
    title := "Prevention Of Smuggling Of Migrants Act, 2018",
    year := 2018,
    sections := instr_713_sections,
    defs := instr_713_defs,
    internalRefs := instr_713_internalRefs,
    externalRefs := instr_713_externalRefs,
    defRefs := instr_713_defRefs }
theorem instr_713_internal : internalFaults instr_713 = [] := by decide +kernel
theorem instr_713_omitted : omittedRefFaults instr_713 = [] := by decide +kernel
theorem instr_713_external : externalFaults statuteIndex instr_713 = [("body:17", "Prevention of Smuggling of Migrants Ordinance, 2018")] := by decide +kernel
theorem instr_713_defrefs : defRefFaults instr_713 = [] := by decide +kernel

-- ACT-XXXIV-2018: Prevention of Trafficking In Persons Act, 2018
def instr_714_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(fa)", "cl:(g)", "def:child", "def:Code", "def:Government", "def:Penal Code", "def:prescribed", "def:Provincial Government", "def:sexual exploitation", "def:victim"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "cl:(a)", "scl:(i)", "scl:(ii)", "scl:(iii)", "scl:(iv)", "cl:(b)", "cl:(c)", "scl:(v)", "ss:(4)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "expl"] },
   { ctx := "body", label := "5", omitted := false, subs := ["cl:(l)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "7", omitted := false, subs := [] },
   { ctx := "body", label := "8", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)"] },
   { ctx := "body", label := "13", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)"] }]
def instr_714_defs : List String :=
  ["child", "Code", "Government", "Penal Code", "prescribed", "Provincial Government", "sexual exploitation", "victim"]
def instr_714_internalRefs : List (String × String × Nat) :=
  [("body:4", "3", 2), ("body:5", "3", 2), ("body:5", "4", 3), ("body:10", "3", 2), ("body:10", "4", 3), ("body:10", "5", 4)]
def instr_714_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 109), ("body:2", "ACT-XLV-1860", 652), ("body:2", "ACT-XLV-1860", 652), ("body:5", "ACT-XLV-1860", 652), ("body:5", "ACT-XLV-1860", 652), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:16", "ACT-XLV-1860", 652)]
def instr_714_defRefs : List (String × String × Nat) :=
  []
def instr_714 : Instr :=
  { code := "ACT-XXXIV-2018",
    title := "Prevention of Trafficking In Persons Act, 2018",
    year := 2018,
    sections := instr_714_sections,
    defs := instr_714_defs,
    internalRefs := instr_714_internalRefs,
    externalRefs := instr_714_externalRefs,
    defRefs := instr_714_defRefs }
theorem instr_714_internal : internalFaults instr_714 = [] := by decide +kernel
theorem instr_714_omitted : omittedRefFaults instr_714 = [] := by decide +kernel
theorem instr_714_external : externalFaults statuteIndex instr_714 = [("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002"), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002")] := by decide +kernel
theorem instr_714_defrefs : defRefFaults instr_714 = [] := by decide +kernel

-- ACT-XXIX-1977: Price Control and Prevention of Profiteering and Hoarding Act, 1977
def instr_715_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "def:Controller-General", "def:dealer", "def:essential commodity", "def:importer", "def:notified order", "def:producer"] },
   { ctx := "body", label := "3", omitted := false, subs := ["ss:(2)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "cl:(f)", "cl:(g)", "cl:(h)", "scl:(i)", "cl:(j)"] },
   { ctx := "body", label := "4", omitted := false, subs := ["cl:(a)", "cl:(b)"] },
   { ctx := "body", label := "5", omitted := false, subs := [] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(2A)", "cl:(a)", "cl:(b)", "ss:(2B)", "ss:(3)"] },
   { ctx := "body", label := "6A", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "8", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := ["scl:(i)", "scl:(ii)"] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)"] },
   { ctx := "body", label := "12", omitted := false, subs := [] },
   { ctx := "body", label := "13", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "16", omitted := true, subs := [] },
   { ctx := "sch1", label := "partI", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partI/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/1", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/2", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/3", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/4", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/5", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/6", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/7", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/8", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/9", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/10", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/11", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/12", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/13", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/14", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/15", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/16", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/17", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/18", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/19", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/20", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/21", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/22", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/23", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/24", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/25", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/26", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/27", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/28", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/29", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/30", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/31", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/32", omitted := false, subs := [] },
   { ctx := "sch1", label := "partIII/33", omitted := false, subs := [] }]
def instr_715_defs : List String :=
  ["Controller-General", "dealer", "essential commodity", "importer", "notified order", "producer"]
def instr_715_internalRefs : List (String × String × Nat) :=
  [("body:5", "3", 2), ("body:6", "3", 2), ("body:7", "3", 2), ("body:7", "6", 5), ("body:7", "3", 2), ("body:8", "3", 2), ("body:9", "3", 2), ("body:10", "3", 2), ("body:14", "3", 2), ("body:15", "3", 2), ("body:15", "3", 2)]
def instr_715_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1898", 109), ("body:13", "Evidence Act, 1872", 962)]
def instr_715_defRefs : List (String × String × Nat) :=
  []
def instr_715 : Instr :=
  { code := "ACT-XXIX-1977",
    title := "Price Control and Prevention of Profiteering and Hoarding Act, 1977",
    year := 1977,
    sections := instr_715_sections,
    defs := instr_715_defs,
    internalRefs := instr_715_internalRefs,
    externalRefs := instr_715_externalRefs,
    defRefs := instr_715_defRefs }
theorem instr_715_internal : internalFaults instr_715 = [] := by decide +kernel
theorem instr_715_omitted : omittedRefFaults instr_715 = [] := by decide +kernel
theorem instr_715_external : externalFaults statuteIndex instr_715 = [("body:13", "Evidence Act, 1872")] := by decide +kernel
theorem instr_715_defrefs : defRefFaults instr_715 = [] := by decide +kernel

-- ACT-LIX-1975: Prime Minister's Salary, Allowances and Privileges Act,1975
def instr_716_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "cl:(e)", "scl:(i)", "scl:(ii)", "scl:(iii)", "cl:(f)", "cl:(g)", "cl:(h)", "cl:(j)", "def:family", "def:furnishings", "def:furniture", "def:Government", "def:aircraft", "def:official residence", "def:prescribed", "def:year"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "5", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "6", omitted := false, subs := ["ss:(1)", "prov", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "7", omitted := false, subs := ["cl:(a)", "prov", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "8", omitted := false, subs := [] },
   { ctx := "body", label := "9", omitted := false, subs := [] },
   { ctx := "body", label := "10", omitted := false, subs := [] },
   { ctx := "body", label := "11", omitted := false, subs := ["ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "12", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "13", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "14", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(c)", "cl:(d)", "cl:(e)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "16A", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := [] }]
def instr_716_defs : List String :=
  ["family", "furnishings", "furniture", "Government", "aircraft", "official residence", "prescribed", "year"]
def instr_716_internalRefs : List (String × String × Nat) :=
  []
def instr_716_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:17", "the Constitution", 962)]
def instr_716_defRefs : List (String × String × Nat) :=
  []
def instr_716 : Instr :=
  { code := "ACT-LIX-1975",
    title := "Prime Minister's Salary, Allowances and Privileges Act,1975",
    year := 1975,
    sections := instr_716_sections,
    defs := instr_716_defs,
    internalRefs := instr_716_internalRefs,
    externalRefs := instr_716_externalRefs,
    defRefs := instr_716_defRefs }
theorem instr_716_internal : internalFaults instr_716 = [] := by decide +kernel
theorem instr_716_omitted : omittedRefFaults instr_716 = [] := by decide +kernel
theorem instr_716_external : externalFaults statuteIndex instr_716 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:17", "the Constitution")] := by decide +kernel
theorem instr_716_defrefs : defRefFaults instr_716 = [] := by decide +kernel

-- ACT-III-1900: Prisoners Act, 1900
def instr_717_sections : List Section :=
  [{ ctx := "body", label := "1", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "2", omitted := false, subs := ["cl:(a)", "cl:(b)", "def:Court", "def:prison"] },
   { ctx := "body", label := "3", omitted := false, subs := [] },
   { ctx := "body", label := "4", omitted := false, subs := [] },
   { ctx := "body", label := "14", omitted := false, subs := [] },
   { ctx := "body", label := "15", omitted := false, subs := [] },
   { ctx := "body", label := "16", omitted := false, subs := [] },
   { ctx := "body", label := "17", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "18", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "ss:(2)", "ss:(3)", "prov"] },
   { ctx := "body", label := "28", omitted := false, subs := [] },
   { ctx := "body", label := "29", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "ss:(2)", "ss:(3)"] },
   { ctx := "body", label := "30", omitted := false, subs := ["ss:(1)", "ss:(2)", "ss:(3)", "ss:(4)"] },
   { ctx := "body", label := "31", omitted := true, subs := [] },
   { ctx := "body", label := "33", omitted := false, subs := [] },
   { ctx := "body", label := "34", omitted := false, subs := [] },
   { ctx := "body", label := "35", omitted := false, subs := [] },
   { ctx := "body", label := "36", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "scl:(i)", "scl:(ii)", "ss:(2)"] },
   { ctx := "body", label := "37", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "38", omitted := false, subs := [] },
   { ctx := "body", label := "39", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "40", omitted := false, subs := [] },
   { ctx := "body", label := "41", omitted := false, subs := [] },
   { ctx := "body", label := "42", omitted := false, subs := [] },
   { ctx := "body", label := "43", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)", "cl:(d)", "prov", "scl:(i)", "scl:(ii)", "scl:(iii)"] },
   { ctx := "body", label := "44", omitted := false, subs := ["cl:(a)", "cl:(b)", "cl:(c)"] },
   { ctx := "body", label := "45", omitted := false, subs := [] },
   { ctx := "body", label := "46", omitted := false, subs := [] },
   { ctx := "body", label := "47", omitted := false, subs := [] },
   { ctx := "body", label := "48", omitted := false, subs := ["ss:(1)", "ss:(2)"] },
   { ctx := "body", label := "49", omitted := true, subs := [] },
   { ctx := "body", label := "50", omitted := false, subs := ["prov"] },
   { ctx := "body", label := "51", omitted := false, subs := ["ss:(1)", "cl:(a)", "cl:(b)", "cl:(c)", "ss:(2)"] },
   { ctx := "body", label := "52", omitted := false, subs := [] },
   { ctx := "body", label := "53", omitted := true, subs := [] }]
def instr_717_defs : List String :=
  ["Court", "prison"]
def instr_717_internalRefs : List (String × String × Nat) :=
  [("body:16", "15", 5), ("body:35", "39", 19), ("body:36", "35", 15), ("body:36", "35", 15), ("body:37", "39", 19), ("body:42", "44", 24), ("body:42", "46", 26), ("body:43", "35", 15), ("body:43", "37", 17), ("body:43", "39", 19), ("body:43", "37", 17), ("body:44", "42", 22), ("body:44", "43", 23), ("body:44", "36", 16), ("body:46", "44", 24), ("body:46", "45", 25), ("body:48", "47", 27)]
def instr_717_externalRefs : List (String × String × Nat) :=
  [("body:18", "ACT-V-1898", 109), ("body:18", "Discriminatory Privileges Act, 1949", 962), ("body:30", "Lunancy Act, 1912", 962), ("body:44", "ACT-V-1908", 108), ("body:45", "ACT-V-1908", 108), ("body:50", "ACT-V-1908", 108)]
def instr_717_defRefs : List (String × String × Nat) :=
  []
def instr_717 : Instr :=
  { code := "ACT-III-1900",
    title := "Prisoners Act, 1900",
    year := 1900,
    sections := instr_717_sections,
    defs := instr_717_defs,
    internalRefs := instr_717_internalRefs,
    externalRefs := instr_717_externalRefs,
    defRefs := instr_717_defRefs }
theorem instr_717_internal : internalFaults instr_717 = [] := by decide +kernel
theorem instr_717_omitted : omittedRefFaults instr_717 = [] := by decide +kernel
theorem instr_717_external : externalFaults statuteIndex instr_717 = [("body:18", "Discriminatory Privileges Act, 1949"), ("body:30", "Lunancy Act, 1912")] := by decide +kernel
theorem instr_717_defrefs : defRefFaults instr_717 = [] := by decide +kernel

end PkLaw.Gen
