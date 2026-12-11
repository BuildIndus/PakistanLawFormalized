import Statutes.Source

/-! # Land, commodities, charities, wakf, motor taxation, treasure-trove, and civic-administration statutes

Formalization of exact statutory notice, objection, appeal, revision, and accounting clocks;
land-consolidation consent thresholds and mortgage redemption/restitution gates; charitable-fund
classification, Treasurer vesting restrictions, and wakf audit/penalty ceilings; cotton-ginning
and fisheries regulatory limits; motor-vehicle taxation clocks and ICT schedules; land-acquisition
mining notices and agricultural-loan repayment/priority rules; treasure-trove discovery, reward,
Government-acquisition, and forfeiture rules; and reciprocal maintenance-order enforcement rules
across **twelve** federal land, commodities, charities, wakf, taxation, and civic-administration
statutes, every rule verified directly against the official primary-source PDF in `src-data/pdfs/`:

1. **West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)** — s. 1(2)
   territorial extent (West Pakistan excluding Tribal Area, extended to Karachi by W.P. Ord. VII
   of 1964), s. 3(2) `≥ 2` land-owners minimum application gate, s. 4(2) `51%` of land-owners AND
   `51%` of cultivated area deemed-all threshold (or Board of Revenue motion), s. 5 partial-scheme
   binding scope, s. 10(3)–(4) confirmation gate, s. 11(1)–(4) 60-day first/second/direct appeal
   clocks and s. 11(2) proviso barring second appeal when the Collector confirms the Consolidation
   Officer's order (Limitation Act, 1908 applied by s. 11(4), modelled as copying-time exclusion
   plus s. 5 condonation), s. 13(1)/(4) suo motu / 90-day Board revision (no s. 11(4)-style
   Limitation Act import) with private-rights hearing proviso, s. 18-A summary ejectment not earlier than
   the s. 18 possession date, and s. 28(b) `2/3` Co-operative Society scheme saving.
   *Primary-source findings:* (i) The Ordinance contains **no criminal penalty ceilings**
   (enforcement is via s. 18-A summary ejectment, s. 19 encroachment ejectment, and s. 21
   arrear-of-land-revenue recovery); (ii) s. 29(2) skips clause `(h)` and the body jumps from
   section `29` to `31. Repeal` (whereas the Table of Contents lists `30. Repeal`).
2. **West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)**
   — s. 1(2) West Pakistan excluding Tribal Areas; Chapter II redemption (s. 3 disjunctive
   `≤ 50 acres` OR `≤ Rs. 5,000` principal gate, excluding village common land per Explanation I
   and self-terminating fixed-term usufructuary mortgages per Explanation II; s. 6(1)–(3) excess
   refund and 30-day/extended shortfall deposit clock; s. 7 proviso preserving mortgagor's
   unexpired redemption limitation notwithstanding Limitation Act Art. 14; s. 8 second-petition
   bar); Chapter III restitution (ss. 10–11 petition gate: subsisting usufructuary mortgage
   **`≥ 20 years old`** OR expired term; s. 12 extinguishment order: mortgagee **possession
   `≥ 20 years`** OR expired term, without mortgage-money payment, improvement compensation only on
   express contract; s. 13 proviso 6-month compensation-deposit clock; s. 14(2) restricted
   second-appeal legal grounds; s. 15(3) revision hearing proviso; s. 16(1)–(3) appeal clocks with
   copying-time exclusion and Limitation Act s. 5; s. 17 Civil Court bar).
   *Primary-source findings:* (i) s. 16(1) fixes **60 days** to the Commissioner and **90 days**
   to the Board of Revenue (not 30/90 days); (ii) s. 6(3) contains a drafting cross-reference
   quirk citing `"the period specified in sub-section (1)"` although the 30-day deposit period
   appears in sub-section `(2)(a)`.
3. **West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)** — s. 1(2) West
   Pakistan excluding Tribal Areas, s. 3(1) quarterly periods (1 Jul / 1 Oct / 1 Jan / 1 Apr;
   broken period counts as full quarter), ss. 4–5 21-day initial/additional declaration & payment
   clocks, quarterly due dates (before 31 Jul / 31 Oct / 31 Jan / 30 Apr), and character-change
   tax allowance, ss. 6–7 14-day special notice and 30 June licence expiry, ss. 8–9 `≤ 2× tax`
   penalty ceilings and 14-day s. 8 payment clock, s. 12 30-day appeal to Deputy Director &
   Director revision hearing proviso, s. 13(2)–(4) full-quarter non-use exemption, municipal/
   cantonment tax deduction, and agricultural tractor/trailer exemption, s. 16(1)–(2) Rs. 20 /
   Rs. 100 rule-breach fine ceilings & `"No court inferior to"` a Magistrate of the Second Class
   trial floor (superior courts remain competent), and the ICT-only Schedule
   Tables 1–5 (motorcycle lifetime Rs. 1,000/2,000/5,000; cars ≤ 1000 cc Rs. 20,000 lifetime,
   1001–2000 cc `0.25%` invoice p.a., > 2000 cc `0.35%` p.a.; motor cabs Rs. 600–4,200; public
   service vehicles Rs. 350–850/seat; commercial vehicles Rs. 500–24,000 + non-agri tractor
   Rs. 2,600).
   *Primary-source findings:* Schedule Table 1 fn. 1 prints `"Finance Act 2019 (Act No. V of 2026)"`
   (typo for 2019), and Table 5 row 6 (`exceeding 8120 KG`, Rs. 12,000) prints **no upper
   bound**, so read literally it overlaps not only row 7 (`> 8120 Kg` to `12000 Kg`, the same
   Rs. 12,000) but also row 8 (`> 12000 Kg` to `16000 Kg`, Rs. 18,000) and row 9 (`> 16000 Kg`,
   Rs. 24,000) at **different** rates — a genuine conflict. The model resolves it by preferring
   the more specific upper-band rows 7–9 (row 6 is effective only up to `12000 kg`).
4. **Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)** — s. 1(2) whole of Pakistan,
   s. 3(4)–(6) 3-year register preservation floor and Rs. 50 first / Rs. 500 repeat fine ceilings,
   s. 4 bale marking before press-house removal (Rs. 50 fine), s. 5 pressing-factory weekly
   returns and s. 5A ginning-factory weekly returns (s. 5A(1): in force **only in the Karachi
   Division and Baluchistan** unless brought into force elsewhere by Gazette notification, so not
   nationwide), suspension-notice excuse, prohibition on publishing individual factory totals, and
   Rs. 50 default fine, s. 6 standard scales/weights (Rs. 50 / Rs. 500), ss. 7–8 lessee deemed owner (≥ 1 month
   ginning / ≥ 3 months pressing + no retained lessor interest + joint notice) and Rs. 50
   register-handover/report default fine, s. 9 structural requirements, `≤ 4` roller-gins-only
   exemption proviso, Rs. 100 breach fine, and Rs. 50/day suspension-defiance continuing fine,
   s. 11 District Magistrate (or specially empowered Magistrate First Class outside ICT) sanction &
   `"Court inferior to … a Magistrate of the first class"` trial bar (superior courts remain
   competent), and s. 14 1-year buyer right to reject unmarked bales.
5. **West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)** — s. 1(2) West Pakistan
   excluding Tribal Areas, ss. 2(h) & 21 1-marine-league coastal jurisdiction (distance modelled
   as an exact fraction of a marine league), s. 4 `≤ 3`-year
   public-water lease cap & 1-month arrears-of-land-revenue recovery clock, s. 17(a) dynamite/
   electric-shock/explosive/poison/sanctuary penalty (≤ 3 months, or ≤ Rs. 500, or both) vs.
   s. 17(b) size/gear/licence/reporting penalty (fine only ≤ Rs. 100), s. 19 Inspector written
   complaint cognizance gate, s. 24 & Second Schedule Rs. 25 maximum composition across all 7
   compoundable offences, s. 26(3) Rs. 50 rule-breach fine ceiling, and First Schedule minimum
   sizes (Trout 9; Mahashair/Rahu/Mori/Thaila 12 — printed as bare numbers with **no unit word**;
   customary inches are an unprinted gloss) and closed seasons (Trout 10 Oct–9 Mar; the four
   carps 1 Jun–31 Aug).
   *Primary-source findings:* (i) s. 9(1) refers to `"the period permitted in respect of such
   species under the fourth columns of the said Schedule"`, whereas First Schedule column 4 is
   expressly titled `"Period during which taking of the fish by any net cage, trap or fixed engine
   is Prohibited"` (spawning closed seasons); (ii) s. 27(1)(a) prints `"Punjab Fisheries Act, 1941
   (Pb. II of 1914)"`.
6. **Charitable Endowments Act, 1890 (VI of 1890)** — s. 2 `"charitable purpose"` excluding
   purposes relating exclusively to religious teaching or worship, s. 3A Federal vs. Provincial
   `"appropriate Government"` partition, ss. 4(4), 5(1)/(4)/(6), 8–10 bare sole trusteeship of
   Treasurer, exclusion of Treasurer from administering schemes, inoperativeness of schemes before
   vesting, Court-review proviso limited to verifying `"appropriate Government"`, s. 6(1)(a)
   majority-of-trustees application rule, annual Gazette publication, and s. 14 Government
   immunity & narrow Treasurer suit exceptions (non-charitable divestment or wilful neglect/default).
7. **Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)** — s. 1(2) Karachi
   Division territorial extent, s. 2(b)–(c) & s. 3(2) exact annual rupee classification (direct
   personal donations unregulated; individual/family/group `≤ Rs. 250` unregulated, `Rs. 251–5,000`
   private fund, `> Rs. 5,000` charitable fund; institutional religious/charitable funds always
   charitable funds), ss. 4–5 two-tier declaration vs. written-sanction + certificate collection
   gates, s. 7 misapplication & conjunctive due-diligence defence, s. 8 **cross-statute override**
   deeming every charitable fund (including religious funds!) to be a charitable endowment for the
   Charitable Endowments Act, 1890, ss. 10–11 30-day appeal & unlimited-time revision, and ss. 12–15
   6-month / unexpressed-fine (PPC s. 63 non-excessiveness) / both penalty, cognizable/bailable/
   non-compoundable status, District Magistrate sanction, and `"No court inferior to"` a
   Magistrate of the first class trial floor; s. 8's override is gated on the s. 1(2) extent
   (Karachi Division, extended to Baluchistan per p. 2 fn. 1) and absence of a s. 17 exemption.
8. **Land Acquisition (Mines) Act, 1885 (XVIII of 1885)** — s. 3 mineral non-vesting statement,
   s. 4 60-day pre-working written notice, ss. 5 & 7(1) prevention/restriction declarations vs.
   lawful working after 60 days if no declaration published, s. 8 default `8 ft × 8 ft` maximum
   airway/communication dimensions across severed strata, s. 11 24-hour written inspection notice,
   s. 12 Rs. 200 fine-only refusal penalty, and s. 14 local-authority/Company substitution carving
   out ss. 5(5) and 8. (*Primary-source note:* s. 17 cites `"Land Acquisition Act, 1894 (I of 1884)"`
   while retaining `"1870"` in its heading.)
9. **Land Improvement Loans Act, 1883 (XIX of 1883)** — s. 4 eligible borrower or consenting
   right-holder, s. 5(2) proviso mandatory postponement for Civil Court questions, s. 6(1)–(3)
   rule-fixed repayment period running from the actual advance of the loan or the advance of the
   last loan instalment actually paid, **s. 6(2)** (not s. 6(1)!) 35-year ordinary **ceiling on
   the period fixed by rules** (not a borrower entitlement to 35 years), and s. 6(3)
   extraordinary durability/generation extension,
   s. 7(1)–(3) four Collector recovery modes, s. 7(1)(c) proviso protecting unconsenting prior
   third-party interests, and s. 7(2) surety/collateral-owner subrogation, and s. 11 land-revenue
   assessment exemption with Proviso (1) waste-land/unirrigated exception after rule-fixed period.
10. **Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)** — s. 2 affiliation-order
    exclusion & District Magistrate summary-jurisdiction definition, ss. 3–4 reciprocating-territory
    registration routing (High Court if originating superior Court, else Court of summary
    jurisdiction), s. 6(1)/(6) provisional-order confirmation gate for original Pakistani orders
    and subsequent varying orders (whereas rescinding orders need no confirmation), s. 7(3)–(4)
    originating-proceedings-only defences and **provisional-rate cap** (`confirmedRate ≤
    proposedRate`, overriding domestic pecuniary limits), and s. 9 mandatory transmission-charge
    recovery from respondent.
    *Primary-source finding:* The Act contains **no express statutory appeal section or appeal
    clock** (any appeal arises only under general procedural law, if applicable).
11. **Treasure-trove Act, 1878 (VI of 1878)** — s. 4 strictly `> Rs. 10` discovery notice &
    deposit/security threshold, s. 5(a) 4–6 month claimant appearance band & s. 5(b) possessor
    special notice, s. 6 non-appearance forfeiture, s. 8 100-year hidden threshold, s. 9 2-month
    appeal against ownerless declaration, ss. 11–15 sole-finder delivery, default `3/4` finder /
    `1/4` owner split, s. 12 second proviso 2-month third-party-appeal stay, and 1-month disputed-
    ownership Civil Court suit clock, s. 16 Government acquisition at `materialValue + 1/5`
    (`6/5`, yielding `9/10` finder / `3/10` owner of material value), and ss. 20–21 mandatory
    share forfeiture plus finder penalty (≤ 12 months / unexpressed fine / both) vs. abetting
    owner penalty (≤ 6 months / unexpressed fine / both).
12. **Mussalman Wakf Act, 1923 (XLII of 1923)** — s. 2(a)/(e) exclusion of Wakf Validating Act
    1913 family wakfs while any non-mutwalli family benefit is claimable, s. 3(1)/(3) 6-month
    initial statement across commencement / post-commencement creation-or-execution / death of last
    surviving family beneficiary & `min(5, elapsed)` income history, s. 5 annual accounts due
    strictly **after** 31 March and within 3 months thereafter (1 April–30 June, extensible for
    sufficient cause), s. 6 strictly `> Rs. 2,000`
    net-gross-income (after land-revenue & cesses) certified-company-auditor gate, s. 10 Rs. 500
    first / Rs. 2,000 subsequent fine-only ceilings with reversed burden of proving reasonable
    cause, and s. 12(b) exemption for wakfs administered by the Treasurer of Charitable Endowments,
    Official Trustee, Administrator General, Court receiver, or approved scheme.

Conventions. Day and hour clocks take absolute day/hour numbers, enforce chronological order
(`trigger ≤ action`), and are inclusive of their last unit. Whole-month and whole-year clocks
never take calendar month or year **labels** (subtracting labels such as `1925 → 1926` or
`Dec → Jan` does not decide an anniversary cutoff). They instead take the **elapsed** time from
the trigger to the action, decomposed against the trigger's calendar anniversaries:
`completedMonths` / `completedYears` counts the whole months/years fully elapsed (an action on
the `n`-th anniversary has exactly `n` completed units), and `extraDays` counts the days elapsed
since the last such anniversary. A "within `n` units" clock is met iff `completed < n`, or
`completed = n` with `extraDays = 0`; an "after the expiration of `n` units" gate is met iff
`n ≤ completed`.
Fractional floors and ceilings enforce `0 < denominator` and exact integer cross-multiplication.
Unexpressed fine ceilings (`maxFineRs = none`) reflect Pakistan Penal Code s. 63 (unlimited but
not excessive). Every formalized rule sits immediately below its verbatim `StatutoryText`. Every
public theorem is kernel-checked with zero axioms. -/

namespace Statutes.LandCommoditiesAndPublicAdministration

private def wpchPdf : String :=
  "pdfs/administrator93c65f351e49bc54baf508a12d63a3a2-0851b7e3a01f.pdf"

private def wprrmPdf : String :=
  "pdfs/administrator25f74a6f912750e4850b5070049c299b-1db740cc0701.pdf"

private def wpmvtPdf : String :=
  "pdfs/administratordc0f986a73366926886053752603229e-30356eead613.pdf"

private def cgpfPdf : String :=
  "pdfs/administrator765a7fcd92df977a9c6fc4ababb3f829-369bfbf07072.pdf"

private def wpfPdf : String :=
  "pdfs/administrator7a88fb48277ea93561b8d1f8dadceb3f-63a0ebcc150d.pdf"

private def ceaPdf : String :=
  "pdfs/administrator796966f5fe27247ea0700db26dc2e952-3585434332d8.pdf"

private def cfrcPdf : String :=
  "pdfs/administrator62d364ed9ebce133aae22996352d083b-4250cd58839f.pdf"

private def lamPdf : String :=
  "pdfs/administrator8cfa246a000a71e94fd9f2bfbd7fdb84-1d711859fe64.pdf"

private def lilaPdf : String :=
  "pdfs/administrator489c40fa445ba2b3c8bce4092c211e31-fae970dbdc80.pdf"

private def moePdf : String :=
  "pdfs/administrator646227a132eef97dffe87d9b649c675f-291eb383fab3.pdf"

private def ttPdf : String :=
  "pdfs/administrator35664480c3a596849090e1db1a70d36d-79f740305b8b.pdf"

private def mwPdf : String :=
  "pdfs/administratorc10ab0da7e4f71ac662b72b4c05f8d87-e6b0a6af748a.pdf"

/-! ## 0. Shared zero-axiom Boolean, clock, fraction, and sentence-band primitives

Modelling infrastructure only; every statutory rule below is anchored to its own verbatim
`StatutoryText`. -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem z_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem z_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem z_or_true_right (a : Bool) : (a || true) = true := by
  cases a <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]
  exact z_le_add_right b a

private theorem z_sub_le (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => rw [Nat.sub_zero]; exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans (Nat.pred_le (a - b)) ih

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

/-- An action at `action` after a statutory trigger at `trigger` is timely under an inclusive
clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- **Chronological lower bound:** an action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Inclusive clock boundary:** `trigger + limit` is the last timely unit;
`trigger + limit + 1` is late. -/
theorem withinWindow_boundary (t limit : Nat) :
    withinWindow t (t + limit) limit = true ∧
    withinWindow t (t + limit + 1) limit = false := by
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right t limit))
            (decide_eq_true (Nat.le_refl (t + limit))), ?_⟩
  show (decide (t ≤ t + limit + 1) && decide (t + limit + 1 ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit))), z_and_false_right]

/-- **Timeliness monotonicity:** acting earlier (while still on or after `trigger`) preserves
timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Wider-window monotonicity:** a longer limit preserves timeliness. -/
theorem withinWindow_wider {t a lim₁ lim₂ : Nat} (hle : lim₁ ≤ lim₂)
    (h : withinWindow t a lim₁ = true) : withinWindow t a lim₂ = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
      (Nat.add_le_add_left hle t)))

/-- A statutory band `[trigger + minOffset, trigger + maxOffset]` (inclusive on both ends). -/
def withinBand (trigger action minOffset maxOffset : Nat) : Bool :=
  decide (trigger + minOffset ≤ action) && decide (action ≤ trigger + maxOffset)

/-- **Band endpoints:** when `minOffset ≤ maxOffset`, both endpoints lie inside the band. -/
theorem withinBand_endpoints (t lo hi : Nat) (hle : lo ≤ hi) :
    withinBand t (t + lo) lo hi = true ∧
    withinBand t (t + hi) lo hi = true :=
  ⟨z_and_intro (decide_eq_true (Nat.le_refl (t + lo)))
     (decide_eq_true (Nat.add_le_add_left hle t)),
   z_and_intro (decide_eq_true (Nat.add_le_add_left hle t))
     (decide_eq_true (Nat.le_refl (t + hi)))⟩

/-- **Elapsed whole-month / whole-year clock ("within `limit` months/years").** The elapsed time
from the trigger to the action is given as `completed` whole calendar months (or years) fully
elapsed, counted anniversary-to-anniversary from the trigger date, plus `extraDays` days since
the last such anniversary. These are **elapsed** counts, never calendar month/year labels. The
action is timely iff it falls before the `limit`-th anniversary, or exactly on it. -/
def elapsedWithinUnits (completed extraDays limit : Nat) : Bool :=
  decide (completed < limit) || (decide (completed = limit) && decide (extraDays = 0))

/-- **Elapsed whole-month / whole-year waiting gate ("after the expiration of `minUnits`").**
`completed` is the number of whole calendar months (or years) fully elapsed from the trigger
(anniversary-to-anniversary); the gate is met on or after the `minUnits`-th anniversary. -/
def elapsedAtLeastUnits (completed minUnits : Nat) : Bool :=
  decide (minUnits ≤ completed)

/-- **Elapsed-clock boundary:** the `limit`-th anniversary itself is timely; one extra day after
it, or one more completed unit, is late. -/
theorem elapsedWithinUnits_boundary (limit : Nat) :
    elapsedWithinUnits limit 0 limit = true ∧
    elapsedWithinUnits limit 1 limit = false ∧
    elapsedWithinUnits (limit + 1) 0 limit = false := by
  refine ⟨?_, ?_, ?_⟩
  · show (decide (limit < limit) || (decide (limit = limit) && decide (0 = 0))) = true
    rw [decide_eq_true (rfl : limit = limit), decide_eq_true (rfl : (0 : Nat) = 0)]
    exact z_or_true_right _
  · show (decide (limit < limit) || (decide (limit = limit) && decide (1 = 0))) = false
    rw [decide_eq_false (Nat.lt_irrefl limit)]
    cases decide (limit = limit) <;> rfl
  · show (decide (limit + 1 < limit) || (decide (limit + 1 = limit) && decide (0 = 0))) = false
    rw [decide_eq_false (Nat.not_lt_of_ge (Nat.le_succ limit)),
      decide_eq_false (Nat.succ_ne_self limit)]
    rfl

/-- **Elapsed-clock earlier-action monotonicity:** an action fewer completed units after the
trigger than a timely action is itself timely, whatever its extra days. -/
theorem elapsedWithinUnits_fewer_completed {c₁ c₂ d₁ d₂ limit : Nat} (hlt : c₁ < c₂)
    (h : elapsedWithinUnits c₂ d₂ limit = true) : elapsedWithinUnits c₁ d₁ limit = true := by
  have hc₂ : c₂ ≤ limit := by
    cases z_or_elim h with
    | inl hl => exact Nat.le_of_lt (of_decide_eq_true hl)
    | inr he => exact Nat.le_of_eq (of_decide_eq_true (z_and_left he))
  have hc₁ : c₁ < limit := Nat.lt_of_lt_of_le hlt hc₂
  show (decide (c₁ < limit) || (decide (c₁ = limit) && decide (d₁ = 0))) = true
  rw [decide_eq_true hc₁]
  rfl

/-- Criminal trial-court tiers, ordered from most to least senior (`rank 0` is highest).
`superiorCourt` covers any court above a Magistrate of the first class (e.g., Court of Session
or High Court). Statutes saying `"No court inferior to that of X shall try"` bar only courts
ranked below `X`; superior courts remain competent. -/
inductive CriminalCourtTier where
  | superiorCourt
  | magistrateFirstClass
  | magistrateSecondClass
  | magistrateThirdClass
  deriving DecidableEq, Repr

def CriminalCourtTier.rank : CriminalCourtTier → Nat
  | .superiorCourt => 0
  | .magistrateFirstClass => 1
  | .magistrateSecondClass => 2
  | .magistrateThirdClass => 3

/-- `"No court inferior to that of `floor` shall try"`: `court` is competent iff it is not ranked
below `floor`. -/
def courtNotInferiorTo (floor court : CriminalCourtTier) : Bool :=
  decide (court.rank ≤ floor.rank)

/-- **Superior courts are never excluded** by a `"No court inferior to"` trial floor. -/
theorem courtNotInferiorTo_superior (floor : CriminalCourtTier) :
    courtNotInferiorTo floor .superiorCourt = true :=
  decide_eq_true (Nat.zero_le floor.rank)

/-- A mandatory waiting period of `waitUnits` after `notice` has elapsed by `action` iff
`notice + waitUnits ≤ action`. -/
def afterWaitingPeriod (notice action waitUnits : Nat) : Bool :=
  decide (notice + waitUnits ≤ action)

/-- **Waiting-period boundary:** `notice + waitUnits` satisfies the waiting period; one unit
earlier does not (for `waitUnits > 0`). -/
theorem afterWaitingPeriod_boundary (n w : Nat) (hw : 0 < w) :
    afterWaitingPeriod n (n + w) w = true ∧
    afterWaitingPeriod n (n + w - 1) w = false := by
  have h1 : 1 ≤ n + w := Nat.le_trans hw (z_le_add_left n w)
  have hlt : n + w - 1 < n + w := by
    have heq : n + w - 1 + 1 = n + w := Statutes.z_sub_add_cancel h1
    rw [← heq]
    exact Nat.lt_succ_self (n + w - 1)
  exact ⟨decide_eq_true (Nat.le_refl (n + w)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Fractional floor `num / den` of `total` met by `present`:
`0 < total ∧ present ≤ total ∧ num * total ≤ den * present`. -/
def fractionMet (num den total present : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (num * total ≤ den * present)

/-- **Zero-total guard:** no fractional floor is met on an empty population. -/
theorem fractionMet_zero_total (num den present : Nat) :
    fractionMet num den 0 present = false := rfl

/-- **Over-count guard:** `present` exceeding `total` is always rejected. -/
theorem fractionMet_exceeds_total {num den total present : Nat} (hgt : total < present) :
    fractionMet num den total present = false := by
  show (decide (0 < total) && decide (present ≤ total) && decide (num * total ≤ den * present)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hgt), z_and_false_right]
  rfl

/-- Strict majority of `total`: `0 < total ∧ votes ≤ total ∧ total < 2 * votes`. -/
def strictMajority (total votes : Nat) : Bool :=
  decide (0 < total) && decide (votes ≤ total) && decide (total < 2 * votes)

/-- **Zero-total guard:** no strict majority exists in an empty body. -/
theorem strictMajority_zero_total (votes : Nat) : strictMajority 0 votes = false := rfl

/-- How a penal provision combines imprisonment and fine.
* `eitherOrBoth` — `"imprisonment …, or with fine …, or with both"`.
* `eitherNotBoth` — `"imprisonment …, or with fine …"` WITHOUT `"or with both"`.
* `imprisonmentAndFine` — `"imprisonment … and with fine"`.
* `imprisonmentOnly` — imprisonment alone.
* `fineOnly` — fine alone. -/
inductive PenaltyMode where
  | eitherOrBoth
  | eitherNotBoth
  | imprisonmentAndFine
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Statutory sentence band (imprisonment in whole months, fines in whole rupees).
`maxFineRs = none` means the statute states no fine ceiling (PPC s. 63 non-excessiveness). -/
structure SentenceBand where
  minMonths : Nat
  maxMonths : Nat
  minFineRs : Nat
  maxFineRs : Option Nat
  mode      : PenaltyMode
  deriving DecidableEq, Repr

def termWithin (b : SentenceBand) (months : Nat) : Bool :=
  decide (b.minMonths ≤ months) && decide (months ≤ b.maxMonths)

def fineWithin (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (b.minFineRs ≤ fineRs) &&
    (match b.maxFineRs with
     | some f => decide (fineRs ≤ f)
     | none => true)

/-- Whether `(months, fineRs)` is lawful under `b` (0 denotes an unimposed limb). -/
def sentenceLawful (b : SentenceBand) (months fineRs : Nat) : Bool :=
  match b.mode with
  | .eitherOrBoth =>
      (decide (0 < months) || decide (0 < fineRs)) &&
      (decide (months = 0) || termWithin b months) &&
      (decide (fineRs = 0) || fineWithin b fineRs)
  | .eitherNotBoth =>
      (decide (0 < months) && decide (fineRs = 0) && termWithin b months) ||
      (decide (months = 0) && decide (0 < fineRs) && fineWithin b fineRs)
  | .imprisonmentAndFine =>
      decide (0 < months) && decide (0 < fineRs) && termWithin b months && fineWithin b fineRs
  | .imprisonmentOnly =>
      decide (0 < months) && decide (fineRs = 0) && termWithin b months
  | .fineOnly =>
      decide (months = 0) && decide (0 < fineRs) && fineWithin b fineRs

/-- **`(0, 0)` is never a lawful sentence** under any penalty mode. -/
theorem sentenceLawful_zero_rejected (b : SentenceBand) :
    sentenceLawful b 0 0 = false := by
  cases b with
  | mk minM maxM minF maxF mode => cases mode <;> rfl

/-- **Universal imprisonment ceiling:** no lawful sentence exceeds `b.maxMonths`. -/
theorem sentenceLawful_months_le_max {b : SentenceBand} {m f : Nat}
    (h : sentenceLawful b m f = true) : m ≤ b.maxMonths := by
  cases b with
  | mk minM maxM minF maxF mode =>
    cases mode with
    | eitherOrBoth =>
      have hterm := z_and_right (z_and_left h)
      cases z_or_elim hterm with
      | inl hm0 =>
        have hm : m = 0 := of_decide_eq_true hm0
        rw [hm]; exact Nat.zero_le maxM
      | inr ht => exact of_decide_eq_true (z_and_right ht)
    | eitherNotBoth =>
      cases z_or_elim h with
      | inl hleft => exact of_decide_eq_true (z_and_right (z_and_right hleft))
      | inr hright =>
        have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left hright))
        rw [hm]; exact Nat.zero_le maxM
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_right (z_and_right (z_and_left h)))
    | imprisonmentOnly =>
      exact of_decide_eq_true (z_and_right (z_and_right h))
    | fineOnly =>
      have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left h))
      rw [hm]; exact Nat.zero_le maxM

/-- **Universal fine ceiling:** whenever `b.maxFineRs = some cap`, no lawful sentence exceeds
`cap`. -/
theorem sentenceLawful_fine_le_max {b : SentenceBand} {cap m f : Nat}
    (hcap : b.maxFineRs = some cap) (h : sentenceLawful b m f = true) : f ≤ cap := by
  cases b with
  | mk minM maxM minF maxF mode =>
    dsimp only at hcap
    rw [hcap] at h
    cases mode with
    | eitherOrBoth =>
      have hfine := z_and_right h
      cases z_or_elim hfine with
      | inl hf0 =>
        have hf : f = 0 := of_decide_eq_true hf0
        rw [hf]; exact Nat.zero_le cap
      | inr hf => exact of_decide_eq_true (z_and_right hf)
    | eitherNotBoth =>
      cases z_or_elim h with
      | inl hleft =>
        have hf : f = 0 := of_decide_eq_true (z_and_right (z_and_left hleft))
        rw [hf]; exact Nat.zero_le cap
      | inr hright => exact of_decide_eq_true (z_and_right (z_and_right hright))
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_right (z_and_right h))
    | imprisonmentOnly =>
      have hf : f = 0 := of_decide_eq_true (z_and_right (z_and_left h))
      rw [hf]; exact Nat.zero_le cap
    | fineOnly =>
      exact of_decide_eq_true (z_and_right (z_and_right h))

/-! ## 1. West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)

*Primary-source findings:* (i) The Ordinance contains **no criminal penalty sections or fine
ceilings** — enforcement operates via s. 18-A summary ejectment, s. 19 encroachment ejectment,
and s. 21 arrear-of-land-revenue recovery; (ii) s. 29(2) skips clause `(h)` (`(g)` → `(i)`), and
the body jumps from section `29` to `31. Repeal` although the Table of Contents lists `30. Repeal`. -/

def wpchExtentText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Section 1(2)"
    pdfFile := wpchPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Area." }

/-- s. 1(2): Territorial extent — West Pakistan excluding the Tribal Area (extended to Karachi
by W.P. Ord. VII of 1964). -/
def wpchAppliesToArea (inWestPakistan inTribalArea : Bool) : Bool :=
  inWestPakistan && (!inTribalArea)

def wpchMotionAndDeemedAllText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Sections 3(1)–(2) and 4(1)–(2)"
    pdfFile := wpchPdf
    pdfPage := 5
    verbatim := "(2) Any two or more land-owners in an estate or a sub-division holding together not less than the minimum area of land prescribed in this behalf may make an application in writing to the Consolidation Officer for the consolidation of their holdings. | (2) The motion or the application, as the case may be, shall be deemed to be an application on behalf of all the land-owners in the estate or sub-division, if__ (a) the Board of Revenue or an officer authorised by it in this behalf moves the Consolidation Officer for the consolidation of the holdings in an estate or a sub-division; (b) not less than fifty-one per cent. of the land-owners in an estate or a sub-division, holdings not less than fifty-one per cent. of the cultivated area in the estate or the sub-division, make an application for consolidation of their holdings; or (c) on inquiry into an application made under sub-section (2) of section 3, the Consolidation Officer is satisfied that not less than fifty-one per cent. of the land-owners in the estate or sub-division holding not less than fifty-one per cent. of the cultivated area in the estate or sub-division, agree in writing to the consolidation of their holdings." }

def wpchPartialScopeText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Section 5"
    pdfFile := wpchPdf
    pdfPage := 6
    verbatim := "Where an application for consolidation is not by or on behalf of all the land-owners, it shall be confined to the land owned by the applicants and by such other land-owners who have agreed to the consolidation of their holdings, and, if confirmed, it shall be binding on them and on every person having a right or interest or who may subsequently become entitled to such right or interest in the area included in the scheme." }

/-- s. 3(2): A land-owners' application requires at least 2 land-owners holding at least the
prescribed minimum area. -/
def wpchOwnerApplicationEligible (applicantCount combinedArea minPrescribedArea : Nat) : Bool :=
  decide (2 ≤ applicantCount) && decide (minPrescribedArea ≤ combinedArea)

/-- s. 4(2)(b)–(c): Exact `51%` threshold (exact integer cross-multiplication with `0 < total`). -/
def wpchFiftyOnePercentMet (total count : Nat) : Bool :=
  fractionMet 51 100 total count

/-- s. 4(2)(a)–(c): Whether a consolidation motion or application is deemed to be on behalf of
all land-owners in the estate or sub-division. -/
def wpchDeemedOnBehalfOfAll (boardMoved : Bool)
    (totalOwners consentingOwners totalCultivatedArea consentingCultivatedArea : Nat) : Bool :=
  boardMoved ||
    (wpchFiftyOnePercentMet totalOwners consentingOwners &&
     wpchFiftyOnePercentMet totalCultivatedArea consentingCultivatedArea)

inductive WpchBindingScope where
  | allLandOwnersInEstateOrSubDivision
  | applicantsAndConsentingOwnersOnly
  deriving DecidableEq, Repr

/-- ss. 4(1)–(2) & 5: Binding scope of a confirmed consolidation scheme. -/
def wpchConfirmedSchemeScope (boardMoved : Bool)
    (totalOwners consentingOwners totalCultivatedArea consentingCultivatedArea : Nat) :
    WpchBindingScope :=
  if wpchDeemedOnBehalfOfAll boardMoved totalOwners consentingOwners
       totalCultivatedArea consentingCultivatedArea then
    .allLandOwnersInEstateOrSubDivision
  else
    .applicantsAndConsentingOwnersOnly

def wpchConfirmAndAppealText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Sections 10(3)–(4), 11(1)–(4), and 13(1)(a)"
    pdfFile := wpchPdf
    pdfPage := 7
    verbatim := "(3) If no objections are lodged, or where lodged the Consolidation Officer succeeds in bringing about an amicable settlement, he shall pass an order confirming the scheme of consolidation. (4) If the Consolidation Officer fails to bring about an amicable settlement, he shall submit the scheme with his recommendations to the Collector, who after giving notice to the persons concerned and hearing them if they so desire, may, after further enquiry by himself or any Consolidation Officer, or without such enquiry, as he may deem fit, reject the scheme or confirm it with or without modifications. | (1) Any person aggrieved by an order of the Consolidation Officer confirming the scheme may, within sixty days from the date of the order, prefer an appeal to the Collector. (2) A second appeal from the order of the Collector passed on an appeal under sub-section (1) shall lie to the Commissioner within sixty days from the date of the order; provided that when the order of the Consolidation Officer is confirmed on appeal by the Collector, no second appeal shall lie. (3) Any person aggrieved by an order of the Collector made under sub-section (4) of section 10 confirming, rejecting or modifying a scheme of consolidation submitted to him by the Consolidation Officer may, within sixty days from the date of the order, prefer an appeal to the Commissioner. | (4) In questions of the admission of, and the computation of the period for, an appeal from the order under this Ordinance, the limitation therefor shall be governed by the Limitation Act, 1908. | (a) at any time of its own motion call for the record of any proceedings under this Ordinance pending before, or disposal of, by any Revenue or Consolidation Officer; or" }

def wpchRevisionText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Section 13(1)(b) and (4) Proviso"
    pdfFile := wpchPdf
    pdfPage := 8
    verbatim := "(b) on application made to it in that behalf by a person aggrieved within ninety days of the passing of an order in any proceedings under this Ordinance by any Revenue or Consolidation Officer, and after giving such person an opportunity of being heard, call for the record of such proceedings. | Provided that no order shall be passed under this section reversing or modifying any proceedings or order of a subordinate Revenue Officer and affecting any question of right between private persons without giving those persons an opportunity of being heard." }

/-- s. 10(3): Consolidation Officer may confirm directly only if no objections were lodged or
an amicable settlement was achieved; otherwise the scheme must go to the Collector (s. 10(4)). -/
def wpchConsolidationOfficerMayConfirm (objectionsLodged amicableSettlement : Bool) : Bool :=
  (!objectionsLodged) || amicableSettlement

/-- s. 11(4): Limitation for every appeal under the Ordinance is governed by the Limitation Act,
1908 — modelled as exclusion of the time requisite for obtaining copies (`copyDays`, Limitation
Act s. 12) and s. 5 condonation of delay for sufficient cause (`condonedUnderSec5`). The appeal
must still follow the order (`orderDay ≤ appealDay`). -/
def wpchLimitationActAppealTimely (baseDays orderDay appealDay copyDays : Nat)
    (condonedUnderSec5 : Bool) : Bool :=
  decide (orderDay ≤ appealDay) &&
    (condonedUnderSec5 || withinWindow orderDay appealDay (baseDays + copyDays))

/-- s. 11(1), (3) & (4): First appeal to Collector (from CO confirmation) or direct appeal to
Commissioner (from Collector s. 10(4) order): 60 days from order, excluding copying time and
subject to Limitation Act s. 5 condonation (both imported by s. 11(4)). -/
def wpchAppealTimely (orderDay appealDay copyDays : Nat) (condonedUnderSec5 : Bool) : Bool :=
  wpchLimitationActAppealTimely 60 orderDay appealDay copyDays condonedUnderSec5

/-- s. 11(2), Proviso & (4): Second appeal to Commissioner lies within 60 days (with s. 11(4)
Limitation Act copying-time exclusion and s. 5 condonation) ONLY if the Collector did NOT
confirm the Consolidation Officer's order on appeal. -/
def wpchSecondAppealCompetentAndTimely (collectorConfirmedCOOrder : Bool)
    (orderDay appealDay copyDays : Nat) (condonedUnderSec5 : Bool) : Bool :=
  (!collectorConfirmedCOOrder) &&
    wpchLimitationActAppealTimely 60 orderDay appealDay copyDays condonedUnderSec5

/-- s. 13(1)(b): Aggrieved-person revision application to Board of Revenue within 90 days of
the order (suo motu revision under s. 13(1)(a) lies at any time). s. 11(4)'s Limitation Act
import is confined to appeals, so no copying-time exclusion or s. 5 condonation is modelled
here. -/
def wpchBoardRevisionApplicationTimely (orderDay appDay : Nat) : Bool :=
  withinWindow orderDay appDay 90

/-- s. 13(4) Proviso: Reversing or modifying a subordinate order affecting rights between
private persons requires giving those persons an opportunity of being heard. -/
def wpchRevisionOrderLawful (reversesOrModifiesPrivateRights hearingGiven : Bool) : Bool :=
  (!reversesOrModifiesPrivateRights) || hearingGiven

def wpchSummaryEjectmentText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Section 18-A"
    pdfFile := wpchPdf
    pdfPage := 9
    verbatim := "may, after being given a reasonable opportunity of showing cause against such action, be summarily ejected by the Consolidation Officer, with the use of such force as may be necessary: Provided that no person shall be so ejected earlier than the date mentioned in the order made under section 18." }

/-- s. 18-A: Summary ejectment requires a reasonable opportunity to show cause and cannot take
place earlier than the possession date fixed in the s. 18 order. -/
def wpchSummaryEjectmentLawful (unauthorisedOrAllottedToOther showCauseGiven : Bool)
    (s18PossessionDay ejectmentDay : Nat) : Bool :=
  unauthorisedOrAllottedToOther && showCauseGiven && decide (s18PossessionDay ≤ ejectmentDay)

def wpchCoopSavingText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Section 28(b)"
    pdfFile := wpchPdf
    pdfPage := 10
    verbatim := "(b) any decision of any society as aforesaid approving by a two-thirds majority of its whole membership, a scheme for the re-arrangement of the holdings of all or any members of such society; or" }

/-- s. 28(b): Co-operative Society consolidation scheme saved when approved by at least `2/3`
of its whole membership. -/
def wpchCoopSchemeSaved (isRegisteredCoop : Bool) (wholeMembership approving : Nat) : Bool :=
  isRegisteredCoop && fractionMet 2 3 wholeMembership approving

def wpchProceedingsBarsText : StatutoryText :=
  { act := "West Pakistan Consolidation of Holdings Ordinance, 1960 (W.P. Ord. VI of 1960)"
    citation := "Sections 22, 23, 24, and 26"
    pdfFile := wpchPdf
    pdfPage := 10
    verbatim := "(a) an instrument in writing shall not be necessary in order to give effect to a transfer involved in carrying out any scheme of consolidation of holdings; and (b) if any instrument is executed, it shall not require registration. | When an application for the consolidation of holdings has been made and it has been duly admitted, partition proceedings in respect of the estate or sub-division which will be affected by the scheme shall not be commenced, and all pending proceedings shall remain in abeyance till the conclusion of the consolidation proceedings. | no land-owner or tenant having a right of occupancy upon whom the scheme will be binding shall have power, without the sanction of the Consolidation Officer, during the pendency of the consolidation proceedings, to transfer or otherwise deal with any part of his holding or tenancy so as to affect the rights of any other land-owner or tenant having a right of occupancy therein under the scheme of consolidation. | No Civil Court shall entertain any suit or application to obtain a decision or order in respect of any matter which Government or the Board of Revenue or any officer is, by this Ordinance, empowered to determine, decide or dispose of." }

/-- ss. 22–24 & 26: Consolidation-proceedings procedural gates — partition proceedings stay
once admitted (s. 23); pending-proceeding transfer affecting other rights requires
Consolidation Officer sanction (s. 24); Civil Court jurisdiction barred for matters
empowered under the Ordinance (s. 26). -/
def wpchPartitionPermitted (applicationAdmitted consolidationConcluded : Bool) : Bool :=
  (!applicationAdmitted) || consolidationConcluded

def wpchPendingTransferPermitted
    (consolidationPending affectsOtherRights underSchemeSanctionedByCO : Bool) : Bool :=
  (!consolidationPending) || (!affectsOtherRights) || underSchemeSanctionedByCO

/-- **s. 1(2) Tribal Area exclusion:** the Ordinance does not apply inside the Tribal Area. -/
theorem wpch_tribal_area_excluded (inWP : Bool) :
    wpchAppliesToArea inWP true = false := by
  unfold wpchAppliesToArea
  exact z_and_false_right inWP

/-- **s. 4(2) `51%` implies strict majority:** any count meeting the `51%` threshold strictly
exceeds half of the total (`total < 2 * count`). -/
theorem wpch_fifty_one_percent_implies_strict_majority {total count : Nat}
    (h : wpchFiftyOnePercentMet total count = true) :
    strictMajority total count = true := by
  have hlt0 : 0 < total := of_decide_eq_true (z_and_left (z_and_left h))
  have hle : count ≤ total := of_decide_eq_true (z_and_right (z_and_left h))
  have h51 : 51 * total ≤ 100 * count := of_decide_eq_true (z_and_right h)
  have h50lt : 50 * total < 51 * total := by
    have hsplit : 51 * total = 50 * total + total := by
      change (50 + 1) * total = 50 * total + total
      rw [Statutes.z_add_mul, Nat.one_mul]
    rw [hsplit]
    exact Nat.lt_add_of_pos_right hlt0
  have h50lt100 : 50 * total < 50 * (2 * count) := by
    have h100 : 100 * count = 50 * (2 * count) := by
      rw [← Statutes.z_mul_assoc]
    rw [← h100]
    exact Nat.lt_of_lt_of_le h50lt h51
  have hstrict : total < 2 * count := by
    by_cases hc : total < 2 * count
    · exact hc
    · have hge : 2 * count ≤ total := Nat.le_of_not_lt hc
      exact absurd h50lt100 (Nat.not_lt_of_ge (Nat.mul_le_mul_left 50 hge))
  exact z_and_intro (z_and_intro (decide_eq_true hlt0) (decide_eq_true hle))
    (decide_eq_true hstrict)

/-- **s. 4(2) dual `51%` consent gate:** when the Board of Revenue has not moved suo motu,
deeming an application on behalf of all land-owners requires BOTH `≥ 51%` of land-owners AND
`≥ 51%` of the cultivated area (hence strict majorities of both). -/
theorem wpch_owner_moved_deemed_all_implies_both_strict_majorities
    {totO conO totA conA : Nat}
    (h : wpchDeemedOnBehalfOfAll false totO conO totA conA = true) :
    strictMajority totO conO = true ∧ strictMajority totA conA = true := by
  unfold wpchDeemedOnBehalfOfAll at h
  exact ⟨wpch_fifty_one_percent_implies_strict_majority (z_and_left h),
         wpch_fifty_one_percent_implies_strict_majority (z_and_right h)⟩

/-- **s. 11(2) proviso finality:** when the Collector confirms the Consolidation Officer's
order on appeal, no second appeal lies regardless of timeliness. -/
theorem wpch_confirmed_order_bars_second_appeal (orderDay appealDay copyDays : Nat)
    (condoned : Bool) :
    wpchSecondAppealCompetentAndTimely true orderDay appealDay copyDays condoned = false := rfl

/-- **s. 11 vs. s. 13(1)(b) base-clock hierarchy:** on the **base clocks only** (no copying time,
`copyDays = 0`, and no s. 5 condonation), any date timely under the 60-day appeal clock is also
timely under the 90-day Board of Revenue revision clock. (With copying time or condonation the
implication can fail, because s. 13(1)(b) has no matching s. 11(4) Limitation Act import.) -/
theorem wpch_appeal_timely_implies_revision_timely {orderDay day : Nat}
    (h : wpchAppealTimely orderDay day 0 false = true) :
    wpchBoardRevisionApplicationTimely orderDay day = true :=
  withinWindow_wider (by decide +kernel : 60 + 0 ≤ 90) (z_and_right h)

/-- **s. 11(4) copying-time / condonation divergence:** an appeal on day 100 from an order on
day 0 is timely with 40 copying days (or with s. 5 condonation), whereas a revision application
on the same day is out of the 90-day s. 13(1)(b) clock. -/
theorem wpch_copy_time_extends_appeal_not_revision :
    wpchAppealTimely 0 100 40 false = true ∧
    wpchAppealTimely 0 100 0 true = true ∧
    wpchAppealTimely 0 100 0 false = false ∧
    wpchBoardRevisionApplicationTimely 0 100 = false := by
  decide +kernel

/-- **s. 18-A possession-date floor:** summary ejectment before the s. 18 possession date is
always unlawful. -/
theorem wpch_ejectment_before_s18_unlawful (u sc : Bool) {s18 ej : Nat} (hlt : ej < s18) :
    wpchSummaryEjectmentLawful u sc s18 ej = false := by
  unfold wpchSummaryEjectmentLawful
  rw [decide_eq_false (Nat.not_le_of_gt hlt), z_and_false_right]

theorem wpch_all_boundaries :
    wpchAppliesToArea true false = true ∧
    wpchAppliesToArea true true = false ∧
    wpchOwnerApplicationEligible 2 10 10 = true ∧
    wpchOwnerApplicationEligible 1 10 10 = false ∧
    wpchFiftyOnePercentMet 100 51 = true ∧
    wpchFiftyOnePercentMet 100 50 = false ∧
    wpchFiftyOnePercentMet 0 0 = false ∧
    wpchDeemedOnBehalfOfAll false 100 51 100 51 = true ∧
    wpchDeemedOnBehalfOfAll false 100 51 100 50 = false ∧
    wpchDeemedOnBehalfOfAll true 0 0 0 0 = true ∧
    wpchConfirmedSchemeScope false 100 51 100 50 = .applicantsAndConsentingOwnersOnly ∧
    wpchConsolidationOfficerMayConfirm false false = true ∧
    wpchConsolidationOfficerMayConfirm true true = true ∧
    wpchConsolidationOfficerMayConfirm true false = false ∧
    wpchAppealTimely 10 70 0 false = true ∧ wpchAppealTimely 10 71 0 false = false ∧
    wpchAppealTimely 10 75 5 false = true ∧ wpchAppealTimely 10 76 5 false = false ∧
    wpchAppealTimely 10 500 0 true = true ∧ wpchAppealTimely 10 9 0 true = false ∧
    wpchSecondAppealCompetentAndTimely false 10 70 0 false = true ∧
    wpchSecondAppealCompetentAndTimely false 10 72 2 false = true ∧
    wpchSecondAppealCompetentAndTimely true 10 70 0 false = false ∧
    wpchBoardRevisionApplicationTimely 10 100 = true ∧
    wpchBoardRevisionApplicationTimely 10 101 = false ∧
    wpchRevisionOrderLawful true false = false ∧
    wpchRevisionOrderLawful true true = true ∧
    wpchSummaryEjectmentLawful true true 50 50 = true ∧
    wpchSummaryEjectmentLawful true true 50 49 = false ∧
    wpchCoopSchemeSaved true 30 20 = true ∧
    wpchCoopSchemeSaved true 30 19 = false ∧
    wpchPartitionPermitted true false = false ∧
    wpchPartitionPermitted true true = true ∧
    wpchPendingTransferPermitted true true false = false ∧
    wpchPendingTransferPermitted true true true = true := by
  decide +kernel

/-! ## 2. West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)

*Primary-source findings:* (i) s. 16(1) sets **60 days** for appeals to the Commissioner and
**90 days** for appeals to the Board of Revenue (not 30/90 days); (ii) s. 6(3) prints
`"sub-section (1)"` although the 30-day deposit period appears in sub-section `(2)(a)`. -/

def wprrmExtentText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Section 1(2)"
    pdfFile := wprrmPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas." }

/-- s. 1(2): Territorial extent — West Pakistan excluding the Tribal Areas. -/
def wprrmAppliesToArea (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && (!inTribalAreas)

def wprrmRedemptionText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Section 3 (with Explanations I–II) and Section 6(1)"
    pdfFile := wprrmPdf
    pdfPage := 4
    verbatim := "After the principal money becomes due and before a suit for redemption is barred, a mortgagor of land not exceeding fifty acres in area or of land the principal money secured by which does not exceed five thousand rupees, may apply to the Collector for an order directing that the mortgage be redeemed and that he be put in possession. Explanation I__ The area of any share in the common land of the village or of a sub-division appertaining thereto and mortgaged with the land, shall not be taken into consideration while determining the area of the land mortgaged. Explanation II__ This section shall not apply to usufructuary mortgage effected for a specific number of years and intended to terminate without the repayment of any part of its consideration. | (1) Where the Collector makes an order for the redemption of a mortgage, and the whole of the mortgage amount found due has been deposited with him, the order shall direct that such amount be paid to the mortgagee and the excess amount, if any, deposited by the mortgagor be refunded to him." }

def wprrmDepositAndSuitText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Sections 6(2)(a), 6(3), 7 Proviso, 8, and 10"
    pdfFile := wprrmPdf
    pdfPage := 5
    verbatim := "(a) that a sum which together with the sum already deposited will equal the mortgage amount found due be deposited with the Collector by the mortgagor within thirty days or within such further period as may be specified by the Collector in this behalf; | (3) If the mortgage amount and the costs (if any) are not deposited within the period specified in sub-section (1), the petition shall be dismissed with costs. | Provided that notwithstanding the provisions of Article 14 of Schedule I of the Limitation Act of 1908, a mortgagor may file a suit for the redemption of his mortgaged land within the unexpired period of limitation fixed by law for the redemption of the mortgaged lands. | The dismissal of a petition under this Chapter shall bar any further petition under this Chapter by the same petitioner or his representative in interest in respect of the same mortgage. | The mortgagor of any subsisting usufructuary mortgage not less than twenty years old, or of any usufructuary mortgage the period whereof has expired, may present a petition to the Collector for the restitution of possession of the mortgaged land. Explanation. A mortgage shall be deemed to subsist for the purposes of this Chapter notwithstanding a decree or order for its redemption having been passed; provided that redemption has not taken place before the presentation of a petition under this section." }

/-- s. 3 Explanation I: Common village/sub-division land (`shamilat`) mortgaged with the land
is excluded when testing the 50-acre threshold. -/
def wprrmEffectiveAreaAcres (totalMortgagedAcres commonLandShareAcres : Nat) : Nat :=
  totalMortgagedAcres - commonLandShareAcres

/-- s. 3 & Explanations I–II: Chapter II Collector redemption eligibility — disjunctive gate
(`effectiveArea ≤ 50 acres` OR `principalSecured ≤ Rs. 5,000`), excluding self-terminating
fixed-term usufructuary mortgages. -/
def wprrmRedemptionEligible (principalDue suitNotBarred isSelfTerminatingUsufructuary : Bool)
    (totalAcres commonShareAcres principalRs : Nat) : Bool :=
  principalDue && suitNotBarred && (!isSelfTerminatingUsufructuary) &&
    (decide (wprrmEffectiveAreaAcres totalAcres commonShareAcres ≤ 50) ||
     decide (principalRs ≤ 5000))

/-- s. 6(1)–(2): Refund of excess deposit and balance shortfall payable on redemption order. -/
def wprrmExcessRefundRs (depositedRs foundDueRs : Nat) : Nat :=
  depositedRs - foundDueRs

def wprrmShortfallRs (depositedRs foundDueRs : Nat) : Nat :=
  foundDueRs - depositedRs

/-- s. 6(2)(a): Default 30-day deposit clock for any balance found due, extendable by such
further period (`extraDays`) as the Collector specifies. -/
def wprrmBalanceDepositTimely (orderDay depositDay extraDays : Nat) : Bool :=
  withinWindow orderDay depositDay (30 + extraDays)

/-- s. 7 Proviso: Mortgagor's redemption suit survives Limitation Act Art. 14 so long as the
unexpired period of limitation for redemption has not run. s. 8: Dismissal bars any second
Chapter II petition on the same mortgage. -/
def wprrmMortgagorSuitSavedByProviso (withinUnexpiredRedemptionLimitation : Bool) : Bool :=
  withinUnexpiredRedemptionLimitation

def wprrmSecondRedemptionPetitionAllowed (priorPetitionDismissed : Bool) : Bool :=
  !priorPetitionDismissed

def wprrmRestitutionAndAppealText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Sections 11, 12, 13 Proviso, and 14(1)–(2)"
    pdfFile := wprrmPdf
    pdfPage := 6
    verbatim := "Where the Collector is satisfied that a petition is not in respect of a subsisting usufructuary mortgage not less than twenty years old, or a usufructuary mortgage the period whereof has expired, he shall dismiss the petition, recording his reasons for such order. | If the Collector finds that the application is in respect of mortgaged land the possession whereof has remained with the mortgagee for a period of not less than twenty years, or is in respect of mortgaged land the term of the mortgage whereof has expired, he shall notwithstanding anything contained in any other enactment for the time being in force or any contract or decree or order of any Court,__ (a) order that the mortgage shall be extinguished without payment of the mortgage money or any part thereof; (b) in case of an express contract to the effect that the mortgagee shall be entitled to compensation for improvements made by him in the mortgaged land determine the amount of such compensation; | Provided that if a petitioner fails to deposit the amount within six months, his petition may be dismissed. | (2) Save as otherwise provided by this Act, an appeal shall lie to the Board of Revenue from every order passed in appeal by the Commissioner, on any one of the following grounds, namely:__ (a) the decision being contrary to law or to some usage having the force of law; (b) the decision having failed to determine some material issue of law or usage having the force of law; (c) a substantial error or defect in the procedure provided by this Act or by any other law for the time being in force, which possibly have produced an error or defect in the decision of the case." }

def wprrmLimitationAndBarText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Sections 15(3) Proviso, 16(1)–(3), and 17"
    pdfFile := wprrmPdf
    pdfPage := 7
    verbatim := "Provided that no order shall be passed under this section reversing or modifying any proceedings or order of a subordinate Revenue Officer and affecting any question of right between private persons without giving those persons an opportunity of being heard. | (1) The period of limitation for an appeal under section 14 shall run from the date of the order appealed against, and shall be__ (i) sixty days, when the appeal lies to the Commissioner; (ii) ninety days, when the appeal lies to the Board of Revenue. (2) In computing the period of limitation for an appeal under this section, the period requisite for obtaining copies of the order appealed against shall be excluded. (3) The provisions of section 5 of the Limitation Act, 1908, shall apply to appeals under this Chapter. | No Civil Court shall have jurisdiction to entertain any claim or enforce any right under a mortgage declared extinguished under this Chapter or to question the validity of any proceedings under this Chapter." }

/-- ss. 10–11: Chapter III restitution **petition gate** — the petition must concern a subsisting
usufructuary mortgage (not already redeemed, even if a redemption decree exists) that is
**`≥ 20 years old`** (`mortgageAgeYears`, completed years since the mortgage was effected) OR whose
term has expired; otherwise the Collector must dismiss it under s. 11. -/
def wprrmRestitutionPetitionMaintainable (isUsufructuary redeemedBeforePetition termExpired : Bool)
    (mortgageAgeYears : Nat) : Bool :=
  isUsufructuary && (!redeemedBeforePetition) && (decide (20 ≤ mortgageAgeYears) || termExpired)

/-- s. 12: **Extinguishment order** — the Collector orders extinguishment without payment when
the mortgaged land has remained in the **mortgagee's possession** for `≥ 20 years`
(`mortgageePossessionYears`, completed years of possession) OR the mortgage term has expired.
This is a distinct test from the s. 10 mortgage-age test (possession may have begun after the
mortgage was effected). -/
def wprrmExtinguishmentOrderAvailable (termExpired : Bool) (mortgageePossessionYears : Nat) : Bool :=
  decide (20 ≤ mortgageePossessionYears) || termExpired

/-- ss. 10–12 combined: restitution (extinguishment) is granted iff the petition is maintainable
under ss. 10–11 (mortgage age) AND the s. 12 order is available (mortgagee possession). -/
def wprrmRestitutionEligible (isUsufructuary redeemedBeforePetition termExpired : Bool)
    (mortgageAgeYears mortgageePossessionYears : Nat) : Bool :=
  wprrmRestitutionPetitionMaintainable isUsufructuary redeemedBeforePetition termExpired
      mortgageAgeYears &&
    wprrmExtinguishmentOrderAvailable termExpired mortgageePossessionYears

/-- s. 13 Proviso: "within six months" deposit clock for improvement compensation fixed under
s. 12(b). `completedMonthsSinceOrder` / `extraDays` measure the **elapsed** time from the order
to the deposit (anniversary-to-anniversary), not calendar month labels. -/
def wprrmCompensationDepositTimely (completedMonthsSinceOrder extraDays : Nat) : Bool :=
  elapsedWithinUnits completedMonthsSinceOrder extraDays 6

/-- s. 14(2): Second appeal to Board of Revenue lies only on a ground in clauses (a)–(c). -/
def wprrmSecondAppealCompetent (contraryToLaw failedMaterialIssue proceduralDefect : Bool) : Bool :=
  contraryToLaw || failedMaterialIssue || proceduralDefect

/-- s. 16(1)(i) & (2): Appeal to Commissioner — **60 days** from order, excluding copying time
(`copyingDays`, with s. 5 Limitation Act condonation external under s. 16(3)). -/
def wprrmCommissionerAppealTimely (orderDay appealDay copyingDays : Nat) : Bool :=
  withinWindow orderDay appealDay (60 + copyingDays)

/-- s. 16(1)(ii) & (2): Second appeal to Board of Revenue — **90 days** from order, excluding
copying time. -/
def wprrmBoardAppealTimely (orderDay appealDay copyingDays : Nat) : Bool :=
  withinWindow orderDay appealDay (90 + copyingDays)

def wprrmInterestAndDepositProtectionText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Section 9"
    pdfFile := wprrmPdf
    pdfPage := 5
    verbatim := "When the petitioner has deposited with the Collector the sum declared by the Collector to be due on the mortgage, and such sum is accepted by the mortgagee, or is found by the Collector to be the sum actually due interest on the mortgage shall cease from the date of the deposit." }

def wprrmDepositReturnAndImmunityText : StatutoryText :=
  { act := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964 (W.P. Act XIX of 1964)"
    citation := "Sections 21 and 22"
    pdfFile := wprrmPdf
    pdfPage := 8
    verbatim := "If the Collector dismisses a petition under this Act, he shall order that the sum deposited by the petitioner be returned to him. | No sum deposited with the Collector by a petitioner under the provisions of this Act shall be attached by any Court or Revenue Officer." }

/-- s. 9: Interest on the mortgage ceases from the deposit date once the declared sum is
deposited and either accepted by the mortgagee or found by the Collector to be actually due.
ss. 21–22: Dismissed-petition deposit must be returned; no deposit with the Collector may be
attached by any Court or Revenue Officer. -/
def wprrmInterestCeases (declaredSumDeposited acceptedByMortgagee foundActuallyDue : Bool) : Bool :=
  declaredSumDeposited && (acceptedByMortgagee || foundActuallyDue)

def wprrmDepositAttachable : Bool := false

/-- **s. 3 Explanation I monotonicity:** excluding a mortgaged common-land share (`shamilat`)
never increases effective acreage, and therefore preserves the `≤ 50`-acre gate: whenever the
total mortgaged area is `≤ 50` acres, the effective area is too. -/
theorem wprrm_common_land_exclusion_le_total (totalAcres commonShareAcres : Nat) :
    wprrmEffectiveAreaAcres totalAcres commonShareAcres ≤ totalAcres ∧
    (totalAcres ≤ 50 → wprrmEffectiveAreaAcres totalAcres commonShareAcres ≤ 50) :=
  ⟨z_sub_le totalAcres commonShareAcres,
   fun h => Nat.le_trans (z_sub_le totalAcres commonShareAcres) h⟩

/-- **s. 6(1)–(2) deposit accounting conservation:** `deposited + shortfall = foundDue + refund`
for every deposit and assessed mortgage debt. -/
theorem wprrm_deposit_shortfall_refund_identity (deposited foundDue : Nat) :
    deposited + wprrmShortfallRs deposited foundDue =
    foundDue + wprrmExcessRefundRs deposited foundDue := by
  unfold wprrmShortfallRs wprrmExcessRefundRs
  by_cases h : deposited ≤ foundDue
  · rw [z_sub_eq_zero_of_le h, Nat.add_zero, Nat.add_comm, Statutes.z_sub_add_cancel h]
  · have hlt : foundDue ≤ deposited := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [z_sub_eq_zero_of_le hlt, Nat.add_zero, Nat.add_comm foundDue (deposited - foundDue),
        Statutes.z_sub_add_cancel hlt]

/-- **s. 3 Explanation II exclusion:** self-terminating fixed-term usufructuary mortgages are
always outside Chapter II redemption regardless of acreage or principal. -/
theorem wprrm_self_terminating_excluded (due ok : Bool) (tot com prin : Nat) :
    wprrmRedemptionEligible due ok true tot com prin = false := by
  unfold wprrmRedemptionEligible
  cases due <;> cases ok <;> rfl

/-- **s. 16(1) appeal-clock hierarchy:** for any copying time, a date timely for the 60-day
Commissioner appeal is also timely for the 90-day Board of Revenue appeal. -/
theorem wprrm_commissioner_timely_implies_board_timely {o a c : Nat}
    (h : wprrmCommissionerAppealTimely o a c = true) :
    wprrmBoardAppealTimely o a c = true :=
  withinWindow_wider (Nat.add_le_add_right (by decide +kernel : 60 ≤ 90) c) h

theorem wprrm_all_boundaries :
    wprrmAppliesToArea true false = true ∧ wprrmAppliesToArea true true = false ∧
    wprrmRedemptionEligible true true false 60 10 20000 = true ∧
    wprrmRedemptionEligible true true false 61 10 20000 = false ∧
    wprrmRedemptionEligible true true false 120 0 5000 = true ∧
    wprrmRedemptionEligible true true false 120 0 5001 = false ∧
    wprrmRedemptionEligible true true true 10 0 1000 = false ∧
    wprrmBalanceDepositTimely 10 40 0 = true ∧
    wprrmBalanceDepositTimely 10 41 0 = false ∧
    wprrmBalanceDepositTimely 10 55 15 = true ∧
    wprrmSecondRedemptionPetitionAllowed true = false ∧
    wprrmSecondRedemptionPetitionAllowed false = true ∧
    wprrmRestitutionEligible true false false 20 20 = true ∧
    wprrmRestitutionEligible true false false 19 25 = false ∧
    wprrmRestitutionEligible true false false 25 19 = false ∧
    wprrmRestitutionPetitionMaintainable true false false 25 = true ∧
    wprrmExtinguishmentOrderAvailable false 19 = false ∧
    wprrmRestitutionEligible true false true 5 0 = true ∧
    wprrmRestitutionEligible true true true 30 30 = false ∧
    wprrmCompensationDepositTimely 5 30 = true ∧
    wprrmCompensationDepositTimely 6 0 = true ∧
    wprrmCompensationDepositTimely 6 1 = false ∧
    wprrmCommissionerAppealTimely 100 160 0 = true ∧
    wprrmCommissionerAppealTimely 100 161 0 = false ∧
    wprrmCommissionerAppealTimely 100 165 5 = true ∧
    wprrmBoardAppealTimely 100 190 0 = true ∧
    wprrmBoardAppealTimely 100 191 0 = false ∧
    wprrmSecondAppealCompetent false false false = false ∧
    wprrmSecondAppealCompetent false true false = true ∧
    wprrmInterestCeases true true false = true ∧
    wprrmInterestCeases true false true = true ∧
    wprrmInterestCeases true false false = false ∧
    wprrmDepositAttachable = false := by
  decide +kernel

/-! ## 3. West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)

*Primary-source findings:* Schedule Tables 1–5 are expressly applicable only to Islamabad Capital
Territory (Table 1 fn. 1 prints `"Finance Act 2019 (Act No. V of 2026)"`; Table 2 is effective
01-07-2026 per Finance Act 2026, Act XLIII of 2026). Table 5 row 6 (`exceeding 8120 KG`,
Rs. 12,000) prints **no upper bound**: read literally it overlaps row 7 (`> 8120 Kg` to
`12000 Kg`, Rs. 12,000) **and** rows 8 (`> 12000 Kg` to `16000 Kg`, Rs. 18,000) and 9
(`> 16000 Kg`, Rs. 24,000), which fix **different** rates — a genuine conflict that the model
resolves in favour of the more specific upper-band rows 7–9. -/

def wpmvtExtentText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Section 1(2)"
    pdfFile := wpmvtPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan except the Tribal Areas." }

def wpmvtQuartersAndDeclText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Sections 3(1), 4(1)–(2), and 5"
    pdfFile := wpmvtPdf
    pdfPage := 3
    verbatim := "A tax shall be leviable on every motor vehicle, in equal instalments for quarterly periods, commencing on the first day of July, the first day of October, the first day of January and the first day of April, at the rate specified in the Schedule to this Act: | Provided further that any broken period in such quarterly periods shall, for the purpose of levying the tax be considered as full period. | shall deliver the declaration as filled up and signed by him to the licensing officer before the expiry of twenty-one days from the day of his commencing to keep the motor vehicle for use. | (2) The tax to which he appears by such declaration to be liable shall be paid by the person keeping the motor vehicle, if for the first quarterly period, before the 31st day of July if for the second quarterly period, before the 31st day of October, if for the third quarterly period, before the 31st day of January and if for the fourth quarterly period, before the 30th day of April: Provided that if such person commences to keep the motor vehicle for use after the commencement of this Act he shall pay the first instalment due before the expiration of twenty-one days from the day of his commencing to keep the motor vehicle for use. | Such person shall deliver the additional declaration so filled up and signed and pay such additional tax as by the last mentioned declaration appears to be payable by him to the licensing officer before the expiration of twenty-one days from the day of his becoming so liable as aforesaid: Provided that when payment is made of additional tax by reason of any change in the character of any motor vehicle, an allowance shall be made for the tax already paid." }

inductive WpmvtQuarter where
  | q1July
  | q2October
  | q3January
  | q4April
  deriving DecidableEq, Repr

/-- s. 3(1) & s. 4(2): Statutory fiscal quarters and the day-of-month before which each
quarterly instalment must be paid (31st July, 31st October, 31st January, 30th April). -/
def wpmvtQuarterStartMonth : WpmvtQuarter → Nat
  | .q1July => 7
  | .q2October => 10
  | .q3January => 1
  | .q4April => 4

def wpmvtQuarterDueBeforeDay : WpmvtQuarter → Nat
  | .q1July => 31
  | .q2October => 31
  | .q3January => 31
  | .q4April => 30

/-- s. 4(2): Payment in the due month is timely iff paid on day `1 ≤ day < dueBeforeDay`
(`"before the 31st/30th day"`). -/
def wpmvtQuarterlyPaymentTimely (q : WpmvtQuarter) (dayOfDueMonth : Nat) : Bool :=
  decide (1 ≤ dayOfDueMonth) && decide (dayOfDueMonth < wpmvtQuarterDueBeforeDay q)

/-- ss. 4(1), 4(2) proviso, & 5: 21-day clock for initial declaration / first instalment on
commencing to keep a vehicle, and for additional declaration & tax upon extra vehicles or
change of character. -/
def wpmvtDeclarationOrAdditionalTimely (triggerDay actionDay : Nat) : Bool :=
  withinWindow triggerDay actionDay 21

/-- s. 5 Proviso: Net additional tax payable on change of vehicle character after deducting tax
already paid. -/
def wpmvtChangeCharacterNetTaxRs (newTaxRs alreadyPaidRs : Nat) : Nat :=
  newTaxRs - alreadyPaidRs

def wpmvtSpecialNoticeAndPenaltiesText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Sections 6, 7, 8(1)–(2), and 9"
    pdfFile := wpmvtPdf
    pdfPage := 4
    verbatim := "before the expiration of fourteen days from the date of the service of such special notice. | The licence shall be dated on the day of granting the same and shall expire on the 30th day of June next following. | and may also impose a penalty which may extend to twice the amount of the tax to which he is found liable. (2) The tax or additional tax imposed shall be payable before the expiry of fourteen days from the date of order of the licensing officer. | shall be liable to pay, in addition to any arrear of tax that may be due from him, a penalty which may extend to an amount equal to twice the amount of the tax to which he is liable." }

/-- ss. 6 & 8(2): 14-day clock for complying with a special notice (s. 6) or paying assessed
tax/additional tax after a s. 8 order. -/
def wpmvtFourteenDayClockTimely (triggerDay complyDay : Nat) : Bool :=
  withinWindow triggerDay complyDay 14

/-- ss. 8(1) & 9: Administrative penalty ceiling — may extend up to **twice (`2×`)** the tax
found liable. -/
def wpmvtAdminPenaltyLawful (taxLiableRs penaltyRs : Nat) : Bool :=
  decide (penaltyRs ≤ 2 * taxLiableRs)

def wpmvtAppealAndExemptionsText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Sections 12(1)–(2) and 13(2)–(4)"
    pdfFile := wpmvtPdf
    pdfPage := 5
    verbatim := "(1) Any person aggrieved by an order relating to the assessment, imposition or recovery of tax or penalty may, within a period of thirty days from the date of such order, appeal from such order to the Deputy Director. (2) The Director may either of his own accord or on receiving a petition from the aggrieved party, at any time revise an appellate order passed by the Deputy Director under sub-section (1): Provided that no order shall be made by the Director under this sub-section without giving the aggrieved party an opportunity of being heard. | (2) Whoever becomes liable to pay a quarterly instalment of tax, but proves to the satisfaction of the licensing officer that he has not used or permitted the use of the motor vehicle throughout the quarterly period preceding shall be entitled to receive an order in writing from the licensing officer exempting him from liability to pay such first mentioned quarterly installment | (3) Whoever becomes liable to pay a quarterly instalment of tax in respect of a motor vehicle, but prove to the satisfaction of the licensing officer that he has paid a tax imposed by a municipality, or a cantonment authority, in respect of the same motor vehicle, and for the whole or part of the quarter for which the installment of tax is due, then the amount of the municipal tax paid for the said period shall be deducted from the quarterly instalment of tax | (4) Nothing in this Act shall apply to a tractor or a trailer attached to a tractor used for the purpose of the agriculture." }

/-- s. 12(1)–(2): 30-day appeal to the Deputy Director from an assessment, imposition, or
recovery order; Director revision under s. 12(2) Proviso requires giving the aggrieved party
an opportunity of being heard. -/
def wpmvtAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

def wpmvtDirectorRevisionLawful (hearingGiven : Bool) : Bool :=
  hearingGiven

/-- s. 13(2)–(4): Net quarterly tax payable after agricultural-tractor exclusion, full-quarter
non-use exemption, and municipal/cantonment tax deduction. -/
def wpmvtNetQuarterlyTaxRs (quarterlyTaxRs municipalTaxPaidRs : Nat)
    (unusedAllPrecedingQuarter isAgriculturalTractorOrTrailer : Bool) : Nat :=
  if isAgriculturalTractorOrTrailer || unusedAllPrecedingQuarter then 0
  else quarterlyTaxRs - municipalTaxPaidRs

def wpmvtRulePunishmentText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Section 16(1)–(2)"
    pdfFile := wpmvtPdf
    pdfPage := 6
    verbatim := "(1) In making any rule under the preceding section, the Government may direct that any person contravening the rule shall be punished with fine which may extend to twenty rupees and in the event of any subsequent conviction for the same offence, with a fine which may extend to one hundred rupees. (2) No court inferior to that of a Magistrate of the Second Class shall try any offence punishable under this Act." }

/-- s. 16(1)–(2): Rule-contravention fine bands (Rs. 20 first / Rs. 100 subsequent) and the
`"No court inferior to that of a Magistrate of the Second Class"` trial floor (Magistrates of the
First or Second Class and superior courts are competent; a Third Class Magistrate is not). -/
def wpmvtRuleFirstOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 20, mode := .fineOnly }

def wpmvtRuleSubsequentOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 100, mode := .fineOnly }

def wpmvtTrialCourtCompetent (court : CriminalCourtTier) : Bool :=
  courtNotInferiorTo .magistrateSecondClass court

def wpmvtIctTables1And2Text : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Schedule, Tables 1 and 2 (ICT only)"
    pdfFile := wpmvtPdf
    pdfPage := 8
    verbatim := "1. Motor Cycle and Scooter Upto 200 cc 1,000 (lifetime) 2. Motor Cycle and Scooter from 201 cc to 400 cc 2000 (lifetime) 3. Motor Cycle and Scooter from 401 and above 5000 (lifetime) Provided that quarterly rates under section 3 shall not be applicable to lifetime tax. | 1 Engine capacity upto 1000 CC 20,000 Life Time 2 Engine capacity from 1001 to 1300 cc 0.25 % of Invoice Value Per Annum | 5 Engine capacity from 2001 to 2500 cc 0.35 % of invoice Value Per Annum 6 Engine capacity from 2501 and above 0.35 % of invoice Value Per Annum" }

def wpmvtIctTables3And4Text : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Schedule, Tables 3 and 4 (ICT only)"
    pdfFile := wpmvtPdf
    pdfPage := 9
    verbatim := "1 Engine capacity upto 1000 CC 600 2 Exceeding 1000cc but not more than 1300cc 1,000 3 Exceeding 1300cc but not more than 1500cc 1,700 4 Exceeding 1500cc but not more than 2000cc 2,500 5 Exceeding 2000cc but not more than 2500cc 3,400 6 Exceeding 2500cc 4,200 | 1 Vehicle (8 seater) 350 2 Vehicle (13 seater) 400 3 Vehicle (15 seater) 500 4 Vehicle (16 seater) 600 5 Vehicle (42 seater) 700 6 Vehicle (52 seater) 850" }

def wpmvtIctTable5Text : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Schedule, Table 5 (ICT only)"
    pdfFile := wpmvtPdf
    pdfPage := 10
    verbatim := "1 Vehicles not exceeding 1250 KG in laden weight 500 2 Vehicles with maximum laden capacity exceeding 1250 KG but not exceeding 2030 KG 1,000 3 Vehicles with maximum laden capacity exceeding 2030 KG but not exceeding 4060 KG 1,000 4 Vehicles with maximum laden capacity exceeding 4060 KG but not exceeding 6090 KG 6,600 5 Vehicles with maximum laden capacity exceeding 6090 KG but not exceeding 8120 KG 6,600 | 7 Vehicles with maximum laden capacity exceeding 8120 Kg, but not exceeding 12000 Kg 12,000 8 Vehicles with long trailers or other vehicles with maximum laden capacity exceeding 12000 Kg, but not exceeding 16000 Kg 18,000 9 Vehicles with long trailers or other vehicles with maximum laden capacity exceeding 16000 Kg 24,000" }

def wpmvtIctTable5TractorsText : StatutoryText :=
  { act := "West Pakistan Motor Vehicles Taxation Act, 1958 (W.P. Act XXXII of 1958)"
    citation := "Schedule, Table 5, Serial Nos. 10–11 (ICT only)"
    pdfFile := wpmvtPdf
    pdfPage := 11
    verbatim := "10 Tractor (With trolley) 2,600 11 Tractor (Without trolley) 2,600." }

/-- Schedule Table 1 (ICT): Motorcycle / scooter lifetime token tax in rupees. -/
def wpmvtIctMotorcycleLifetimeTaxRs (cc : Nat) : Nat :=
  if cc ≤ 200 then 1000
  else if cc ≤ 400 then 2000
  else 5000

/-- Schedule Table 2 (ICT, w.e.f. 01-07-2026): Motor vehicle tax structure — `≤ 1000 cc` flat
lifetime Rs. 20,000; `1001–2000 cc` `25 bps` (`0.25%`) of invoice value p.a.; `> 2000 cc`
`35 bps` (`0.35%`) of invoice value p.a. -/
inductive WpmvtIctCarTax where
  | lifetimeRs (amount : Nat)
  | annualInvoiceBps (bps : Nat)
  deriving DecidableEq, Repr

def wpmvtIctCarTaxRate (cc : Nat) : WpmvtIctCarTax :=
  if cc ≤ 1000 then .lifetimeRs 20000
  else if cc ≤ 2000 then .annualInvoiceBps 25
  else .annualInvoiceBps 35

/-- Schedule Table 3 (ICT): Motor cab annual tax in rupees. -/
def wpmvtIctMotorCabTaxRs (cc : Nat) : Nat :=
  if cc ≤ 1000 then 600
  else if cc ≤ 1300 then 1000
  else if cc ≤ 1500 then 1700
  else if cc ≤ 2000 then 2500
  else if cc ≤ 2500 then 3400
  else 4200

/-- Schedule Table 4 (ICT): Public service vehicle per-seat annual tax in rupees across the
six scheduled seating capacities (8, 13, 15, 16, 42, 52 seats). -/
inductive WpmvtIctPsvClass where
  | seats8
  | seats13
  | seats15
  | seats16
  | seats42
  | seats52
  deriving DecidableEq, Repr

def wpmvtIctPsvPerSeatTaxRs : WpmvtIctPsvClass → Nat
  | .seats8 => 350
  | .seats13 => 400
  | .seats15 => 500
  | .seats16 => 600
  | .seats42 => 700
  | .seats52 => 850

def wpmvtIctPsvSeatCount : WpmvtIctPsvClass → Nat
  | .seats8 => 8
  | .seats13 => 13
  | .seats15 => 15
  | .seats16 => 16
  | .seats42 => 42
  | .seats52 => 52

def wpmvtIctPsvAnnualTaxRs (cls : WpmvtIctPsvClass) : Nat :=
  wpmvtIctPsvSeatCount cls * wpmvtIctPsvPerSeatTaxRs cls

/-- Schedule Table 5 (ICT): Commercial/loading vehicle annual tax in rupees, plus rows 10–11
tractors (Rs. 2,600 whether with or without trolley when NOT exempt as agricultural under
s. 13(4)).

*Row 6 conflict:* row 6 (`exceeding 8120 KG`, Rs. 12,000) has no printed upper bound, so taken
literally it covers every vehicle above 8120 kg and conflicts with rows 8 (`> 12000 kg` to
`16000 kg`, Rs. 18,000) and 9 (`> 16000 kg`, Rs. 24,000), which fix different rates (it merely
duplicates row 7's Rs. 12,000 for `> 8120 kg` to `12000 kg`). This function resolves the
conflict by preferring the more specific upper-band rows 7–9: row 6 is given effect only up to
`12000 kg`, so `12001 kg` pays Rs. 18,000 and `16001 kg` pays Rs. 24,000 (not Rs. 12,000). -/
def wpmvtIctCommercialTaxRs (ladenKg : Nat) : Nat :=
  if ladenKg ≤ 1250 then 500
  else if ladenKg ≤ 4060 then 1000
  else if ladenKg ≤ 8120 then 6600
  else if ladenKg ≤ 12000 then 12000
  else if ladenKg ≤ 16000 then 18000
  else 24000

def wpmvtIctTractorAnnualTaxRs (usedForAgriculture _withTrolley : Bool) : Nat :=
  if usedForAgriculture then 0 else 2600

/-- **s. 13(4) vs. Schedule Table 5 rows 10–11:** an agricultural tractor (with or without
trailer) pays Rs. 0 under s. 13(4), whereas a non-agricultural tractor in ICT pays flat
Rs. 2,600 regardless of trolley attachment. -/
theorem wpmvt_tractor_agri_vs_nonagri (withTrolley : Bool) :
    wpmvtIctTractorAnnualTaxRs true withTrolley = 0 ∧
    wpmvtIctTractorAnnualTaxRs false withTrolley = 2600 :=
  ⟨rfl, rfl⟩

/-- **Schedule Table 3 monotonicity:** higher engine displacement never lowers ICT motor-cab
annual tax. -/
theorem wpmvt_ict_motorcab_tax_mono {c₁ c₂ : Nat} (hle : c₁ ≤ c₂) :
    wpmvtIctMotorCabTaxRs c₁ ≤ wpmvtIctMotorCabTaxRs c₂ := by
  unfold wpmvtIctMotorCabTaxRs
  by_cases h1 : c₁ ≤ 1000
  · rw [if_pos h1]
    by_cases h2 : c₂ ≤ 1000
    · rw [if_pos h2]; exact Nat.le_refl 600
    · rw [if_neg h2]
      by_cases h3 : c₂ ≤ 1300
      · rw [if_pos h3]; decide +kernel
      · rw [if_neg h3]
        by_cases h4 : c₂ ≤ 1500
        · rw [if_pos h4]; decide +kernel
        · rw [if_neg h4]
          by_cases h5 : c₂ ≤ 2000
          · rw [if_pos h5]; decide +kernel
          · rw [if_neg h5]
            by_cases h6 : c₂ ≤ 2500
            · rw [if_pos h6]; decide +kernel
            · rw [if_neg h6]; decide +kernel
  · rw [if_neg h1]
    have h2 : ¬ c₂ ≤ 1000 := fun hc => h1 (Nat.le_trans hle hc)
    rw [if_neg h2]
    by_cases h3 : c₁ ≤ 1300
    · rw [if_pos h3]
      by_cases h4 : c₂ ≤ 1300
      · rw [if_pos h4]; exact Nat.le_refl 1000
      · rw [if_neg h4]
        by_cases h5 : c₂ ≤ 1500
        · rw [if_pos h5]; decide +kernel
        · rw [if_neg h5]
          by_cases h6 : c₂ ≤ 2000
          · rw [if_pos h6]; decide +kernel
          · rw [if_neg h6]
            by_cases h7 : c₂ ≤ 2500
            · rw [if_pos h7]; decide +kernel
            · rw [if_neg h7]; decide +kernel
    · rw [if_neg h3]
      have h4 : ¬ c₂ ≤ 1300 := fun hc => h3 (Nat.le_trans hle hc)
      rw [if_neg h4]
      by_cases h5 : c₁ ≤ 1500
      · rw [if_pos h5]
        by_cases h6 : c₂ ≤ 1500
        · rw [if_pos h6]; exact Nat.le_refl 1700
        · rw [if_neg h6]
          by_cases h7 : c₂ ≤ 2000
          · rw [if_pos h7]; decide +kernel
          · rw [if_neg h7]
            by_cases h8 : c₂ ≤ 2500
            · rw [if_pos h8]; decide +kernel
            · rw [if_neg h8]; decide +kernel
      · rw [if_neg h5]
        have h6 : ¬ c₂ ≤ 1500 := fun hc => h5 (Nat.le_trans hle hc)
        rw [if_neg h6]
        by_cases h7 : c₁ ≤ 2000
        · rw [if_pos h7]
          by_cases h8 : c₂ ≤ 2000
          · rw [if_pos h8]; exact Nat.le_refl 2500
          · rw [if_neg h8]
            by_cases h9 : c₂ ≤ 2500
            · rw [if_pos h9]; decide +kernel
            · rw [if_neg h9]; decide +kernel
        · rw [if_neg h7]
          have h8 : ¬ c₂ ≤ 2000 := fun hc => h7 (Nat.le_trans hle hc)
          rw [if_neg h8]
          by_cases h9 : c₁ ≤ 2500
          · rw [if_pos h9]
            by_cases h10 : c₂ ≤ 2500
            · rw [if_pos h10]; exact Nat.le_refl 3400
            · rw [if_neg h10]; decide +kernel
          · rw [if_neg h9]
            have h10 : ¬ c₂ ≤ 2500 := fun hc => h9 (Nat.le_trans hle hc)
            rw [if_neg h10]; exact Nat.le_refl 4200

/-- **ss. 8(1) & 9 single-penalty `3×` bound:** the tax found liable plus **one** lawful s. 8(1)
or s. 9 administrative penalty (each `≤ 2×` tax) never exceeds three times that tax. This does
not cover cumulative s. 8 + s. 9 penalties on the same tax, nor s. 11(1) costs of recovery. -/
theorem wpmvt_total_with_penalty_le_triple_tax {tax pen : Nat}
    (h : wpmvtAdminPenaltyLawful tax pen = true) :
    tax + pen ≤ 3 * tax := by
  have hpen : pen ≤ 2 * tax := of_decide_eq_true h
  have h3 : 3 * tax = tax + 2 * tax := by
    change (1 + 2) * tax = tax + 2 * tax
    rw [Statutes.z_add_mul, Nat.one_mul]
  rw [h3]
  exact Nat.add_le_add_left hpen tax

/-- **s. 13(2)–(4) exemption & deduction ceiling:** net quarterly tax never exceeds the gross
quarterly instalment, and is zero for agricultural tractors/trailers or full-quarter non-use. -/
theorem wpmvt_net_quarterly_tax_bounds (qTax munTax : Nat) (nonUse agri : Bool) :
    wpmvtNetQuarterlyTaxRs qTax munTax nonUse agri ≤ qTax ∧
    wpmvtNetQuarterlyTaxRs qTax munTax false true = 0 ∧
    wpmvtNetQuarterlyTaxRs qTax munTax true false = 0 := by
  refine ⟨?_, rfl, rfl⟩
  unfold wpmvtNetQuarterlyTaxRs
  cases agri <;> cases nonUse
  · exact z_sub_le qTax munTax
  · exact Nat.zero_le qTax
  · exact Nat.zero_le qTax
  · exact Nat.zero_le qTax

/-- **Schedule Table 1 monotonicity:** higher engine displacement never lowers ICT motorcycle
lifetime token tax. -/
theorem wpmvt_ict_motorcycle_tax_mono {c₁ c₂ : Nat} (hle : c₁ ≤ c₂) :
    wpmvtIctMotorcycleLifetimeTaxRs c₁ ≤ wpmvtIctMotorcycleLifetimeTaxRs c₂ := by
  unfold wpmvtIctMotorcycleLifetimeTaxRs
  by_cases h1 : c₁ ≤ 200
  · rw [if_pos h1]
    by_cases h2 : c₂ ≤ 200
    · rw [if_pos h2]; exact Nat.le_refl 1000
    · rw [if_neg h2]
      by_cases h3 : c₂ ≤ 400
      · rw [if_pos h3]; decide +kernel
      · rw [if_neg h3]; decide +kernel
  · rw [if_neg h1]
    have h2 : ¬ c₂ ≤ 200 := fun hc => h1 (Nat.le_trans hle hc)
    rw [if_neg h2]
    by_cases h3 : c₁ ≤ 400
    · rw [if_pos h3]
      by_cases h4 : c₂ ≤ 400
      · rw [if_pos h4]; exact Nat.le_refl 2000
      · rw [if_neg h4]; decide +kernel
    · rw [if_neg h3]
      have h4 : ¬ c₂ ≤ 400 := fun hc => h3 (Nat.le_trans hle hc)
      rw [if_neg h4]; exact Nat.le_refl 5000

theorem wpmvt_all_boundaries :
    wpmvtQuarterlyPaymentTimely .q1July 30 = true ∧
    wpmvtQuarterlyPaymentTimely .q1July 31 = false ∧
    wpmvtQuarterlyPaymentTimely .q4April 29 = true ∧
    wpmvtQuarterlyPaymentTimely .q4April 30 = false ∧
    wpmvtDeclarationOrAdditionalTimely 5 26 = true ∧
    wpmvtDeclarationOrAdditionalTimely 5 27 = false ∧
    wpmvtFourteenDayClockTimely 5 19 = true ∧
    wpmvtFourteenDayClockTimely 5 20 = false ∧
    wpmvtAdminPenaltyLawful 5000 10000 = true ∧
    wpmvtAdminPenaltyLawful 5000 10001 = false ∧
    wpmvtAppealTimely 10 40 = true ∧ wpmvtAppealTimely 10 41 = false ∧
    sentenceLawful wpmvtRuleFirstOffenceBand 0 20 = true ∧
    sentenceLawful wpmvtRuleFirstOffenceBand 0 21 = false ∧
    sentenceLawful wpmvtRuleSubsequentOffenceBand 0 100 = true ∧
    sentenceLawful wpmvtRuleSubsequentOffenceBand 0 101 = false ∧
    wpmvtTrialCourtCompetent .magistrateFirstClass = true ∧
    wpmvtTrialCourtCompetent .magistrateSecondClass = true ∧
    wpmvtTrialCourtCompetent .superiorCourt = true ∧
    wpmvtTrialCourtCompetent .magistrateThirdClass = false ∧
    wpmvtIctMotorcycleLifetimeTaxRs 200 = 1000 ∧
    wpmvtIctMotorcycleLifetimeTaxRs 201 = 2000 ∧
    wpmvtIctMotorcycleLifetimeTaxRs 401 = 5000 ∧
    wpmvtIctCarTaxRate 1000 = .lifetimeRs 20000 ∧
    wpmvtIctCarTaxRate 1001 = .annualInvoiceBps 25 ∧
    wpmvtIctCarTaxRate 2001 = .annualInvoiceBps 35 ∧
    wpmvtIctMotorCabTaxRs 1000 = 600 ∧ wpmvtIctMotorCabTaxRs 2501 = 4200 ∧
    wpmvtIctPsvAnnualTaxRs .seats8 = 2800 ∧
    wpmvtIctPsvAnnualTaxRs .seats52 = 44200 ∧
    wpmvtIctCommercialTaxRs 1250 = 500 ∧ wpmvtIctCommercialTaxRs 16001 = 24000 ∧
    wpmvtIctCommercialTaxRs 12000 = 12000 ∧ wpmvtIctCommercialTaxRs 12001 = 18000 ∧
    wpmvtIctTractorAnnualTaxRs false true = 2600 ∧
    wpmvtIctTractorAnnualTaxRs true true = 0 ∧
    wpmvtDirectorRevisionLawful true = true ∧
    wpmvtDirectorRevisionLawful false = false := by
  decide +kernel

/-! ## 4. Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925) -/

def cgpfRegistersAndMarkingText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Sections 3(4)–(6) and 4(1)"
    pdfFile := cgpfPdf
    pdfPage := 3
    verbatim := "(4) No register required to be maintained by this section shall be destroyed until after the expiration of three years from the date of the last entry therein. | the owner of the factory shall be punished with fine which may extend to fifty rupees or, if he has previously been convicted of any offence ,under this sub-section, to five hundred rupees. (6) If the owner or the person in charge of any factory fails to produce any register, or to furnish a certified copy of any entry, when required to do so under sub-section (3), or furnishes a certified copy of an entry knowing or having reason to believe such copy to be false, he shall be punished with fine which may extend to fifty rupees or, if he has previously been convicted of any offence under this sub-section, to five hundred rupees. | (1) The owner of every cotton pressing factory shall cause every bale pressed in the factory to be marked in such manner as may be prescribed before it is removed from the press-house, with a serial number and with the mark prescribed for the factory." }

def cgpfBalePenaltyAndReturnsText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Sections 4(2), 5(1)–(4), and 5A(1)–(4)"
    pdfFile := cgpfPdf
    pdfPage := 4
    verbatim := "(2) If any bale is removed from the press-house of any cotton pressing factory without having been marked as required by sub-section (1), the owner of the factory shall be punished with fine which may extend to fifty rupees. | Provided that the number of bales pressed in any individual factory shall not be published. (3) If default is made in submitting any return as required by sub-section (1), the owner of the factory shall be punished with fine which may extend to fifty rupees. (4) Where the owner of a cotton pressing factory has notified to the prescribed authority that the work of pressing bales in that factory has been suspended, it shall not be necessary for the owner to submit returns under sub-section (1) until such work has been resumed. | (1) This section shall be in force in the Karachi Division and Baluchistan only; but the Provincial Government concerned may, by notification in the official Gazette, bring this section into force in East Pakistan or the remaining parts of West Pakistan. | Provided that the quantity of cotton ginned in any individual factory shall not be published. (4) If default is made in submitting any return as required by sub-section (2), the owner of the factory shall be punished with fine which may extend to fifty rupees." }

/-- s. 3(4): A ginning or press register may be destroyed only after 3 years have expired from
the date of the last entry therein. `completedYearsSinceLastEntry` is the number of whole years
**elapsed** since the last entry (anniversary-to-anniversary), not a calendar-year label. -/
def cgpfRegisterDestructionPermitted (completedYearsSinceLastEntry : Nat) : Bool :=
  elapsedAtLeastUnits completedYearsSinceLastEntry 3

/-- ss. 3(5)–(6), 4(2), 5(3), 5A(4): Fine bands for register offences (Rs. 50 first / Rs. 500
repeat) and unmarked-bale removal or weekly-return default (Rs. 50). -/
def cgpfFiftyRupeeBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 50, mode := .fineOnly }

def cgpfRepeatFiveHundredBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 500, mode := .fineOnly }

inductive CgpfFactoryKind where
  | ginning
  | pressing
  deriving DecidableEq, Repr

/-- s. 5A(1): The ginning-factory returns section is in force **only** in the Karachi Division
and Baluchistan, unless the Provincial Government concerned brings it into force elsewhere by
Gazette notification (for ICT, fn. 5 substitutes `"the whole or any specified part of the
Province"`). It is therefore not a nationwide duty. -/
def cgpfSec5AInForce (inKarachiDivisionOrBaluchistan broughtIntoForceByNotification : Bool) :
    Bool :=
  inKarachiDivisionOrBaluchistan || broughtIntoForceByNotification

/-- ss. 5(1), 5(4), 5A(1)–(2) & 5A(5): Whether weekly returns are due. Pressing factories file
under s. 5 wherever the Act extends; ginning factories file under s. 5A only where s. 5A(1)
brings it into force. Either way returns are excused while a notified work suspension
continues and has not been resumed. -/
def cgpfWeeklyReturnRequired (k : CgpfFactoryKind)
    (inKarachiDivisionOrBaluchistan broughtIntoForceByNotification : Bool)
    (suspensionNotified workResumed : Bool) : Bool :=
  (match k with
   | .pressing => true
   | .ginning => cgpfSec5AInForce inKarachiDivisionOrBaluchistan broughtIntoForceByNotification) &&
    ((!suspensionNotified) || workResumed)

def cgpfScalesAndLeaseText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Sections 6(2), 7(1)–(3), and 8(2)"
    pdfFile := cgpfPdf
    pdfPage := 5
    verbatim := "(2) If in any factory and scale or weight is used in contravention of the provisions of sub-section (1), the owner of the factory shall be punished with fine which may extend to fifty rupees or, if he has been previously convicted of any offence under this sub-section, to five hundred rupees. | (1) Where the owner of a cotton ginning or pressing factory has leased the factory for a period of not less than one month in the case of a cotton ginning factory, or three months in the case of a cotton pressing factory, and the lessor retains no interest in the management or profits of the factory and notice of the lease has been given by the lessor and the lessee to the prescribed authority, the lessee shall be deemed to be the owner of the factory, | (3) If default is made in handing over any register or making any report as required by this section, the lessor or the lessee, as the case may be, shall be punished with fine which may extend to fifty rupees. | (2) If default is made in handing over any register or making any report as required by sub-section (1), the transferor or the transferee, as the case may be, shall be punished with fine which may extend to fifty rupees." }

/-- s. 7(1): Minimum lease duration for the lessee to be deemed factory owner — 1 month for
a ginning factory, 3 months for a pressing factory. -/
def cgpfMinLeaseMonths : CgpfFactoryKind → Nat
  | .ginning => 1
  | .pressing => 3

def cgpfLesseeDeemedOwner (k : CgpfFactoryKind) (leaseMonths : Nat)
    (lessorRetainsInterest jointNoticeGiven : Bool) : Bool :=
  decide (cgpfMinLeaseMonths k ≤ leaseMonths) && (!lessorRetainsInterest) && jointNoticeGiven

def cgpfStructuralText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Section 9(1) Proviso, (1A) Proviso, (3), and (4)(b)"
    pdfFile := cgpfPdf
    pdfPage := 6
    verbatim := "Provided that nothing in this sub-section shall apply to any factory in which only roller gins are used where the number of such gins is not more than four. | Provided that nothing in this sub-section shall apply to any factory in which, after any alteration or addition has been made, only roller gins are used where the number of such gins is not more than four. | (3) If the owner of any factory fails to comply with any provision of this section which is applicable to the factory, he shall be punished with fine which may extend to one hundred rupees. | and the owner and the occupier, if any, shall be jointly and severally liable to fine which may extend to fifty rupees for each day on which cotton is ginned or pressed in the factory in contravention of the order served under this clause." }

/-- s. 9(1) & (1A) Provisos: Small roller-gin exemption — structural rules do not apply to a
factory using ONLY roller gins numbering `≤ 4`. -/
def cgpfExemptFromStructuralRules (onlyRollerGins : Bool) (rollerGinCount : Nat) : Bool :=
  onlyRollerGins && decide (rollerGinCount ≤ 4)

/-- s. 9(3): Structural non-compliance fine ceiling (Rs. 100). -/
def cgpfStructuralFineBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 100, mode := .fineOnly }

/-- s. 9(4)(b): Daily continuing fine ceiling (Rs. 50/day) for working cotton in contravention
of a suspension order. -/
def cgpfSuspensionBreachFineLawful (daysWorked fineRs : Nat) : Bool :=
  decide (0 < daysWorked) && decide (0 < fineRs) && decide (fineRs ≤ 50 * daysWorked)

def cgpfCompanyOfficerAndCognizanceText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Sections 10 and 11(1)–(2)"
    pdfFile := cgpfPdf
    pdfPage := 7
    verbatim := "Where the person guilty of an offence under this Act is a company, every director, manager, secretary and other officer thereof who is knowingly a party to the default shall also be guilty of the like offence and liable to the like punishment. | (1) No prosecution under this Act shah be instituted except by or with the previous sanction of the District Magistrate * * * or a Magistrate of the first class specially empowered in this behalf by the Provincial Government (2) No offence punishable under this Act shall be tried by any Court inferior to that * * * of a Magistrate of the first class." }

/-- s. 10: Director, manager, secretary, or other officer of an offending company is guilty
only if knowingly a party to the default. -/
def cgpfCompanyOfficerLiable (companyGuilty officerKnowinglyParty : Bool) : Bool :=
  companyGuilty && officerKnowinglyParty

def cgpfBuyerRejectionText : StatutoryText :=
  { act := "Cotton Ginning and Pressing Factories Act, 1925 (XII of 1925)"
    citation := "Section 14(1)"
    pdfFile := cgpfPdf
    pdfPage := 8
    verbatim := "(1) After the expiration of one year from the commencement of this Act, any person who has made a contract for the purchase of baled cotton may require that no bales other than bales marked with the mark prescribed under section 4 for the factory in which they were pressed shall be supplied in fulfilment of such contract, and, if he does so require, no bale not so marked shall be tenderable in fulfilment of the contract:" }

/-- s. 11(1): **Sanction gate** — no prosecution is instituted except by or with the previous
sanction of the District Magistrate (or, outside ICT, a Magistrate of the first class specially
empowered by the Provincial Government per Ord. XXVII of 1981 fn. 2). -/
def cgpfProsecutionSanctioned (byOrWithSanctionOfDMOrEmpoweredMFC : Bool) : Bool :=
  byOrWithSanctionOfDMOrEmpoweredMFC

/-- s. 11(2): **Forum gate** — `"No offence … shall be tried by any Court inferior to that of a
Magistrate of the first class"`; superior courts remain competent. -/
def cgpfTrialCourtCompetent (court : CriminalCourtTier) : Bool :=
  courtNotInferiorTo .magistrateFirstClass court

/-- s. 11(1)–(2) combined: a prosecution proceeds lawfully iff sanctioned (s. 11(1)) AND tried by
a competent court (s. 11(2)). -/
def cgpfProsecutionCompetent (sanctioned : Bool) (court : CriminalCourtTier) : Bool :=
  cgpfProsecutionSanctioned sanctioned && cgpfTrialCourtCompetent court

/-- s. 14(1): Buyer's statutory right to reject unmarked bales arises after the expiration of
1 year from Act commencement (8 August 1925 per p. 2 fn. 2). `completedYearsSinceCommencement`
is the number of whole years **elapsed** since commencement, not a calendar-year label. -/
def cgpfBuyerMayRejectUnmarked (completedYearsSinceCommencement : Nat) : Bool :=
  elapsedAtLeastUnits completedYearsSinceCommencement 1

/-- **ss. 3(5)–(6) & 6(2) tenfold repeat escalation:** any lawful first-offence fine (`≤ 50`)
is well below the repeat ceiling (`500 = 10 * 50`). -/
theorem cgpf_first_fine_lawful_under_repeat_band {f : Nat}
    (h : sentenceLawful cgpfFiftyRupeeBand 0 f = true) :
    sentenceLawful cgpfRepeatFiveHundredBand 0 f = true := by
  have hfpos : 0 < f := of_decide_eq_true (z_and_right (z_and_left h))
  have hfle : f ≤ 50 := of_decide_eq_true (z_and_right (z_and_right h))
  exact z_and_intro (z_and_intro rfl (decide_eq_true hfpos))
    (z_and_intro (decide_eq_true (Nat.zero_le f))
      (decide_eq_true (Nat.le_trans hfle (by decide +kernel : 50 ≤ 500))))

/-- **s. 7(1) pressing vs. ginning lease threshold:** any lease qualifying a pressing-factory
lessee as owner also qualifies a ginning-factory lessee. -/
theorem cgpf_pressing_lease_implies_ginning_lease {m : Nat} {ri jn : Bool}
    (h : cgpfLesseeDeemedOwner .pressing m ri jn = true) :
    cgpfLesseeDeemedOwner .ginning m ri jn = true := by
  have hm : 3 ≤ m := of_decide_eq_true (z_and_left (z_and_left h))
  exact z_and_intro
    (z_and_intro (decide_eq_true (Nat.le_trans (by decide +kernel : 1 ≤ 3) hm))
      (z_and_right (z_and_left h)))
    (z_and_right h)

/-- **s. 9(4)(b) daily suspension-breach bound:** every lawful fine is bounded by `50 * days`. -/
theorem cgpf_suspension_fine_bounded {days fine : Nat}
    (h : cgpfSuspensionBreachFineLawful days fine = true) :
    fine ≤ 50 * days :=
  of_decide_eq_true (z_and_right h)

/-- **s. 5A(1) territorial limit:** a ginning factory outside the Karachi Division and
Baluchistan, where s. 5A has not been brought into force by notification, owes no s. 5A weekly
return. -/
theorem cgpf_ginning_returns_not_nationwide (suspended resumed : Bool) :
    cgpfWeeklyReturnRequired .ginning false false suspended resumed = false := rfl

theorem cgpf_all_boundaries :
    cgpfRegisterDestructionPermitted 3 = true ∧
    cgpfRegisterDestructionPermitted 2 = false ∧
    sentenceLawful cgpfFiftyRupeeBand 0 50 = true ∧
    sentenceLawful cgpfFiftyRupeeBand 0 51 = false ∧
    sentenceLawful cgpfRepeatFiveHundredBand 0 500 = true ∧
    sentenceLawful cgpfRepeatFiveHundredBand 0 501 = false ∧
    cgpfWeeklyReturnRequired .pressing false false true false = false ∧
    cgpfWeeklyReturnRequired .pressing false false true true = true ∧
    cgpfWeeklyReturnRequired .pressing false false false false = true ∧
    cgpfWeeklyReturnRequired .ginning true false false false = true ∧
    cgpfWeeklyReturnRequired .ginning false true false false = true ∧
    cgpfWeeklyReturnRequired .ginning false false false false = false ∧
    cgpfLesseeDeemedOwner .ginning 1 false true = true ∧
    cgpfLesseeDeemedOwner .ginning 0 false true = false ∧
    cgpfLesseeDeemedOwner .pressing 3 false true = true ∧
    cgpfLesseeDeemedOwner .pressing 2 false true = false ∧
    cgpfLesseeDeemedOwner .pressing 6 true true = false ∧
    cgpfExemptFromStructuralRules true 4 = true ∧
    cgpfExemptFromStructuralRules true 5 = false ∧
    cgpfExemptFromStructuralRules false 2 = false ∧
    sentenceLawful cgpfStructuralFineBand 0 100 = true ∧
    sentenceLawful cgpfStructuralFineBand 0 101 = false ∧
    cgpfSuspensionBreachFineLawful 4 200 = true ∧
    cgpfSuspensionBreachFineLawful 4 201 = false ∧
    cgpfSuspensionBreachFineLawful 0 50 = false ∧
    cgpfProsecutionCompetent true .magistrateFirstClass = true ∧
    cgpfProsecutionCompetent true .superiorCourt = true ∧
    cgpfProsecutionCompetent true .magistrateSecondClass = false ∧
    cgpfProsecutionCompetent false .magistrateFirstClass = false ∧
    cgpfCompanyOfficerLiable true true = true ∧
    cgpfCompanyOfficerLiable true false = false ∧
    cgpfBuyerMayRejectUnmarked 1 = true ∧
    cgpfBuyerMayRejectUnmarked 0 = false := by
  decide +kernel

/-! ## 5. West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)

*Primary-source findings:* (i) s. 9(1) reads `"except during the period permitted in respect of
such species under the fourth columns of the said Schedule"`, whereas First Schedule column 4
expressly lists the **prohibited** spawning periods; (ii) s. 27(1)(a) prints `"Punjab Fisheries
Act, 1941 (Pb. II of 1914)"`. -/

def wpfExtentText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Section 1(2)"
    pdfFile := wpfPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas." }

def wpfLeaseAndProhibitionsText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Sections 2(h), 4(1)–(2), 6, 7, 8, and 9(1)"
    pdfFile := wpfPdf
    pdfPage := 4
    verbatim := "(h) “water” includes the sea within a distance of one marine league of the sea coast. | (1) The Director of Fisheries, or such other officer as he may empower in this behalf by general or special order in writing, may, for a period not exceeding three years, lease put, on such conditions as may be prescribed, the right to catch fish in any water other than private water. (2) Any amount due to Government under the provisions of sub-section (l),and remaining unpaid one month after it has become so due, may be recovered as arrears of land revenue. | No person shall use any dynamite, electric shock or other explosive subs tance in any water with intent there by to catch or destroy any of the fish that may be therein. | No person shall put any poison, lime or noxious material into any water with intent thereby to catch or destroy any fish that may be therein. | No person shall kill, capture, or possess any species of fish specified in the second column of the First Schedule, of a size less than that specified in the third column of the said Schedule against such species." }

/-- s. 1(2), s. 2(h), & s. 4(1)–(2): Territorial scope, 1-marine-league sea jurisdiction,
`≤ 3`-year lease cap on non-private waters, and 1-month arrears-of-land-revenue trigger. -/
def wpfAppliesToArea (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && (!inTribalAreas)

/-- s. 2(h) (and s. 21): The sea counts as `"water"` within one marine league of the coast. The
distance is given exactly as the fraction `distanceNum / distanceDen` marine leagues (with
`0 < distanceDen`), so sub-league distances are representable: e.g. `1.5` leagues is `3 / 2`
and lies outside, whereas a whole-league integer would have rounded it away. -/
def wpfWithinCoastalJurisdiction (distanceNum distanceDen : Nat) : Bool :=
  decide (0 < distanceDen) && decide (distanceNum ≤ distanceDen)

def wpfLeaseTermLawful (isPrivateWater : Bool) (leaseYears : Nat) : Bool :=
  (!isPrivateWater) && decide (0 < leaseYears) && decide (leaseYears ≤ 3)

/-- s. 4(2): Lease money `"remaining unpaid one month after it has become so due"` becomes
recoverable as arrears of land revenue. `completedMonthsSinceDue` is the number of whole months
**elapsed** since the due date (anniversary-to-anniversary), not a calendar-month label. -/
def wpfLeaseArrearsRecoverable (completedMonthsSinceDue : Nat) : Bool :=
  elapsedAtLeastUnits completedMonthsSinceDue 1

def wpfLeasePermitText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Section 5(2)"
    pdfFile := wpfPdf
    pdfPage := 4
    verbatim := "(2) A permit issued under sub-section (I) shall cease to be valid upon the termination or cancellation of the lease in favour of the person issuing the permit." }

/-- s. 5(2): A lessee-issued fishing permit remains valid only while the underlying s. 4 lease
is still active (not terminated or cancelled). -/
def wpfLesseePermitValid (leaseActive : Bool) : Bool :=
  leaseActive

def wpfSanctuaryAndArrestText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Sections 11(1) and 15(1)"
    pdfFile := wpfPdf
    pdfPage := 5
    verbatim := "declare any water to be sanctuary for fish mentioned in the First Schedule for a period which may be specified, and during such period no person shall kill, capture or possess such fish without a special permit issued under this Ordinance by the Director of Fisheries. | (1) An Inspector of Fisheries may without a warrant arrest any person committing in his view any offence under section 6, 7, 8, 9 or 11- (a) if the name and address of such person are un-known to him; and (b) if such person declines to give his name and address, or there is reason to doubt the accuracy of the name and address given." }

/-- s. 11(1): Taking or possessing a First Schedule fish in a notified sanctuary during the
sanctuary period requires a special permit from the Director of Fisheries. -/
def wpfSanctuaryTakingPermitted
    (inActiveSanctuary hasDirectorSpecialPermit : Bool) : Bool :=
  (!inActiveSanctuary) || hasDirectorSpecialPermit

/-- s. 15(1): Warrantless arrest by Inspector of Fisheries requires a listed offence committed
in his view AND BOTH (a) name/address unknown AND (b) refusal or reason to doubt accuracy. -/
def wpfWarrantlessArrestLawful
    (listedOffenceInView nameAddressUnknown declinesOrReasonToDoubt : Bool) : Bool :=
  listedOffenceInView && nameAddressUnknown && declinesOrReasonToDoubt

def wpfPenaltiesAndCognizanceText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Sections 17(a)–(b), 19, and 21"
    pdfFile := wpfPdf
    pdfPage := 6
    verbatim := "(a) contravenes the provisions of section 6, 7 or 11 shall be punished with imprisonment of either description which may extend to three months or with fine which may extend to five hundred rupees or with both; (b) contravenes the provisions of section 8, 9, 10 or 12 shall be punished with fine which may extend to one hundred rupees. | No Court shall take cognizance of any offence under this Ordinance except on the complaint in writing of an Inspector of Fisheries. | If an offence in respect of this Ordinance is committed within a distance of one marine league of the sea coast then such offence may be tried, punished and in all respects dealt with as if it had been committed on the land abutting such coast." }

/-- s. 17(a): Dynamite/electric shock/explosives (s. 6), poison/lime/noxious material (s. 7),
or sanctuary breach without special permit (s. 11) — ≤ 3 months, or ≤ Rs. 500, or both. -/
def wpfSevereOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 3, minFineRs := 0, maxFineRs := some 500, mode := .eitherOrBoth }

/-- s. 17(b): Undersized fish (s. 8), unlicensed/prohibited-season netting (s. 9), licence
non-production (s. 10), or village-officer non-reporting (s. 12) — fine only ≤ Rs. 100. -/
def wpfMinorOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 100, mode := .fineOnly }

/-- s. 19: Cognizance gate — written complaint of an Inspector of Fisheries. -/
def wpfCognizanceValid (writtenComplaintByInspector : Bool) : Bool :=
  writtenComplaintByInspector

def wpfCompoundingAndRulesText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Sections 24(2) and 26(3)"
    pdfFile := wpfPdf
    pdfPage := 7
    verbatim := "(2) The sum of money which may be accepted by way of composition under clause (a) of sub-section (1) for any offence shall in no case exceed the amount mentioned against such offence in the second column of the Second Schedule. | (3) Such rules may provide that a breach thereof shall be punished with a fine not exceeding fifty rupees." }

def wpfFirstScheduleText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "First Schedule (Section 8)"
    pdfFile := wpfPdf
    pdfPage := 8
    verbatim := "Period during which taking of the fish by any net cage, trap or fixed engine is Prohibited | 1 Trout.. 9.. 10th October to 9th March. 2 Mahashair.. 12.. 1st June to 31st August. 3 Rahu.. 12.. 1st June to 31st August. 4 Mori.. 12.. 1st June to 31st August. 5 Thaila.. 12.. 1st June to 31st August." }

def wpfSecondScheduleText : StatutoryText :=
  { act := "West Pakistan Fisheries Ordinance, 1961 (W.P. Ord. XXX of 1961)"
    citation := "Second Schedule (Section 24)"
    pdfFile := wpfPdf
    pdfPage := 9
    verbatim := "1. Fishing with a net having a smaller mesh than the prescribed mesh. Twenty-five rupees. 2. Fishing without a licence.. Twenty-five rupees. 3. Killing fish of a size less than the prescribed size Twenty-five rupees. 4. Fishing with any gear or method other than that permitted under the rules. Twenty-five rupees. 5. Using at any one time more than two of either or any of the gears permitted under the rules. Twenty-five rupees. 6. Licence-holder employing or engaging non-licensees to help him with his nets while fishing. Twenty-five rupees. 7. Offering or exposing for sale or barter any fish in contravention of the provisions of this Ordinance. Twenty-five rupees." }

/-- s. 26(3): Rule-breach fine band (fine only ≤ Rs. 50). -/
def wpfRuleBreachBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 50, mode := .fineOnly }

inductive WpfScheduledFish where
  | trout
  | mahashair
  | rahu
  | mori
  | thaila
  deriving DecidableEq, Repr

/-- First Schedule column 3 (`"Size"`): Minimum lawful fish size. The Schedule (p. 8) prints
**bare numbers** — `9` for Trout and `12` for Mahashair, Rahu, Mori, and Thaila — with **no
unit word** in the column heading or entries; reading them as inches is a customary gloss that
the printed text does not state. `size` must be measured in that same (unprinted) unit. -/
def wpfMinSize : WpfScheduledFish → Nat
  | .trout => 9
  | .mahashair => 12
  | .rahu => 12
  | .mori => 12
  | .thaila => 12

def wpfFishSizeLawful (sp : WpfScheduledFish) (size : Nat) : Bool :=
  decide (wpfMinSize sp ≤ size)

/-- First Schedule column 4: Prohibited spawning period during which taking by net, cage, trap,
or fixed engine is prohibited (Trout: 10 Oct–9 Mar; Mahashair/Rahu/Mori/Thaila: 1 Jun–31 Aug). -/
def wpfInProhibitedSeason (sp : WpfScheduledFish) (month day : Nat) : Bool :=
  match sp with
  | .trout =>
      (decide (month = 10) && decide (10 ≤ day)) ||
      decide (month = 11) || decide (month = 12) ||
      decide (month = 1) || decide (month = 2) ||
      (decide (month = 3) && decide (1 ≤ day) && decide (day ≤ 9))
  | _ =>
      decide (month = 6) || decide (month = 7) || decide (month = 8)

inductive WpfCompoundableOffence where
  | smallMesh
  | withoutLicence
  | undersizedFish
  | unpermittedGear
  | moreThanTwoGears
  | employingNonLicensees
  | unlawfulSaleOrBarter
  deriving DecidableEq, Repr

/-- s. 24(2) & Second Schedule: Maximum composition sum is uniformly Rs. 25 across all seven
scheduled offences. -/
def wpfMaxCompositionRs (_ : WpfCompoundableOffence) : Nat := 25

def wpfCompositionLawful (off : WpfCompoundableOffence) (sumRs : Nat) : Bool :=
  decide (sumRs ≤ wpfMaxCompositionRs off)

/-- Second Schedule item 5 (s. 24 compounding): the **compoundable-offence description**
`"Using at any one time more than two of either or any of the gears permitted under the rules"`
— at most 2 permitted gears at once avoids this compoundable offence. This is not itself a
substantive gear rule: which gears are permitted, and any substantive limits, come from rules
made under the Ordinance. -/
def wpfSimultaneousGearsWithinLimit (gearCount : Nat) : Bool :=
  decide (gearCount ≤ 2)

/-- **s. 4(1) private-water protection:** private waters can never be leased out by the
Director of Fisheries. -/
theorem wpf_private_water_never_leasable (years : Nat) :
    wpfLeaseTermLawful true years = false := rfl

/-- **First Schedule disjoint closed seasons:** Trout's winter spawning prohibition
(10 Oct–9 Mar) and the summer spawning prohibition (1 Jun–31 Aug) of each of the four carps —
Mahashair, Rahu, Mori, and Thaila — never overlap on any calendar month/day. -/
theorem wpf_trout_and_carp_closed_seasons_disjoint (month day : Nat) :
    (wpfInProhibitedSeason .trout month day && wpfInProhibitedSeason .mahashair month day) = false ∧
    (wpfInProhibitedSeason .trout month day && wpfInProhibitedSeason .rahu month day) = false ∧
    (wpfInProhibitedSeason .trout month day && wpfInProhibitedSeason .mori month day) = false ∧
    (wpfInProhibitedSeason .trout month day && wpfInProhibitedSeason .thaila month day) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    unfold wpfInProhibitedSeason
    by_cases h6 : month = 6
    · rw [h6]; rfl
    · by_cases h7 : month = 7
      · rw [h7]; rfl
      · by_cases h8 : month = 8
        · rw [h8]; rfl
        · rw [decide_eq_false h6, decide_eq_false h7, decide_eq_false h8]
          exact z_and_false_right _

/-- **Uniform penalty ladder (`25 < 50 < 100 < 500`):** composition ceiling (Second Schedule)
< s. 26(3) rule-breach fine ceiling (`wpfRuleBreachBand.maxFineRs`) < s. 17(b) minor-offence
fine ceiling (`wpfMinorOffenceBand.maxFineRs`) < s. 17(a) severe-offence fine ceiling
(`wpfSevereOffenceBand.maxFineRs`); each band's ceiling is an expressed (`some`) amount. -/
theorem wpf_penalty_ladder (off : WpfCompoundableOffence) :
    wpfRuleBreachBand.maxFineRs.isSome = true ∧
    wpfMinorOffenceBand.maxFineRs.isSome = true ∧
    wpfSevereOffenceBand.maxFineRs.isSome = true ∧
    wpfMaxCompositionRs off < wpfRuleBreachBand.maxFineRs.getD 0 ∧
    wpfRuleBreachBand.maxFineRs.getD 0 < wpfMinorOffenceBand.maxFineRs.getD 0 ∧
    wpfMinorOffenceBand.maxFineRs.getD 0 < wpfSevereOffenceBand.maxFineRs.getD 0 := by
  unfold wpfMaxCompositionRs
  decide +kernel

theorem wpf_all_boundaries :
    wpfAppliesToArea true false = true ∧ wpfAppliesToArea true true = false ∧
    wpfWithinCoastalJurisdiction 1 1 = true ∧ wpfWithinCoastalJurisdiction 2 1 = false ∧
    wpfWithinCoastalJurisdiction 3 2 = false ∧ wpfWithinCoastalJurisdiction 1 2 = true ∧
    wpfWithinCoastalJurisdiction 0 0 = false ∧
    wpfLeaseTermLawful false 3 = true ∧ wpfLeaseTermLawful false 4 = false ∧
    wpfLeaseTermLawful false 0 = false ∧
    wpfLeaseArrearsRecoverable 1 = true ∧ wpfLeaseArrearsRecoverable 0 = false ∧
    sentenceLawful wpfSevereOffenceBand 3 500 = true ∧
    sentenceLawful wpfSevereOffenceBand 4 0 = false ∧
    sentenceLawful wpfSevereOffenceBand 0 501 = false ∧
    sentenceLawful wpfMinorOffenceBand 0 100 = true ∧
    sentenceLawful wpfMinorOffenceBand 1 100 = false ∧
    sentenceLawful wpfMinorOffenceBand 0 101 = false ∧
    sentenceLawful wpfRuleBreachBand 0 50 = true ∧
    sentenceLawful wpfRuleBreachBand 0 51 = false ∧
    wpfFishSizeLawful .trout 9 = true ∧ wpfFishSizeLawful .trout 8 = false ∧
    wpfFishSizeLawful .mahashair 12 = true ∧ wpfFishSizeLawful .mahashair 11 = false ∧
    wpfInProhibitedSeason .trout 10 10 = true ∧ wpfInProhibitedSeason .trout 10 9 = false ∧
    wpfInProhibitedSeason .trout 3 9 = true ∧ wpfInProhibitedSeason .trout 3 10 = false ∧
    wpfInProhibitedSeason .rahu 6 1 = true ∧ wpfInProhibitedSeason .rahu 8 31 = true ∧
    wpfInProhibitedSeason .rahu 9 1 = false ∧
    wpfCompositionLawful .moreThanTwoGears 25 = true ∧
    wpfCompositionLawful .moreThanTwoGears 26 = false ∧
    wpfSimultaneousGearsWithinLimit 2 = true ∧
    wpfSimultaneousGearsWithinLimit 3 = false ∧
    wpfLesseePermitValid true = true ∧ wpfLesseePermitValid false = false ∧
    wpfSanctuaryTakingPermitted true false = false ∧
    wpfSanctuaryTakingPermitted true true = true ∧
    wpfWarrantlessArrestLawful true true true = true ∧
    wpfWarrantlessArrestLawful true false true = false ∧
    wpfCognizanceValid true = true ∧ wpfCognizanceValid false = false := by
  decide +kernel

/-! ## 6. Charitable Endowments Act, 1890 (VI of 1890) -/

def ceaPurposeText : StatutoryText :=
  { act := "Charitable Endowments Act, 1890 (VI of 1890)"
    citation := "Sections 1(2) and 2"
    pdfFile := ceaPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan; | In this Act, “charitable purpose” includes relief of the poor, education, medical relief and the advancement of any other object of general public utility, but does not include a purpose which relates exclusively to religious teaching or worship." }

/-- s. 2: Statutory `"charitable purpose"` gate — excludes purposes relating exclusively to
religious teaching or worship (compare Act XXXI of 1953 s. 8 below!). -/
def ceaIsCharitablePurpose (isPublicUtilityOrRelief isExclusivelyReligious : Bool) : Bool :=
  isPublicUtilityOrRelief && (!isExclusivelyReligious)

def ceaGovtAndVestingText : StatutoryText :=
  { act := "Charitable Endowments Act, 1890 (VI of 1890)"
    citation := "Sections 3A, 4(4), and 5(1)"
    pdfFile := ceaPdf
    pdfPage := 3
    verbatim := "In the subsequent provisions of this Act “the appropriate Government” means, as respects a charitable endowment, the objects of which do not extend beyond a single Province and are not objects to which the executive authority of the Federal Government extends, the Government of the Province, and as respects any other charitable endowment the Federal Government. | (4) An order under this section vesting property in a Treasurer of Charitable Endowments shall not require or be deemed to require him to administer the property, or impose or be deemed to impose upon him the duty of a trustee with respect to the administration thereof. | scheme for the administration of any property which has been or is to be vested in the Treasurer of Charitable endowments, and may in such scheme appoint, by name or office, a person or persons, not being or including such Treasurer, to administer the property." }

inductive CeaAppropriateGovt where
  | provincial
  | federal
  deriving DecidableEq, Repr

/-- s. 3A: Federal vs. Provincial `"appropriate Government"` partition. -/
def ceaAppropriateGovernment
    (extendsBeyondSingleProvince withinFederalExecutiveAuthority : Bool) : CeaAppropriateGovt :=
  if (!extendsBeyondSingleProvince) && (!withinFederalExecutiveAuthority) then
    .provincial
  else
    .federal

/-- s. 5(1): An administration scheme cannot appoint the Treasurer himself to administer. -/
def ceaSchemeAppointeeValid (includesTreasurer : Bool) : Bool :=
  !includesTreasurer

def ceaSchemeAndApplicationText : StatutoryText :=
  { act := "Charitable Endowments Act, 1890 (VI of 1890)"
    citation := "Sections 5(4) Proviso, 5(6), 6(1)(a), 6(2), and 8(1)–(3)"
    pdfFile := ceaPdf
    pdfPage := 4
    verbatim := "and its validity shall not be questioned in any Court, | Provided that nothing in this sub-section shall be construed as precluding a Court from inquiring whether the Government by which a scheme was made was the appropriate Government. | (6) Where a scheme has been settled under this section for the administration of property not already vested in the Treasurer of Charitable Endowments, it shall not come into operation until the property has become so vested. | (a) if the property is already held in trust for a charitable purpose, then by the person acting in the administration of the trust, or, where there are more persons than one so acting, then by those persons or a majority of them; and | (2) For the purposes of this section the executor or administrator of a deceased trustee of property held in trust for a charitable purpose shall be deemed to be a person acting in the administration of the trust. | (1) Subject to the provisions of this Act, a Treasurer of Charitable Endowments shall not, as such Treasurer, act in the administration of any trust whereof any of the property is for the time being vested in him under this Act. | (3) In the case of any property so vested other than securities for money, such Treasurer shall, subject to any special order which he may receive from the authority by whose order the property became vested in him, permit the persons acting in the administration of the trust to have the possession, management and control of the property, and the application of the income thereof, as if the property had been vested in them." }

def ceaPublicationTransferAndIndemnityText : StatutoryText :=
  { act := "Charitable Endowments Act, 1890 (VI of 1890)"
    citation := "Sections 9 and 10(1)"
    pdfFile := ceaPdf
    pdfPage := 5
    verbatim := "A Treasurer of Charitable Endowments shall cause to be published annually | official Gazette, at such time as the appropriate Government may direct, a list of all properties for the time being vested in him under this Act and an abstract of all accounts kept by him under sub-section (2) of the last foregoing section. | (l) A Treasurer of Charitable Endowments shall always be a sole trustee, and shall not, as such Treasurer, take or hold any property otherwise than under the provisions of this Act, or subject to those provisions, transfer any property vested in him except in obedience to a decree divesting him of the property, or in compliance with a direction in that behalf issuing from the authority by whose order the property became vested in him." }

def ceaIndemnityText : StatutoryText :=
  { act := "Charitable Endowments Act, 1890 (VI of 1890)"
    citation := "Section 14"
    pdfFile := ceaPdf
    pdfPage := 6
    verbatim := "No suit shall be instituted against the Government in respect of anything done or purporting to be done under this act, | nor shall any suit be instituted against a Treasurer of Charitable Endowments except for divesting him of property on the ground of its not being subject to a trust for a charitable purpose, or for making him chargeable with or accountable for the loss or misapplication of any property vested in him, or the income thereof, where the loss or misapplication has been occasioned by or through his wilful neglect or default." }

/-- s. 5(4) & Proviso: Courts are barred from questioning a scheme's validity EXCEPT to
inquire whether the Government making it was the `"appropriate Government"`. -/
def ceaCourtReviewOfSchemePermitted (inquiresAppropriateGovtOnly : Bool) : Bool :=
  inquiresAppropriateGovtOnly

/-- s. 5(6): A scheme settled for unvested property does not come into operation until vested. -/
def ceaSchemeOperational (propertyVested appointedDayReached : Bool) : Bool :=
  propertyVested && appointedDayReached

/-- s. 6(1)(a): Standing to apply for a vesting order or scheme when `> 1` trustees act
requires those persons or a strict majority of them (and works for a single trustee `1/1`). -/
def ceaTrusteeApplicationValid (totalActingTrustees applyingTrustees : Nat) : Bool :=
  strictMajority totalActingTrustees applyingTrustees

/-- s. 10(1): Treasurer may transfer vested property ONLY under a divesting Court decree or a
direction from the vesting authority. -/
def ceaTreasurerTransferLawful (divestingDecree vestingAuthorityDirection : Bool) : Bool :=
  divestingDecree || vestingAuthorityDirection

/-- s. 14: Suit against Treasurer is barred except for (i) divesting non-charitable property
or (ii) charging him for loss/misapplication caused by wilful neglect or default. -/
def ceaSuitAgainstTreasurerPermitted
    (seeksDivestmentNotCharitable lossByWilfulNeglectOrDefault : Bool) : Bool :=
  seeksDivestmentNotCharitable || lossByWilfulNeglectOrDefault

/-- **s. 2 purely-religious exclusion:** a purpose relating exclusively to religious teaching
or worship is never a `"charitable purpose"` under Act VI of 1890. -/
theorem cea_exclusively_religious_excluded (pubUtil : Bool) :
    ceaIsCharitablePurpose pubUtil true = false := by
  unfold ceaIsCharitablePurpose
  exact z_and_false_right pubUtil

/-- **s. 3A Federal/Provincial partition:** the Provincial Government is the appropriate
Government iff objects stay within a single Province AND outside Federal executive authority. -/
theorem cea_provincial_iff_single_nonfederal (ext fed : Bool) :
    (ceaAppropriateGovernment ext fed = .provincial) ↔ (ext = false ∧ fed = false) := by
  cases ext <;> cases fed <;> decide +kernel

/-- **s. 5(6) vesting prerequisite:** an unvested scheme is never operational even after its
appointed day. -/
theorem cea_unvested_scheme_never_operational (dayReached : Bool) :
    ceaSchemeOperational false dayReached = false := rfl

theorem cea_all_boundaries :
    ceaIsCharitablePurpose true false = true ∧
    ceaIsCharitablePurpose true true = false ∧
    ceaAppropriateGovernment false false = .provincial ∧
    ceaAppropriateGovernment true false = .federal ∧
    ceaAppropriateGovernment false true = .federal ∧
    ceaSchemeAppointeeValid false = true ∧ ceaSchemeAppointeeValid true = false ∧
    ceaSchemeOperational true true = true ∧ ceaSchemeOperational false true = false ∧
    ceaTrusteeApplicationValid 1 1 = true ∧
    ceaTrusteeApplicationValid 4 3 = true ∧ ceaTrusteeApplicationValid 4 2 = false ∧
    ceaTrusteeApplicationValid 0 0 = false ∧
    ceaTreasurerTransferLawful false false = false ∧
    ceaTreasurerTransferLawful true false = true ∧
    ceaSuitAgainstTreasurerPermitted false false = false ∧
    ceaSuitAgainstTreasurerPermitted false true = true ∧
    ceaCourtReviewOfSchemePermitted true = true ∧
    ceaCourtReviewOfSchemePermitted false = false := by
  decide +kernel

/-! ## 7. Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)

*Primary-source findings:* (i) Territorial extent is **Karachi Division** (s. 1(2) as adapted by
A.O. 1964, with p. 2 fn. 1 noting extension to Baluchistan and W.P. Act II of 1967 amendments);
(ii) s. 2(b) contains a printer stutter (`"neither exceeds nor is likely to exceeds nor is likely
to exceed five thousand rupees"`); (iii) s. 8 creates a direct cross-statute override deeming
every charitable fund under this Act (including mosques, dargahs, and religious purposes in
s. 2(c)(ii)) to be a charitable endowment for the Charitable Endowments Act, 1890, overriding
the purely-religious exclusion in s. 2 of Act VI of 1890 — but only for funds within the
s. 1(2) extent and not exempted under s. 17 (a fund collected elsewhere, e.g. Lahore, is not
swept in); (iv) s. 12 fixes no rupee ceiling on
fines (`maxFineRs := none`, governed by PPC s. 63 non-excessiveness). -/

def cfrcExtentAndPrivateDefText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Sections 1(2) and 2(b), with p. 2 fn. 1"
    pdfFile := cfrcPdf
    pdfPage := 2
    verbatim := "(2) It extends to the Karachi Division. | (b) “private fund” means a fund consisting of donations whether in money or in kind given by way of charity for the benefit of an individual or a family or a group of persons related to each other or connected with each other for some purpose, when the aggregate of the donation collected or to be collected in any year exceeds or is likely to exceed in value two hundred and fifty rupees but neither exceeds nor is likely to exceeds nor is likely to exceed five thousand rupees; | The Act has been applied to Baluchistan with effect on and from the 3rd day of November, 1953" }

def cfrcCharitableDefText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Section 2(c)(i)–(ii)"
    pdfFile := cfrcPdf
    pdfPage := 3
    verbatim := "(i) for the benefit of an individual or a family or a group of persons related to each other or connected with each other for some purpose, when the aggregate of the donations collected or to be collected in any year exceeds or is likely to exceed in value five thousand rupees; or (ii) for the benefit of any institution, association, society or undertaking of which the sole or a principal object is the establishment or maintenance or benefit of a mosque, dargah, orphanage, widows’ home, educational institution or other similar establishment, or the relief of poverty, sickness or distress or any other educational, religious, benevolent or philanthropic purpose;" }

def cfrcCollectionGatesText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Sections 3(2), 4(1), 5(1), and 5(6)"
    pdfFile := cfrcPdf
    pdfPage := 4
    verbatim := "(2) Nothing in this Act shall apply to any donation made directly to any individual or individuals for the personal benefit of such individual or individuals. | (1) No person shall make any collection for any private fund unless___ (a) before the commencement of the collection a declaration in respect of the private fund has been duly made in the prescribed form and been duly delivered by hand or by registered post, acknowledgement due, to the sanctioning authority, and (b) his name and address is duly shown as a promoter or collector of the fund in the declaration. | (1) No person shall make any collection for any charitable fund unless before the commencement of the collection a declaration in respect of the intended collection has been duly made and delivered to the sanctioning authority, and the sanctioning authority has sanctioned the collection in writing. | (6) No person shall collect any donation for any charitable fund unless he is in possession of a certificate duly issued to him and in force under sub-section (5) authorising him to make the collection." }

inductive CfrcFundCategory where
  | outsideActOrExempt
  | unregulated
  | privateFund
  | charitableFund
  deriving DecidableEq, Repr

def cfrcExemptionText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Section 17"
    pdfFile := cfrcPdf
    pdfPage := 6
    verbatim := "The Commissioner may by a general or a special order exempt any fund or any person, institution, association, society or undertaking from all or any of the provisions of this Act, and the exemption may be made subject to such conditions as the Commissioner may think proper." }

/-- ss. 1(2), 2(b)–(c), 3(2) & 17: Exact statutory classification of donation collections.

*Territorial / exemption gate:* `inCfrcExtentAndNotSec17Exempt` must be `true` for the Act to
reach the fund at all — the collection is within the s. 1(2) extent (the Karachi Division,
with p. 2 fn. 1 recording application to Baluchistan) AND neither the fund nor its promoters
have been exempted by a Commissioner's order under s. 17. Otherwise the fund is
`outsideActOrExempt` (e.g., a Lahore mosque fund is not swept into Act XXXI of 1953).

Within the gate: direct personal donations are unregulated; institutional religious/charitable
collections are always `charitableFund`; individual/family/group collections split at
`≤ Rs. 250` (`unregulated`), `Rs. 251–5,000` (`privateFund`), and `> Rs. 5,000`
(`charitableFund`). -/
def cfrcClassifyFund (inCfrcExtentAndNotSec17Exempt isDirectPersonalDonation
    isInstitutionalPurpose : Bool) (annualAggregateRs : Nat) : CfrcFundCategory :=
  if !inCfrcExtentAndNotSec17Exempt then .outsideActOrExempt
  else if isDirectPersonalDonation then .unregulated
  else if isInstitutionalPurpose then .charitableFund
  else if annualAggregateRs ≤ 250 then .unregulated
  else if annualAggregateRs ≤ 5000 then .privateFund
  else .charitableFund

/-- ss. 4(1) & 5(1)/(6): Two-tier pre-collection authorization gates. -/
def cfrcPrivateCollectionLawful (declDeliveredBeforeStart nameInDecl : Bool) : Bool :=
  declDeliveredBeforeStart && nameInDecl

def cfrcCharitableCollectionLawful
    (declDeliveredBeforeStart writtenSanction certificateInForce : Bool) : Bool :=
  declDeliveredBeforeStart && writtenSanction && certificateInForce

def cfrcMisapplicationAndDeemingText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Sections 7(1)–(3) and 8"
    pdfFile := cfrcPdf
    pdfPage := 5
    verbatim := "(1) No part of any donations collected for any private or charitable fund shall be used for any purpose or object other than the purpose or object for which it was collected, except under the order of a competent court, or in the case of a charitable fund, of the Treasurer of Charitable Endowments. (2) No charitable fund in the custody of any persons authorised to hold it shall be transferred to any other persons except with the permission in writing of the sanctioning authority or under the order of a court. | unless he proves that the misuse, misapplication or misappropriation accurred without his knowledge and that he had used all due diligence to prevent such misuse, misapplication or misappropriation, shall be deemed to have acted in contravention of this section and be punishable accordingly. | Notwithstanding anything contained in the Charitable Endowments Act, 1890, hereinafter referred to as “the said Act” every fund which is a charitable fund for the purposes of this Act shall be deemed to be a charitable endowment and the purpose of every such fund shall be deemed to be a charitable purpose for the purposes of the said Act, and the said Act shall apply accordingly." }

/-- s. 7(1)–(2): Lawful diversion of funds (court order, or Treasurer of Charitable Endowments
order for a charitable fund) and lawful transfer of charitable fund custody (written permission
of sanctioning authority or court order). -/
def cfrcDiversionLawful
    (isCharitableFund hasCourtOrder hasTreasurerOrder : Bool) : Bool :=
  hasCourtOrder || (isCharitableFund && hasTreasurerOrder)

def cfrcCustodyTransferLawful (hasSanctioningAuthorityWrittenPerm hasCourtOrder : Bool) : Bool :=
  hasSanctioningAuthorityWrittenPerm || hasCourtOrder

/-- s. 7(3): Conjunctive statutory defence against vicarious liability for misapplication —
must prove BOTH absence of knowledge AND exercise of all due diligence. -/
def cfrcVicariousDefenceValid (withoutKnowledge allDueDiligence : Bool) : Bool :=
  withoutKnowledge && allDueDiligence

/-- s. 8: Deemed charitable endowment under Act VI of 1890 for every `charitableFund` under
this Act (overriding Act VI of 1890 s. 2's religious exclusion). -/
def cfrcDeemedCharitableEndowment1890 (cat : CfrcFundCategory) : Bool :=
  decide (cat = .charitableFund)

def cfrcAppealAndPenaltyText : StatutoryText :=
  { act := "Charitable Funds (Regulation of Collections) Act, 1953 (XXXI of 1953)"
    citation := "Sections 10(2), 11, 12, 13, 14, and 15"
    pdfFile := cfrcPdf
    pdfPage := 6
    verbatim := "(2) Any person who is dissatisfied with any order passed or direction given or refusal to make any order or give any direction by the sanctioning authority, may within thirty days of the order, direction or refusal, appeal against it to the appellate authority, and the appellate authority may thereupon make such order as it thinks fit in accordance with this Act. | The Commissioner and when the order sought to be revised is passed by the Commissioner the Provincial Government may at any time revise any order made by the appellate authority or otherwise under this Act and pass such order in accordance with this Act as it deems proper. | Any person who acts in contravention of any of the provisions of this Act or the rules made thereunder or of any order made, direction given or condition imposed under this Act shall be punished with imprisonment of either description for a term which may extend to six months or with fine or with both. | An offence punishable under this Act shall be cognizable, bailable and non-compoundable. | No prosecution under this Act shall be commences except with the previous sanction of the District Magistrate. | No court inferior to that of a magistrate of the first class shall try an offence under this Act." }

/-- s. 10(2): 30-day appeal clock from sanctioning authority order, direction, or refusal. -/
def cfrcAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

/-- s. 11: Revision authority routing — Commissioner ordinarily, or Provincial Government when
the order sought to be revised was passed by the Commissioner. -/
inductive CfrcRevisionAuthority where
  | commissioner
  | provincialGovernment
  deriving DecidableEq, Repr

def cfrcRevisionForum (orderPassedByCommissioner : Bool) : CfrcRevisionAuthority :=
  if orderPassedByCommissioner then .provincialGovernment else .commissioner

/-- s. 12: General contravention penalty band — ≤ 6 months imprisonment of either description,
or fine (unexpressed ceiling, PPC s. 63 non-excessiveness), or both. -/
def cfrcContraventionBand : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := none, mode := .eitherOrBoth }

/-- s. 13: Statutory procedural classification (cognizable, bailable, non-compoundable). -/
structure CfrcOffenceProfile where
  cognizable   : Bool
  bailable     : Bool
  compoundable : Bool
  deriving DecidableEq, Repr

def cfrcStatutoryOffenceProfile : CfrcOffenceProfile :=
  { cognizable := true, bailable := true, compoundable := false }

/-- s. 14: District Magistrate previous-sanction gate. -/
def cfrcProsecutionSanctioned (dmSanction : Bool) : Bool :=
  dmSanction

/-- s. 15: `"No court inferior to that of a magistrate of the first class shall try"` — superior
courts remain competent. -/
def cfrcTrialCourtCompetent (court : CriminalCourtTier) : Bool :=
  courtNotInferiorTo .magistrateFirstClass court

/-- ss. 14–15 combined: sanctioned prosecution before a competent court. -/
def cfrcProsecutionCompetent (dmSanction : Bool) (court : CriminalCourtTier) : Bool :=
  cfrcProsecutionSanctioned dmSanction && cfrcTrialCourtCompetent court

/-- **ss. 2(b)–(c) exact rupee partition:** for non-direct, non-institutional collections within
the Act's extent and not exempted under s. 17, `≤ Rs. 250` is unregulated, `251..5000` is a
private fund, and `> Rs. 5,000` is a charitable fund. -/
theorem cfrc_noninstitutional_rupee_partition (amt : Nat) :
    (amt ≤ 250 → cfrcClassifyFund true false false amt = .unregulated) ∧
    (250 < amt → amt ≤ 5000 → cfrcClassifyFund true false false amt = .privateFund) ∧
    (5000 < amt → cfrcClassifyFund true false false amt = .charitableFund) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    show (if amt ≤ 250 then CfrcFundCategory.unregulated
          else if amt ≤ 5000 then CfrcFundCategory.privateFund
          else CfrcFundCategory.charitableFund) = .unregulated
    rw [if_pos h]
  · intro hgt hle
    show (if amt ≤ 250 then CfrcFundCategory.unregulated
          else if amt ≤ 5000 then CfrcFundCategory.privateFund
          else CfrcFundCategory.charitableFund) = .privateFund
    rw [if_neg (Nat.not_le_of_gt hgt), if_pos hle]
  · intro hgt
    have hgt250 : 250 < amt := Nat.lt_trans (by decide +kernel : 250 < 5000) hgt
    show (if amt ≤ 250 then CfrcFundCategory.unregulated
          else if amt ≤ 5000 then CfrcFundCategory.privateFund
          else CfrcFundCategory.charitableFund) = .charitableFund
    rw [if_neg (Nat.not_le_of_gt hgt250), if_neg (Nat.not_le_of_gt hgt)]

/-- **Cross-statute override theorem (Act VI of 1890 s. 2 vs. Act XXXI of 1953 s. 8):** an
exclusively religious institutional fund (e.g., mosque or dargah) fails Act VI of 1890 s. 2 on
its own, yet — **when collected within the s. 1(2) extent and not exempted under s. 17** — for
any collection amount it is classified `.charitableFund` under Act XXXI of 1953 s. 2(c)(ii) and
deemed a charitable endowment for Act VI of 1890 by s. 8. Outside that gate (e.g., a Lahore
mosque fund, or an exempted fund) s. 8 does not reach it. -/
theorem cfrc_s8_overrides_cea_s2_for_religious_institution (amt : Nat) :
    ceaIsCharitablePurpose true true = false ∧
    cfrcDeemedCharitableEndowment1890 (cfrcClassifyFund true false true amt) = true ∧
    cfrcDeemedCharitableEndowment1890 (cfrcClassifyFund false false true amt) = false :=
  ⟨rfl, rfl, rfl⟩

/-- **ss. 1(2) & 17 gate:** a fund outside the Act's extent or exempted under s. 17 is never
regulated or deemed a charitable endowment, whatever its purpose or amount. -/
theorem cfrc_outside_extent_or_exempt_not_swept (direct inst : Bool) (amt : Nat) :
    cfrcClassifyFund false direct inst amt = .outsideActOrExempt ∧
    cfrcDeemedCharitableEndowment1890 (cfrcClassifyFund false direct inst amt) = false :=
  ⟨rfl, rfl⟩

theorem cfrc_all_boundaries :
    cfrcClassifyFund true true true 100000 = .unregulated ∧
    cfrcClassifyFund true false true 10 = .charitableFund ∧
    cfrcClassifyFund false false true 10 = .outsideActOrExempt ∧
    cfrcClassifyFund true false false 250 = .unregulated ∧
    cfrcClassifyFund true false false 251 = .privateFund ∧
    cfrcClassifyFund true false false 5000 = .privateFund ∧
    cfrcClassifyFund true false false 5001 = .charitableFund ∧
    cfrcPrivateCollectionLawful true true = true ∧
    cfrcPrivateCollectionLawful true false = false ∧
    cfrcCharitableCollectionLawful true true true = true ∧
    cfrcCharitableCollectionLawful true true false = false ∧
    cfrcVicariousDefenceValid true true = true ∧
    cfrcVicariousDefenceValid true false = false ∧
    cfrcDeemedCharitableEndowment1890 .charitableFund = true ∧
    cfrcDeemedCharitableEndowment1890 .privateFund = false ∧
    cfrcAppealTimely 10 40 = true ∧ cfrcAppealTimely 10 41 = false ∧
    sentenceLawful cfrcContraventionBand 6 50000 = true ∧
    sentenceLawful cfrcContraventionBand 7 0 = false ∧
    cfrcProsecutionCompetent true .magistrateFirstClass = true ∧
    cfrcProsecutionCompetent true .superiorCourt = true ∧
    cfrcProsecutionCompetent true .magistrateSecondClass = false ∧
    cfrcProsecutionCompetent false .magistrateFirstClass = false ∧
    cfrcDiversionLawful false false true = false ∧
    cfrcDiversionLawful true false true = true ∧
    cfrcCustodyTransferLawful false false = false ∧
    cfrcCustodyTransferLawful true false = true ∧
    cfrcRevisionForum false = .commissioner ∧
    cfrcRevisionForum true = .provincialGovernment ∧
    cfrcStatutoryOffenceProfile.cognizable = true ∧
    cfrcStatutoryOffenceProfile.bailable = true ∧
    cfrcStatutoryOffenceProfile.compoundable = false := by
  decide +kernel

/-! ## 8. Land Acquisition (Mines) Act, 1885 (XVIII of 1885)

*Primary-source note:* s. 17 prints `"Land Acquisition Act, 1894 (I of 1884)"` (printer typo for
`1894`) while retaining `"1870"` in its section heading. -/

def lamExclusionAndNoticeText : StatutoryText :=
  { act := "Land Acquisition (Mines) Act, 1885 (XVIII of 1885)"
    citation := "Sections 3(3), 4, and 5(1)–(4)"
    pdfFile := lamPdf
    pdfPage := 3
    verbatim := "(3) If any such statement is inserted in the declaration, award or reference, or published as aforesaid, the mines of coal, ironstone, slate or other minerals under the land or portion of the land specified in the statement, except as aforesaid, shall not vest in The Government when the land so vests under the said Act. | If the person for the time being immediately entitled to work or get any mines or minerals lying under any land so acquired is desirous of working or getting the same, he shall give the Provincial Government notice in writing of his intention so to do sixty days before the commencement of working. | (1) At any time or times after the receipt of a notice under the last foregoing section and whether before or after the expiration of the said period of sixty days, the Provincial Government may cause the mines or minerals to be inspected by a person appointed by it for the purpose; | (3) If the declaration mentioned in case (a) is made, then those mines or minerals, or that part thereof, shall not thereafter be worked or gotten by any person. (4) If the declaration mentioned in case (b) is made, then those mines or minerals, or that part thereof, shall not thereafter be worked or gotten by any person save in the manner and subject to the restrictions specified by the Provincial Government." }

def lamWorkingAndAirwaysText : StatutoryText :=
  { act := "Land Acquisition (Mines) Act, 1885 (XVIII of 1885)"
    citation := "Sections 7(1) and 8"
    pdfFile := lamPdf
    pdfPage := 4
    verbatim := "(1) If before the expiration of the said sixty days the Provincial Government does not publish a declaration as provided in section 5, the owner, lessee or occupier of the mines may, unless and until such a declaration is subsequently made, work the mines or any part thereof in a manner proper and necessary for the beneficial working thereof, and according to the usual manner of working such mines in the local area where the same are situate. | but no such airway, headway, gateway or water-level shall be of greater dimensions or section than may be prescribed by the Provincial Government in this behalf, and, where no dimensions are so prescribed, not greater than eight feet wide and eight feet high, nor shall the same be cut or made upon any part of the surface or works, or so as to injure the same, or to interfere with the use thereof." }

/-- s. 3(1), (3): Underlying mines/minerals vest in Government iff no exclusion statement was
made OR the minerals are necessary to dig/carry away/use in constructing the work. -/
def lamMinesVestInGovt (exclusionStatementMade necessaryForConstruction : Bool) : Bool :=
  (!exclusionStatementMade) || necessaryForConstruction

/-- s. 4: Mandatory 60-day written advance notice before commencing to work excluded mines. -/
def lamMiningNoticeWaitingElapsed (noticeDay workStartDay : Nat) : Bool :=
  afterWaitingPeriod noticeDay workStartDay 60

inductive LamDeclarationStatus where
  | nonePublished
  | restrictedS5_2b
  | preventedS5_2a
  deriving DecidableEq, Repr

/-- ss. 4, 5(3)–(4), & 7(1): Whether working excluded mines on `workDay` is lawful. -/
def lamMiningWorkLawful (noticeDay workDay : Nat) (status : LamDeclarationStatus)
    (properLocalUsualManner compliesWithRestrictions : Bool) : Bool :=
  lamMiningNoticeWaitingElapsed noticeDay workDay &&
    match status with
    | .nonePublished => properLocalUsualManner
    | .restrictedS5_2b => compliesWithRestrictions
    | .preventedS5_2a => false

/-- s. 8: Default maximum dimensions for airways/headways/gateways/water-levels through
prevented or restricted strata (where not otherwise prescribed): `≤ 8 ft` wide AND `≤ 8 ft`
high, and must not cut/injure/interfere with surface or works. -/
def lamDefaultAirwayLawful (widthFt heightFt : Nat) (cutsOrInjuresSurface : Bool) : Bool :=
  (!cutsOrInjuresSurface) && decide (widthFt ≤ 8) && decide (heightFt ≤ 8)

def lamSurfaceCompensationText : StatutoryText :=
  { act := "Land Acquisition (Mines) Act, 1885 (XVIII of 1885)"
    citation := "Section 10"
    pdfFile := lamPdf
    pdfPage := 5
    verbatim := "If any loss or damage is sustained by the owner or occupier of the lands lying over any such mines, the working whereof has been so prevented or restricted as aforesaid (and not being the owner, lessee or occupier of those mines), by reason of the making of any such airway or other works as aforesaid, which or any like work it would not have been necessary to make but for the working of the mines having been so prevented or restricted as aforesaid, the Provincial Government shall pay full compensation to that owner or occupier of the surface lands for the loss or damage so sustained by him." }

/-- s. 10: Full compensation for surface-land loss/damage caused by airways necessitated by
s. 5 restriction/prevention is payable to a surface owner/occupier who is NOT the mine
owner, lessee, or occupier. -/
def lamSurfaceOwnerEligibleForS10Comp
    (isSurfaceOwnerOrOccupier isMineOwnerLesseeOrOccupier airwayNecessitatedByS5 : Bool) : Bool :=
  isSurfaceOwnerOrOccupier && (!isMineOwnerLesseeOrOccupier) && airwayNecessitatedByS5

def lamInspectionAndTransferText : StatutoryText :=
  { act := "Land Acquisition (Mines) Act, 1885 (XVIII of 1885)"
    citation := "Sections 11, 12, and 14"
    pdfFile := lamPdf
    pdfPage := 5
    verbatim := "an officer appointed for this purpose by the Provincial Government may, after giving twenty-four hours’ notice in writing, enter into and return from any such mines or the works connected therewith; | If any owner, lessee or occupier of any such mines or works refuses to allow any officer appointed by the | Provincial Government for that purpose to enter into and inspect any such mines or works in manner aforesaid, he shall be punished with fine which may extend to two hundred rupees. | then sections 4 to 13, both inclusive, shall be read as if for the words “the | provincial Government”, wherever they occur in those sections except in section 5, sub-section (5), and section 8, the words “the local authority or Company, as the case may be, which has acquired the land,” were substituted." }

/-- s. 11: Mandatory 24-hour written advance notice before an officer enters and inspects mines. -/
def lamInspectionNoticeElapsed (noticeHour entryHour : Nat) : Bool :=
  afterWaitingPeriod noticeHour entryHour 24

/-- s. 12: Penalty band for refusing to allow mine inspection — fine only up to Rs. 200. -/
def lamRefusalInspectionBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 200, mode := .fineOnly }

/-- s. 14: When acquired land is transferred to a local authority or Company, `"Provincial
Government"` is replaced in ss. 4–13 EXCEPT s. 5(5) and s. 8. -/
def lamSubstitutedForLocalAuthOrCompany (sectionNum : Nat) (isS5Sub5 : Bool) : Bool :=
  decide (4 ≤ sectionNum) && decide (sectionNum ≤ 13) &&
    decide (sectionNum ≠ 8) && (!isS5Sub5)

/-- **s. 14 local-authority/Company carve-out:** even after land is transferred to a local
authority or Company, the powers under s. 5(5) and s. 8 remain vested in the Provincial
Government (not substituted). -/
theorem lam_s14_carves_out_s5_5_and_s8 :
    lamSubstitutedForLocalAuthOrCompany 5 true = false ∧
    lamSubstitutedForLocalAuthOrCompany 8 false = false :=
  ⟨rfl, rfl⟩

/-- **s. 5(3) absolute prohibition:** once a s. 5(2)(a) prevention declaration is published,
working the mines is unlawful on any date. -/
theorem lam_prevented_bars_all_working (n w : Nat) (p c : Bool) :
    lamMiningWorkLawful n w .preventedS5_2a p c = false := by
  unfold lamMiningWorkLawful
  exact z_and_false_right _

/-- **s. 8 cross-sectional area cap:** any lawful default-dimension airway (`≤ 8 ft × 8 ft`)
has cross-sectional area at most `64 sq ft`. -/
theorem lam_default_airway_area_le_64 {w h : Nat} {surf : Bool}
    (hok : lamDefaultAirwayLawful w h surf = true) :
    w * h ≤ 64 := by
  have hw : w ≤ 8 := of_decide_eq_true (z_and_right (z_and_left hok))
  have hh : h ≤ 8 := of_decide_eq_true (z_and_right hok)
  exact Nat.le_trans (Nat.mul_le_mul_right h hw) (Nat.mul_le_mul_left 8 hh)

theorem lam_all_boundaries :
    lamMinesVestInGovt true false = false ∧
    lamMinesVestInGovt true true = true ∧
    lamMinesVestInGovt false false = true ∧
    lamMiningNoticeWaitingElapsed 10 70 = true ∧
    lamMiningNoticeWaitingElapsed 10 69 = false ∧
    lamMiningWorkLawful 10 70 .nonePublished true false = true ∧
    lamMiningWorkLawful 10 69 .nonePublished true false = false ∧
    lamMiningWorkLawful 10 70 .restrictedS5_2b false true = true ∧
    lamMiningWorkLawful 10 70 .restrictedS5_2b true false = false ∧
    lamMiningWorkLawful 10 70 .preventedS5_2a true true = false ∧
    lamDefaultAirwayLawful 8 8 false = true ∧
    lamDefaultAirwayLawful 9 8 false = false ∧
    lamDefaultAirwayLawful 8 8 true = false ∧
    lamInspectionNoticeElapsed 10 34 = true ∧
    lamInspectionNoticeElapsed 10 33 = false ∧
    sentenceLawful lamRefusalInspectionBand 0 200 = true ∧
    sentenceLawful lamRefusalInspectionBand 0 201 = false ∧
    lamSubstitutedForLocalAuthOrCompany 4 false = true ∧
    lamSubstitutedForLocalAuthOrCompany 5 true = false ∧
    lamSubstitutedForLocalAuthOrCompany 8 false = false ∧
    lamSubstitutedForLocalAuthOrCompany 13 false = true ∧
    lamSubstitutedForLocalAuthOrCompany 14 false = false ∧
    lamSurfaceOwnerEligibleForS10Comp true false true = true ∧
    lamSurfaceOwnerEligibleForS10Comp true true true = false := by
  decide +kernel

/-! ## 9. Land Improvement Loans Act, 1883 (XIX of 1883)

*Primary-source finding:* The **35-year ordinary repayment cap** sits in **s. 6(2)** (not s. 6(1)!);
s. 6(1) fixes the starting date (actual advance of the loan, or the advance of the **last loan
instalment actually paid** over by Government) of the rule-fixed period, s. 6(2) caps that
rule-fixed period (it does not entitle a borrower to 35 years), while s. 6(3) expressly allows
rules to extend repayment to or **beyond** 35 years
having regard to the durability of the work and generational equity. -/

def lilaLoanAndObjectionText : StatutoryText :=
  { act := "Land Improvement Loans Act, 1883 (XIX of 1883)"
    citation := "Sections 4(1) and 5(2) Proviso"
    pdfFile := lilaPdf
    pdfPage := 3
    verbatim := "for the purpose of making any improvement, to any person having a right to make that improvement, or, with the consent of that person, to any other person. | Provided that, when the question raised by an objection is, in the opinion of the officer, one of such a nature that it cannot be satisfactorily decided except by a Civil Court, he shall postpone his proceedings on the application until the question has been so decided." }

def lilaRepaymentAndRecoveryText : StatutoryText :=
  { act := "Land Improvement Loans Act, 1883 (XIX of 1883)"
    citation := "Sections 6(1)–(3) and 7(1)–(3)"
    pdfFile := lilaPdf
    pdfPage := 4
    verbatim := "(1) Every loan granted under this Act shall be made repayable by installments (in the form of an annuity or otherwise), within such period from the date of the actual advance of the loan, or, when the loan is advanced in installments, from the date of the advance of the last installment actually paid as may, from time to time, be fixed by the rules made under this Act. (2) The period fixed as aforesaid shall not ordinarily exceed thirty-five years. (3) The Provincial Government | the rules fixing the period, shall, in considering whether the period should extend to thirty-five years, or whether it should extend beyond thirty-five years, have regard to the durability of the work for the purpose of which the loan is granted, and to the expediency of the cost of the work being paid by the generation of persons who will immediately benefit by the work. | Provided that no proceeding in respect of any land under clause (c) shall affect any interest in that land which existed before the date of the order granting the loan, other than the interest of the borrower, and of mortgagees of, or persons having charges on, that interest, and, where the loan is granted under section 4 with the consent of another person, the interest of that person, and of mortgagees of, or persons having charges on, that interest. (2) When any sum due on account of any such loan, interest or costs is paid to the Collector by a surety or an owner of property comprised in any collateral security, or is recovered under sub-section (1) by the Collector from a surety or out of any such property, the Collector shall, on the application of the surety or the owner of that property (as the case may be), recover that sum on his behalf from the borrower, or out of the land for the benefit of which the loan has been granted, in manner provided by sub-section (1). (3) It shall be in the discretion of a Collector acting under this section to determine the order in which he will resort to the various modes of recovery permitted by it." }

/-- s. 4(1): Borrower eligibility — either holds the right to make the improvement, or has the
consent of the person holding that right. -/
def lilaApplicantEligible (hasRightToImprove hasRightHolderConsent : Bool) : Bool :=
  hasRightToImprove || hasRightHolderConsent

/-- s. 5(2) Proviso: Mandatory postponement when an objection raises a question resolvable only
by a Civil Court. -/
def lilaMustPostponeForCivilCourt (requiresCivilCourtDecision : Bool) : Bool :=
  requiresCivilCourtDecision

/-- s. 6(2): The **ordinary statutory ceiling** (35 years) on the repayment period that the
rules may fix. It is a cap on the rule-maker, not a borrower entitlement: if the rules fix
10 years, the borrower must repay within 10 years. -/
def lilaOrdinaryRepaymentCapYears : Nat := 35

/-- s. 6(2): Whether a rule-fixed repayment period (`ruleYears`) lies within the ordinary
35-year ceiling. -/
def lilaRuleRepaymentPeriodWithinOrdinaryCap (ruleYears : Nat) : Bool :=
  decide (0 < ruleYears) && decide (ruleYears ≤ lilaOrdinaryRepaymentCapYears)

/-- s. 6(1): The loan must be repaid within the **rule-fixed** period, running from the date of
the actual advance of the loan or, when the loan is advanced in instalments, from the date of
the advance of the last loan instalment actually paid over by Government. Days are absolute
day numbers and `rulePeriodDays` is the rule-fixed period expressed in days (counted on the
calendar from that advance date). -/
def lilaRepaymentDeadlineDay (lastActualAdvanceDay rulePeriodDays : Nat) : Nat :=
  lastActualAdvanceDay + rulePeriodDays

def lilaRepaymentWithinRulePeriod (lastActualAdvanceDay repaymentDay rulePeriodDays : Nat) :
    Bool :=
  decide (lastActualAdvanceDay ≤ repaymentDay) &&
    decide (repaymentDay ≤ lilaRepaymentDeadlineDay lastActualAdvanceDay rulePeriodDays)

/-- s. 6(2)–(3): Rule-fixed repayment ceiling — `≤ 35 years` ordinarily, or `≤ ruleYears`
when the Provincial Government invokes s. 6(3) extraordinary durability/generation grounds. -/
def lilaRuleRepaymentPeriodValid (extraordinaryS6_3Rule : Bool) (ruleYears : Nat) : Bool :=
  decide (0 < ruleYears) &&
    (extraordinaryS6_3Rule || decide (ruleYears ≤ lilaOrdinaryRepaymentCapYears))

/-- s. 7(1)(c) Proviso: A pre-existing interest in the benefited land (existing before the
loan-granting order) is affected by land-revenue recovery out of the land ONLY if it is the
interest (or mortgagee/charge-holder) of the borrower or of a consenting s. 4 right-holder. -/
def lilaPriorInterestAffectedByS7_1c
    (existedBeforeLoanOrder isBorrowerOrEncumbrancer isConsentingS4OrEncumbrancer : Bool) : Bool :=
  (!existedBeforeLoanOrder) || isBorrowerOrEncumbrancer || isConsentingS4OrEncumbrancer

def lilaConclusiveEvidenceText : StatutoryText :=
  { act := "Land Improvement Loans Act, 1883 (XIX of 1883)"
    citation := "Sections 8 and 9"
    pdfFile := lilaPdf
    pdfPage := 5
    verbatim := "A written order under the hand of an officer empowered to make loans under this Act granting a loan to, or with the consent of, a person mentioned therein, for the purpose of carrying out a work described therein, for the benefit of land specified therein, shall, for the purposes of this Act, be conclusive evidence- (a) that the work described is an improvement within the meaning of this Act; (b) that the person mentioned had at the date of the order a right to make such an improvement; and (c) that the improvement is one benefiting the land specified. | and a statement showing the portion of that amount which as among themselves each is bound to contribute is entered upon the order granting the loan and is signed by each of them and by the officer making the order, that statement shall be conclusive evidence of the portion of that amount which as among themselves each of those persons is bound to contribute." }

/-- s. 9: Joint-and-several contribution schedule is conclusive evidence inter se iff entered
upon the loan-granting order AND signed by every joint borrower AND by the granting officer. -/
def lilaContributionScheduleConclusive
    (enteredOnOrder signedByAllBorrowers signedByGrantingOfficer : Bool) : Bool :=
  enteredOnOrder && signedByAllBorrowers && signedByGrantingOfficer

def lilaAssessmentExemptionText : StatutoryText :=
  { act := "Land Improvement Loans Act, 1883 (XIX of 1883)"
    citation := "Section 11"
    pdfFile := lilaPdf
    pdfPage := 5
    verbatim := "When land is improved with the aid of a loan granted under this Act, the increase in value derived from the improvement shall not be taken into account in revising the assessment of land -revenue on the land:" }

def lilaAssessmentProvisoText : StatutoryText :=
  { act := "Land Improvement Loans Act, 1883 (XIX of 1883)"
    citation := "Section 11, Proviso (1)"
    pdfFile := lilaPdf
    pdfPage := 6
    verbatim := "(1) where the improvement consists of the reclamation of waste-land, or of the irrigation of land assessed at unirrigated rates, the increase may be so taken into account after the expiration of such period as may be fixed by rules to be framed by the Provincial Government" }

/-- s. 11 & Proviso (1): Whether the increase in land value from a loan-aided improvement may
be taken into account in revising land-revenue assessment — only for waste-land reclamation or
irrigation of land assessed at unirrigated rates, and only after the rule-fixed period has
expired. `completedYearsSinceImprovement` is the number of whole years **elapsed** since the
improvement (anniversary-to-anniversary), not a calendar-year label. -/
def lilaValueIncreaseAssessable (isWasteReclamationOrUnirrigatedIrrigation : Bool)
    (completedYearsSinceImprovement ruleExemptionYears : Nat) : Bool :=
  isWasteReclamationOrUnirrigatedIrrigation &&
    elapsedAtLeastUnits completedYearsSinceImprovement ruleExemptionYears

/-- **s. 6(1) instalment-clock shift:** when Government advances a later final loan instalment
(`adv₁ ≤ adv₂`), the repayment deadline moves back by the same interval, and any repayment on or
after that later advance that was within the rule-fixed period measured from the earlier
advance stays within it measured from the later one. -/
theorem lila_later_final_instalment_extends_deadline {adv₁ adv₂ pay period : Nat}
    (hle : adv₁ ≤ adv₂) (hpay : adv₂ ≤ pay)
    (h : lilaRepaymentWithinRulePeriod adv₁ pay period = true) :
    lilaRepaymentDeadlineDay adv₁ period ≤ lilaRepaymentDeadlineDay adv₂ period ∧
    lilaRepaymentWithinRulePeriod adv₂ pay period = true := by
  have hdl : lilaRepaymentDeadlineDay adv₁ period ≤ lilaRepaymentDeadlineDay adv₂ period :=
    Nat.add_le_add_right hle period
  have hp : pay ≤ lilaRepaymentDeadlineDay adv₁ period := of_decide_eq_true (z_and_right h)
  exact ⟨hdl, z_and_intro (decide_eq_true hpay) (decide_eq_true (Nat.le_trans hp hdl))⟩

/-- **s. 6(2) cap is not an entitlement:** a repayment 20 years (7,305 days) after the last
advance is outside a 10-year (3,653-day) rule-fixed period even though both periods lie within
the ordinary 35-year ceiling. -/
theorem lila_rule_period_not_ordinary_cap :
    lilaRuleRepaymentPeriodWithinOrdinaryCap 10 = true ∧
    lilaRepaymentWithinRulePeriod 0 7305 3653 = false := by
  decide +kernel

/-- **s. 7(1)(c) Proviso third-party protection:** an unconsenting third party's pre-existing
interest in the benefited land is never affected by Collector recovery out of the land. -/
theorem lila_unconsenting_prior_third_party_protected :
    lilaPriorInterestAffectedByS7_1c true false false = false := rfl

/-- **s. 11 permanent exemption for ordinary improvements:** improvements other than waste-land
reclamation or irrigation of unirrigated-rate land are never assessable on land-revenue
revision, regardless of elapsed years. -/
theorem lila_ordinary_improvement_permanently_exempt (elapsedYrs ruleYrs : Nat) :
    lilaValueIncreaseAssessable false elapsedYrs ruleYrs = false := rfl

theorem lila_all_boundaries :
    lilaApplicantEligible true false = true ∧
    lilaApplicantEligible false true = true ∧
    lilaApplicantEligible false false = false ∧
    lilaMustPostponeForCivilCourt true = true ∧
    lilaRuleRepaymentPeriodWithinOrdinaryCap 35 = true ∧
    lilaRuleRepaymentPeriodWithinOrdinaryCap 36 = false ∧
    lilaRuleRepaymentPeriodWithinOrdinaryCap 0 = false ∧
    lilaRepaymentWithinRulePeriod 100 3753 3653 = true ∧
    lilaRepaymentWithinRulePeriod 100 3754 3653 = false ∧
    lilaRepaymentWithinRulePeriod 100 99 3653 = false ∧
    lilaRuleRepaymentPeriodValid false 35 = true ∧
    lilaRuleRepaymentPeriodValid false 36 = false ∧
    lilaRuleRepaymentPeriodValid true 50 = true ∧
    lilaRuleRepaymentPeriodValid true 0 = false ∧
    lilaPriorInterestAffectedByS7_1c true true false = true ∧
    lilaPriorInterestAffectedByS7_1c true false true = true ∧
    lilaPriorInterestAffectedByS7_1c true false false = false ∧
    lilaPriorInterestAffectedByS7_1c false false false = true ∧
    lilaValueIncreaseAssessable true 10 10 = true ∧
    lilaValueIncreaseAssessable true 9 10 = false ∧
    lilaValueIncreaseAssessable false 50 10 = false ∧
    lilaContributionScheduleConclusive true true true = true ∧
    lilaContributionScheduleConclusive true true false = false := by
  decide +kernel

/-! ## 10. Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)

*Primary-source findings:* (i) The Act contains **no express statutory appeal section or appeal
clock**; (ii) s. 6's marginal heading in the PDF prints `"Provincial maintenance orders"` for
`"provisional maintenance orders"`; (iii) s. 7(4) proviso caps any confirmed maintenance rate at
the rate proposed in the foreign provisional order while expressly overriding domestic pecuniary
limits of the Court of summary jurisdiction. -/

def moeDefsText : StatutoryText :=
  { act := "Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)"
    citation := "Sections 1(2) and 2"
    pdfFile := moePdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | “Court of summary jurisdiction” means the Court * * * of a District Magistrate; | “maintenance order” means a decree or order, other than an order of affiliation, made by a Court in the exercise of civil or criminal jurisdiction for the periodical payment of sums of money towards the maintenance of the wife or other dependants of the person against whom the order is made;" }

def moeRegistrationAndProvisionalText : StatutoryText :=
  { act := "Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)"
    citation := "Sections 3, 4(1)–(2), and 6(1)"
    pdfFile := moePdf
    pdfPage := 3
    verbatim := "declare that this Act applies in respect of that country and thereupon it shall apply accordingly. | (2) The Court in which an order is to be so registered as aforesaid shall, if the Court by which the order was made was, in the opinion of the Federal Government, a Court of superior jurisdiction, be a High Court, and, if the Court was not, to its opinion, a Court of superior jurisdiction, be a Court of summary jurisdiction. | but in such case the order shall be provisional only and shall have no effect unless and until confirmed by a competent Court in such territory." }

/-- s. 2: Enforceable `"maintenance order"` gate — periodical payment for wife/dependants,
strictly excluding an order of affiliation. -/
def moeIsMaintenanceOrder (isPeriodicalMaintenanceForDependants isAffiliationOrder : Bool) : Bool :=
  isPeriodicalMaintenanceForDependants && (!isAffiliationOrder)

inductive MoeRegistrationForum where
  | highCourt
  | courtOfSummaryJurisdiction
  deriving DecidableEq, Repr

/-- s. 4(2): Registration routing in Pakistan based on whether the originating Court in the
reciprocating territory was, in the Federal Government's opinion, a Court of superior
jurisdiction. -/
def moeRegistrationForum (originatingCourtSuperior : Bool) : MoeRegistrationForum :=
  if originatingCourtSuperior then .highCourt else .courtOfSummaryJurisdiction

/-- s. 6(1): A provisional order made in Pakistan against a respondent resident in a
reciprocating territory has no effect unless and until confirmed by a competent Court there. -/
def moePakProvisionalOrderEffective (confirmedByReciprocatingCourt : Bool) : Bool :=
  confirmedByReciprocatingCourt

def moeVariationAndDefenceText : StatutoryText :=
  { act := "Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)"
    citation := "Sections 6(6) Proviso and 7(3)–(4)"
    pdfFile := moePdf
    pdfPage := 4
    verbatim := "Provided that, on the making of a varying or rescinding order, the Court shall send a certified copy thereof to the Federal Government for transmission to the proper authority of the reciprocating territory in which the original order was confirmed, or to which it was sent for confirmation and that, in the case of an order varying the original order, the order shall not have any effect unless and until confirmed in like manner as the original order. | (3) At the hearing it shall be open to the person to whom the summons was issued to raise any defence which he might have raised in the original proceedings had he been a party thereto, but no other defence, and the certificate from the Court which made the provisional order stating the grounds on which the making of the order might have been opposed if the person against whom the order was made had been a party to the proceedings shall be conclusive evidence that those grounds are grounds on which objection may be taken. (4) If at the hearing the person served with the summons does not appear or, on appearing, fails to satisfy the Court that the order ought not to be confirmed, the Court may, notwithstanding any pecuniary limit imposed on its power by any law for the time being in force in Pakistan, confirmed the order either without modification or with such modifications as to the Court after hearing the evidence may seem just:" }

def moeRateCapAndChargesText : StatutoryText :=
  { act := "Maintenance Orders Enforcement Act, 1921 (XVIII of 1921)"
    citation := "Sections 7(4) Proviso, 8(1), and 9"
    pdfFile := moePdf
    pdfPage := 5
    verbatim := "Provided that no sum shall be awarded as maintenance under this section, or shall be recoverable as such, at a rate exceeding that proposed in the provisional order. | where an order has been registered under this Act in a High Court, the order shall, from the date of such registration, be of the same force and effect, and all proceedings may be taken thereon as if it had been an order originally obtained in the High Court in the exercise of its civil jurisdiction, or in such Civil Court subordinate to that High Court as may be named by the High Court in this behalf, and that Court shall have power to enforce the order accordingly. | A Court in registering or confirming an order for maintenance in accordance with the provisions of this Act shall direct that the charges for the transmission to the Court, from which the order has been received or in which the provisional order has been made, as the case may be, of the sum awarded as maintenance shall be borne by the person against whom the order has been so made or confirmed, and shall be recovered from him in addition to the sum awarded as maintenance and in addition to, and in the same manner as, such other costs and charges as may be awarded or levied by the Court." }

/-- s. 6(6) Proviso: After confirmation of a Pakistani provisional order, a subsequent
**varying** order has no effect until confirmed in like manner, whereas a **rescinding** order
requires no confirmation to take effect (though both require certified transmission). -/
def moeSubsequentOrderEffective (isRescission confirmedByReciprocatingCourt : Bool) : Bool :=
  isRescission || confirmedByReciprocatingCourt

/-- s. 7(3): At confirmation of a foreign provisional order, only defences available in the
original foreign proceedings may be raised. -/
def moeConfirmationDefenceAdmissible (availableInOriginatingProceedings : Bool) : Bool :=
  availableInOriginatingProceedings

/-- s. 7(4) & Proviso: Confirmed maintenance rate may override domestic pecuniary limits of the
summary Court, but can NEVER exceed the rate proposed in the foreign provisional order. -/
def moeConfirmedRateLawful (proposedRate confirmedRate : Nat) : Bool :=
  decide (confirmedRate ≤ proposedRate)

/-- s. 8(1): A High Court-registered foreign maintenance order is enforceable from the
registration date onwards (`registrationDay ≤ enforcementDay`). -/
def moeHighCourtOrderEnforceable (registrationDay enforcementDay : Nat) : Bool :=
  decide (registrationDay ≤ enforcementDay)

/-- s. 9: Total recoverable sum from respondent includes maintenance plus mandatory
transmission charges plus other awarded costs/charges. -/
def moeTotalRecoverable (maintenanceSum transmissionCharges otherCosts : Nat) : Nat :=
  maintenanceSum + transmissionCharges + otherCosts

/-- **s. 2 affiliation exclusion:** an affiliation order is never enforceable under the Act. -/
theorem moe_affiliation_order_excluded (periodical : Bool) :
    moeIsMaintenanceOrder periodical true = false := by
  unfold moeIsMaintenanceOrder
  exact z_and_false_right periodical

/-- **s. 6(6) Proviso asymmetry:** a rescinding order takes effect even without foreign
confirmation, whereas an unconfirmed varying order has no effect. -/
theorem moe_rescission_vs_variation_asymmetry :
    moeSubsequentOrderEffective true false = true ∧
    moeSubsequentOrderEffective false false = false :=
  ⟨rfl, rfl⟩

/-- **s. 7(4) Proviso & s. 9 bounds:** confirmed maintenance never exceeds the proposed rate,
and total recovery under s. 9 is always at least the confirmed maintenance award. -/
theorem moe_rate_and_recovery_bounds {proposed confirmed trans costs : Nat}
    (h : moeConfirmedRateLawful proposed confirmed = true) :
    confirmed ≤ proposed ∧
    confirmed ≤ moeTotalRecoverable confirmed trans costs := by
  refine ⟨of_decide_eq_true h, ?_⟩
  unfold moeTotalRecoverable
  exact Nat.le_trans (z_le_add_right confirmed trans) (z_le_add_right (confirmed + trans) costs)

theorem moe_all_boundaries :
    moeIsMaintenanceOrder true false = true ∧
    moeIsMaintenanceOrder true true = false ∧
    moeRegistrationForum true = .highCourt ∧
    moeRegistrationForum false = .courtOfSummaryJurisdiction ∧
    moePakProvisionalOrderEffective true = true ∧
    moePakProvisionalOrderEffective false = false ∧
    moeSubsequentOrderEffective true false = true ∧
    moeSubsequentOrderEffective false true = true ∧
    moeSubsequentOrderEffective false false = false ∧
    moeConfirmationDefenceAdmissible true = true ∧
    moeConfirmationDefenceAdmissible false = false ∧
    moeConfirmedRateLawful 10000 10000 = true ∧
    moeConfirmedRateLawful 10000 10001 = false ∧
    moeHighCourtOrderEnforceable 50 50 = true ∧
    moeHighCourtOrderEnforceable 50 49 = false ∧
    moeTotalRecoverable 10000 500 250 = 10750 := by
  decide +kernel

/-! ## 11. Treasure-trove Act, 1878 (VI of 1878) -/

def ttThresholdText : StatutoryText :=
  { act := "Treasure-trove Act, 1878 (VI of 1878)"
    citation := "Sections 3 and 4"
    pdfFile := ttPdf
    pdfPage := 3
    verbatim := "“treasure” means anything of any value hidden in the soil, or in anything affixed thereto: | Whenever any treasure exceeding in amount or value ten rupees is found, the finder shall, as soon as practicable, give to the Collector notice in writing___" }

def ttNoticeDepositAndHundredYearText : StatutoryText :=
  { act := "Treasure-trove Act, 1878 (VI of 1878)"
    citation := "Sections 4, 5(a)–(b), 6, and 8"
    pdfFile := ttPdf
    pdfPage := 4
    verbatim := "and either deposit the treasure in the nearest Government treasury, or give the Collector such security as the Collector thinks fit, to produce the treasure at such time and place as he may from time to time require. | and requiring all persons claiming the treasure, or any part thereof, to appear personally or by agent before the Collector on a day and at a place therein mentioned, such day not being earlier than four months, or later than six months, after the date of the publication of such notification; (b) when the place in which the treasure appears to the Collector to have been found was at the date of the finding in the possession of some person other than the finder, the Collector shall also serve on such person a special notice in writing to the same effect. | Any person having any right to such treasure or any part thereof, as owner of the place in which it was found or otherwise, and not appearing as required by the notification issued under section 5, shall forfeit such right. | If, upon an enquiry made under section 7, the Collector sees reason to believe that the treasure was hidden within one hundred years before the date of the finding, by a person appearing as required by the said notification and claiming such treasure, or by some other person under whom such person claims, the Collector shall make an order adjourning the hearing of the case for such period as he deems sufficient, to allow of a suit being instituted in the Civil Court by the claimant, to establish his right." }

/-- s. 4: Discovery notice & deposit/security duty triggers ONLY when the treasure **strictly
exceeds Rs. 10** (`10 < valueRs`). -/
def ttNoticeRequired (valueRs : Nat) : Bool :=
  decide (10 < valueRs)

/-- s. 4: Finder compliance (notice + deposit or approved security whenever `valueRs > 10`). -/
def ttFinderDutySatisfied (valueRs : Nat) (noticeGiven depositedOrSecurity : Bool) : Bool :=
  (!ttNoticeRequired valueRs) || (noticeGiven && depositedOrSecurity)

/-- s. 5(a): The claimant appearance day must be `"not … earlier than four months, or later than
six months, after the date of the publication"` — i.e., on or after the 4-month anniversary and
on or before the 6-month anniversary of publication. `completedMonthsSincePublication` /
`extraDays` measure **elapsed** time from publication (not calendar month labels). -/
def ttClaimantAppearanceBandLawful (completedMonthsSincePublication extraDays : Nat) : Bool :=
  elapsedAtLeastUnits completedMonthsSincePublication 4 &&
    elapsedWithinUnits completedMonthsSincePublication extraDays 6

/-- s. 5(b): Special written notice to the possessor of the place of finding is mandatory
whenever someone other than the finder possessed the place at the date of finding. -/
def ttSpecialPossessorNoticeRequired (finderWasPossessor : Bool) : Bool :=
  !finderWasPossessor

/-- s. 6: Non-appearance forfeits the right of any claimant or place-owner. -/
def ttRightForfeitedForNonAppearance (appearedAsNotified : Bool) : Bool :=
  !appearedAsNotified

/-- s. 8: Treasure `"hidden within one hundred years before the date of the finding"` triggers
adjournment for a Civil Court title suit. `completedYearsHiddenBeforeFinding` / `extraDays`
measure the **elapsed** time from hiding to finding (anniversary-to-anniversary), not the
difference of calendar-year labels. -/
def ttHiddenWithin100Years (completedYearsHiddenBeforeFinding extraDays : Nat) : Bool :=
  elapsedWithinUnits completedYearsHiddenBeforeFinding extraDays 100

def ttAppealAndDivisionText : StatutoryText :=
  { act := "Treasure-trove Act, 1878 (VI of 1878)"
    citation := "Sections 9, 11, and 12 (with Second Proviso)"
    pdfFile := ttPdf
    pdfPage := 5
    verbatim := "Any person aggrieved by a declaration made under this section may appeal against the same within two months from the date thereof to the Chief Controlling Revenue-authority. | and no person other than the finder of such treasure has appeared as required by the notification published under section 5 and claimed a share of the treasure as owner of the place in which it has been found, the Collector shall deliver such treasure to the finder thereof. | If the finder and the person so claiming have not entered into any agreement then in force as to the disposal of the treasure, three-fourths of the treasure shall be allotted to such finder and the residue to such person. If such finder and such person have entered into any such agreement, the treasure shall be disposed of in accordance therewith: | Provided also that, when the Collector has by his declaration under section 9 rejected any claim made under this Act by any person other than the said finder or person claiming as owner of the place in which the treasure was found, such division shall not be made until after the expiration of two months without an appeal having been presented under section 9 by the person whose claim has been so rejected, or when an appeal has been so presented, after such appeal has been dismissed." }

def ttDisputeAndAcquisitionText : StatutoryText :=
  { act := "Treasure-trove Act, 1878 (VI of 1878)"
    citation := "Sections 13, 14, 15, and 16"
    pdfFile := ttPdf
    pdfPage := 6
    verbatim := "and two or more persons have appeared as aforesaid and each of them claimed as owner of the place where such treasure was found, or the right of any person who has so appeared and claimed is disputed by the finder of such treasure, the Collector shall retain such treasure and shall make an order staying his proceedings with a view to the matter being enquired into and determined by a Civil Court. | Any person who has so appeared and claimed may, within one month from the date of such order, institute a suit in the Civil Court to obtain a decree declaring his right; | If no such suit is instituted as aforesaid or if the claims of the plaintiff’s in all such suits are finally rejected, the Collector shall deliver the treasure to the finder. | The Collector may, at any time after making a declaration under section 9, and before delivering or dividing the treasure as hereinbefore provided, declare by writing under his hand his intention to acquire on behalf of the Government the treasure, or any specified portion thereof, by payment to the persons entitled thereto of a sum equal to the value of the materials of such treasure or portion, together with one-fifth of such value, and may place such sum in deposit in his treasury to the credit of such persons; and thereupon such treasure or portion shall be deemed to be the property of Government, and the money so deposited shall be dealt with, as far as may be, as if it were such treasure or portion." }

inductive TtPostDeclarationOutcome where
  | deliverAllToFinder
  | dividePerAgreement
  | divideThreeFourthsFinderOneFourthOwner
  | stayForCivilCourtDispute
  deriving DecidableEq, Repr

/-- ss. 11–13: Post-ownerless-declaration Collector disposal routing based on number of
appearing place-owner claimants, whether the finder disputes a sole claimant, and whether
an agreement between finder and undisputed sole owner is in force. -/
def ttPostDeclarationRouting (ownerClaimantCount : Nat)
    (finderDisputesClaim agreementInForce : Bool) : TtPostDeclarationOutcome :=
  if ownerClaimantCount = 0 then .deliverAllToFinder
  else if ownerClaimantCount = 1 then
    if finderDisputesClaim then .stayForCivilCourtDispute
    else if agreementInForce then .dividePerAgreement
    else .divideThreeFourthsFinderOneFourthOwner
  else .stayForCivilCourtDispute

/-- s. 9: 2-month appeal clock to the Chief Controlling Revenue-authority against a declaration
that treasure is ownerless. `completedMonthsSinceDeclaration` / `extraDays` measure **elapsed**
time from the declaration. -/
def ttOwnerlessAppealTimely (completedMonthsSinceDeclaration extraDays : Nat) : Bool :=
  elapsedWithinUnits completedMonthsSinceDeclaration extraDays 2

/-- s. 12: Exact `3/4` finder / `1/4` place-owner default division predicate (avoiding integer
truncation distortion via exact cross-multiplication). -/
def ttDefaultSplitExact (total finderShare ownerShare : Nat) : Bool :=
  decide (finderShare + ownerShare = total) &&
  decide (4 * finderShare = 3 * total) &&
  decide (4 * ownerShare = total)

/-- s. 12 Second Proviso: Where s. 9 rejected a third-party claim, division is barred until
2 months expire without an appeal OR any presented appeal is dismissed.
`completedMonthsSinceDeclaration` is **elapsed** whole months since the s. 9 declaration. -/
def ttDivisionPermittedAfterRejection (thirdPartyClaimRejected : Bool)
    (completedMonthsSinceDeclaration : Nat) (appealPresented appealDismissed : Bool) : Bool :=
  (!thirdPartyClaimRejected) ||
    (if appealPresented then appealDismissed
     else elapsedAtLeastUnits completedMonthsSinceDeclaration 2)

/-- s. 14: 1-month clock from Collector's s. 13 stay order to file a Civil Court suit
establishing ownership of the place. `completedMonthsSinceStay` / `extraDays` measure
**elapsed** time from the stay order. -/
def ttOwnershipDisputeSuitTimely (completedMonthsSinceStay extraDays : Nat) : Bool :=
  elapsedWithinUnits completedMonthsSinceStay extraDays 1

/-- s. 16: Exact Government acquisition price — material value plus `1/5` (`+20%`), i.e.,
`5 * acquisitionPrice = 6 * materialValue`. -/
def ttGovtAcquisitionPriceExact (materialValue acquisitionPrice : Nat) : Bool :=
  decide (5 * acquisitionPrice = 6 * materialValue)

def ttPenaltiesText : StatutoryText :=
  { act := "Treasure-trove Act, 1878 (VI of 1878)"
    citation := "Sections 20 and 21"
    pdfFile := ttPdf
    pdfPage := 7
    verbatim := "If the finder of any treasure fails to give the notice, or does not either make the deposit or give the security, required by section 4, or alters or attempts to alter such treasure so as to conceal its identity, the share of such treasure, or the money in lieu thereof to which he would otherwise be entitled, shall vest in Government, and he shall, on conviction before a Magistrate, be punished with imprisonment for a term which may extend to one year, or with fine, or with both. | If the owner of the place in which any treasure is found abets, within the meaning of the Pakistan Penal Code (XLV of 1860), any offence under section 20, the share of such treasure, or the money in lieu thereof to which he would otherwise be entitled, shall vest in Government, and he shall, on conviction before a Magistrate, be punished with imprisonment which may extend to six months, or with Fine, or with both." }

/-- ss. 20–21: Penal bands (both carry mandatory forfeiture of the offender's share to
Government, and unexpressed fine ceilings under PPC s. 63): finder concealment ≤ 12 months /
fine / both; abetting place-owner ≤ 6 months / fine / both. -/
def ttFinderConcealmentBand : SentenceBand :=
  { minMonths := 0, maxMonths := 12, minFineRs := 0, maxFineRs := none, mode := .eitherOrBoth }

def ttOwnerAbetmentBand : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := none, mode := .eitherOrBoth }

/-- **s. 4 strict-inequality threshold:** treasure worth at most Rs. 10 (including exactly
Rs. 10) never triggers the statutory notice or deposit obligation. -/
theorem tt_up_to_ten_rupees_exempt {val : Nat} (hle : val ≤ 10) (n d : Bool) :
    ttNoticeRequired val = false ∧ ttFinderDutySatisfied val n d = true := by
  have hfalse : ttNoticeRequired val = false := decide_eq_false (Nat.not_lt_of_ge hle)
  refine ⟨hfalse, ?_⟩
  unfold ttFinderDutySatisfied
  rw [hfalse]
  rfl

/-- **s. 12 exact `3/4 : 1/4` conservation:** for any treasure divisible into 4 equal units
(`total = 4 * k`), `(3 * k, k)` satisfies the exact statutory division and sums to `4 * k`. -/
theorem tt_default_split_four_unit (k : Nat) :
    ttDefaultSplitExact (4 * k) (3 * k) k = true := by
  unfold ttDefaultSplitExact
  have hsum : 3 * k + k = 4 * k := by
    have h4 : (3 + 1) * k = 3 * k + k := by
      rw [Statutes.z_add_mul, Nat.one_mul]
    exact h4.symm
  have hf : 4 * (3 * k) = 3 * (4 * k) := by
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
  exact z_and_intro
    (z_and_intro (decide_eq_true hsum) (decide_eq_true hf))
    (decide_eq_true rfl)

/-- **ss. 12 & 16 combined Government-acquisition split (`90%` finder / `30%` owner):** when
Government acquires treasure of material value `10 * k` at `12 * k` (`materialValue + 1/5`)
and deposits that sum to be divided under s. 12, the finder receives `9 * k` (`90%` of material
value) and the place-owner receives `3 * k` (`30%` of material value). -/
theorem tt_acquisition_and_division_90_30 (k : Nat) :
    ttGovtAcquisitionPriceExact (10 * k) (12 * k) = true ∧
    ttDefaultSplitExact (12 * k) (9 * k) (3 * k) = true := by
  refine ⟨?_, ?_⟩
  · unfold ttGovtAcquisitionPriceExact
    have heq : 5 * (12 * k) = 6 * (10 * k) := by
      rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
    exact decide_eq_true heq
  · have h12 : 12 * k = 4 * (3 * k) := by rw [← Statutes.z_mul_assoc]
    have h9 : 9 * k = 3 * (3 * k) := by rw [← Statutes.z_mul_assoc]
    rw [h12, h9]
    exact tt_default_split_four_unit (3 * k)

/-- **ss. 20 vs. 21 penalty asymmetry:** the finder's 12-month concealment ceiling is exactly
double the abetting owner's 6-month ceiling, so every lawful abetment sentence is also lawful
under the finder band. -/
theorem tt_owner_abetment_sentence_within_finder_band {m f : Nat}
    (h : sentenceLawful ttOwnerAbetmentBand m f = true) :
    sentenceLawful ttFinderConcealmentBand m f = true := by
  have hmle : m ≤ 6 := sentenceLawful_months_le_max h
  have h12 : m ≤ 12 := Nat.le_trans hmle (by decide +kernel : 6 ≤ 12)
  have hnz : (decide (0 < m) || decide (0 < f)) = true := z_and_left (z_and_left h)
  have hfine : (decide (f = 0) || fineWithin ttFinderConcealmentBand f) = true := z_and_right h
  have hterm : (decide (m = 0) || termWithin ttFinderConcealmentBand m) = true := by
    cases z_or_elim (z_and_right (z_and_left h)) with
    | inl hm0 => rw [hm0]; rfl
    | inr _ =>
      have ht : termWithin ttFinderConcealmentBand m = true :=
        z_and_intro (decide_eq_true (Nat.zero_le m)) (decide_eq_true h12)
      rw [ht]; exact z_or_true_right _
  exact z_and_intro (z_and_intro hnz hterm) hfine

/-- **s. 12 Second Proviso stay:** when a third-party claim was rejected under s. 9 and no
appeal was filed, division before 2 whole months have elapsed since the declaration is
barred. -/
theorem tt_division_barred_during_two_month_appeal_wait {elapsed : Nat} (hlt : elapsed < 2) :
    ttDivisionPermittedAfterRejection true elapsed false false = false := by
  show elapsedAtLeastUnits elapsed 2 = false
  exact decide_eq_false (Nat.not_le_of_gt hlt)

theorem tt_all_boundaries :
    ttNoticeRequired 11 = true ∧ ttNoticeRequired 10 = false ∧
    ttFinderDutySatisfied 10 false false = true ∧
    ttFinderDutySatisfied 11 true true = true ∧
    ttFinderDutySatisfied 11 true false = false ∧
    ttClaimantAppearanceBandLawful 4 0 = true ∧
    ttClaimantAppearanceBandLawful 6 0 = true ∧
    ttClaimantAppearanceBandLawful 3 29 = false ∧
    ttClaimantAppearanceBandLawful 6 1 = false ∧
    ttRightForfeitedForNonAppearance false = true ∧
    ttHiddenWithin100Years 100 0 = true ∧
    ttHiddenWithin100Years 99 364 = true ∧
    ttHiddenWithin100Years 100 1 = false ∧
    ttOwnerlessAppealTimely 2 0 = true ∧ ttOwnerlessAppealTimely 2 1 = false ∧
    ttDefaultSplitExact 400 300 100 = true ∧
    ttDefaultSplitExact 400 299 101 = false ∧
    ttDivisionPermittedAfterRejection true 2 false false = true ∧
    ttDivisionPermittedAfterRejection true 1 false false = false ∧
    ttDivisionPermittedAfterRejection true 5 true false = false ∧
    ttDivisionPermittedAfterRejection true 5 true true = true ∧
    ttOwnershipDisputeSuitTimely 1 0 = true ∧
    ttOwnershipDisputeSuitTimely 1 1 = false ∧
    ttGovtAcquisitionPriceExact 500 600 = true ∧
    ttGovtAcquisitionPriceExact 500 599 = false ∧
    sentenceLawful ttFinderConcealmentBand 12 0 = true ∧
    sentenceLawful ttFinderConcealmentBand 13 0 = false ∧
    sentenceLawful ttOwnerAbetmentBand 6 0 = true ∧
    sentenceLawful ttOwnerAbetmentBand 7 0 = false ∧
    ttSpecialPossessorNoticeRequired false = true ∧
    ttSpecialPossessorNoticeRequired true = false ∧
    ttPostDeclarationRouting 0 false false = .deliverAllToFinder ∧
    ttPostDeclarationRouting 1 false false = .divideThreeFourthsFinderOneFourthOwner ∧
    ttPostDeclarationRouting 1 false true = .dividePerAgreement ∧
    ttPostDeclarationRouting 1 true false = .stayForCivilCourtDispute ∧
    ttPostDeclarationRouting 2 false false = .stayForCivilCourtDispute := by
  decide +kernel

/-! ## 12. Mussalman Wakf Act, 1923 (XLII of 1923) -/

def mwDefinitionText : StatutoryText :=
  { act := "Mussalman Wakf Act, 1923 (XLII of 1923)"
    citation := "Sections 1(2), 2(a), and 2(e)"
    pdfFile := mwPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | (a) “benefit” does not include any benefit which a mutwalli is entitled to claim solely by reason of his being such mutwalli; | (e) “wakf” means the permanent dedication by a person professing the Muslim faith of any property for any purpose recognised by the Muslim law as religious, pious or charitable, but does not include any wakf, such as is described in section 3 of the Muslim Wakf Validating Act, 1913, under which any benefit is for the time being claimable for himself by the person by whom the wakf was created or by any of his family or descendants." }

/-- s. 2(a) & (e): Whether a dedication is a `"wakf"` within the Act — excludes a Validating
Act 1913 family wakf (`wakf-alal-aulad`) while any non-mutwalli benefit is currently claimable
by the wakif, his family, or his descendants. -/
def mwWithinActDefinition
    (isPermanentMuslimDedication isValidatingActFamilyWakf nonMutwalliFamilyBenefitClaimable : Bool) :
    Bool :=
  isPermanentMuslimDedication &&
    (!(isValidatingActFamilyWakf && nonMutwalliFamilyBenefitClaimable))

def mwInitialStatementText : StatutoryText :=
  { act := "Mussalman Wakf Act, 1923 (XLII of 1923)"
    citation := "Section 3(1)(c) and 3(3)"
    pdfFile := mwPdf
    pdfPage := 3
    verbatim := "(1) Within six months from the commencement of this Act every mutwalli shall furnish to the Court within the local limits of whose jurisdiction the property of the wakf of which he is the mutwalli is situated or to any one of two or more such Courts, a statement containing the following particulars, namely:- | (c) the gross amount of such income which has been collected during the five years preceding the date on which the statement is furnished, or of the period which has elapsed since the creation of the wakf, whichever period is shorter; | the statement referred to in sub-section (1) shall be furnished, in the case referred to in clause (a), within six months of the date on which the wakf is created or, if it has been created by a written document, of the date on which such document is executed, or, in the case referred to in clause (b), within six months of the date of the death of the person entitled to such benefit as aforesaid, or of the last survivor of any such persons, as the case may be." }

inductive MwInitialTrigger where
  | existingAtCommencement
  | createdAfterCommencement
  | executedByWrittenDeed
  | deathOfLastFamilyBeneficiary
  deriving DecidableEq, Repr

/-- s. 3(1) & (3): Uniform 6-month initial statement clock across all four statutory triggers
(Act commencement for existing wakfs; creation or deed execution for post-commencement wakfs;
death of last surviving family beneficiary for 1913 Validating Act family wakfs). -/
def mwInitialStatementMonths (_ : MwInitialTrigger) : Nat := 6

/-- s. 3(1) & (3): "within six months" initial statement clock, uniform across all four
statutory triggers. `completedMonthsSinceTrigger` / `extraDays` measure the **elapsed** time
from the trigger (anniversary-to-anniversary), not calendar month labels. -/
def mwInitialStatementTimely (completedMonthsSinceTrigger extraDays : Nat) : Bool :=
  elapsedWithinUnits completedMonthsSinceTrigger extraDays 6

/-- s. 3(1)(c): Historical income collection period to be reported — `min(5, elapsedYears)`. -/
def mwIncomeHistoryYears (elapsedYearsSinceCreation : Nat) : Nat :=
  min 5 elapsedYearsSinceCreation

def mwAnnualAccountsAndAuditText : StatutoryText :=
  { act := "Mussalman Wakf Act, 1923 (XLII of 1923)"
    citation := "Sections 5 and 6(a)–(b)"
    pdfFile := mwPdf
    pdfPage := 4
    verbatim := "Within three months after the thirty-first day of March next following the date on which the statement referred to in section 3 has been furnished, and thereafter within three months of the thirty-first day of March in every year, every mutwalli shall prepare and furnish to the Court to which such statement was furnished a full and true statement of accounts, | Provided that the Court may, if it is satisfied that there is sufficient cause for so doing, extend the time allowed for the furnishing of any statement of accounts under this section. | (a) in the case of a wakf the gross income of which during the year in question, after deduction of the land-revenue and cesses, if any, payable to the Government, exceeds two thousand rupees, by a person who is the holder of a certificate granted by the Federal Government under section 144 of the Companies Act, 1913 (VII of 1913), or is a member of any institution or association the members of which have been declared under that section to be entitled to act as auditors of companies throughout Pakistan; or (b) in the case of any other wakf, by any person authorised in this behalf by general or special order of the said Court." }

/-- s. 5 & Proviso: Accounts are furnished `"within three months after the thirty-first day of
March"` — strictly **after** 31 March (a filing on or before 31 March, before the accounting
year closes, is rejected) and no later than 30 June, i.e. the 91 days 1 April–30 June, plus any
Court-granted sufficient-cause extension (`extensionDays`). `march31Day` and `furnishDay` are
absolute day numbers. -/
def mwAnnualAccountsWindowDays : Nat := 91

def mwAnnualAccountsTimely (march31Day furnishDay extensionDays : Nat) : Bool :=
  decide (march31Day < furnishDay) &&
    decide (furnishDay ≤ march31Day + mwAnnualAccountsWindowDays + extensionDays)

/-- **s. 5 "after the thirty-first day of March":** a statement furnished on or before 31 March
is never timely, whatever extension is granted. -/
theorem mw_accounts_on_or_before_march31_rejected {m f ext : Nat} (hle : f ≤ m) :
    mwAnnualAccountsTimely m f ext = false := by
  unfold mwAnnualAccountsTimely
  rw [decide_eq_false (Nat.not_lt_of_ge hle)]
  rfl

/-- s. 6(a)–(b): Net gross income after deducting Government land-revenue and cesses, and the
strict `> Rs. 2,000` threshold requiring a certified Companies Act s. 144 auditor. -/
def mwNetGrossIncomeRs (grossIncomeRs govtLandRevenueAndCessesRs : Nat) : Nat :=
  grossIncomeRs - govtLandRevenueAndCessesRs

def mwRequiresCertifiedCompanyAuditor (grossIncomeRs govtLandRevenueAndCessesRs : Nat) : Bool :=
  decide (2000 < mwNetGrossIncomeRs grossIncomeRs govtLandRevenueAndCessesRs)

def mwPenaltiesText : StatutoryText :=
  { act := "Mussalman Wakf Act, 1923 (XLII of 1923)"
    citation := "Section 10"
    pdfFile := mwPdf
    pdfPage := 5
    verbatim := "shall, if he, without reasonable cause the burden of proving which shall be upon him, fails to furnish such statement or document, as the case may be, in due time, or furnishes a statement which he knows or has reason to believe to be false, misleading or untrue in any material particular, or, in the case of a statement of accounts, furnishes a statement which has not been audited in the manner required by section 6, be punishable with fine which may extend to five hundred rupees, or, in the case of a second or subsequent offence, with fine which may extend to two thousand rupees." }

def mwSavingsText : StatutoryText :=
  { act := "Mussalman Wakf Act, 1923 (XLII of 1923)"
    citation := "Section 12(b)(i)–(ii)"
    pdfFile := mwPdf
    pdfPage := 6
    verbatim := "(b) apply in the case of any wakf the property of which- (i) is being administered by the Treasurer of Charitable Endowments, the Administrator General or the official Trustee; or (ii) is being administered either by a receiver appointed by any Court of competent jurisdiction, or under a scheme for the administration of the wakf which has been settled or approved by any Court of competent jurisdiction or by any other authority acting under the provisions of any enactment." }

/-- s. 10: Fine-only penalty bands — Rs. 500 first offence, Rs. 2,000 second or subsequent
offence (burden of proving reasonable cause rests on the accused). -/
def mwFirstOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 500, mode := .fineOnly }

def mwSubsequentOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 2000, mode := .fineOnly }

/-- s. 12(b): Wakfs exempt from the Act when administered by the Treasurer of Charitable
Endowments, Administrator General, Official Trustee, Court receiver, or approved statutory/
Court scheme. -/
def mwExemptBySaving
    (adminByTreasurerOrOfficialTrusteeOrAdminGen adminByReceiverOrApprovedScheme : Bool) : Bool :=
  adminByTreasurerOrOfficialTrusteeOrAdminGen || adminByReceiverOrApprovedScheme

/-- **s. 3(1)(c) 5-year income-history cap:** reported income history never exceeds 5 years
and never exceeds the wakf's actual age. -/
theorem mw_income_history_bounds (elapsed : Nat) :
    mwIncomeHistoryYears elapsed ≤ 5 ∧ mwIncomeHistoryYears elapsed ≤ elapsed :=
  ⟨Statutes.z_min_le_left 5 elapsed, Statutes.z_min_le_right 5 elapsed⟩

/-- **s. 6(a) strict audit threshold:** whenever `grossIncome ≤ 2000 + landRevenueAndCesses`,
net gross income does not exceed Rs. 2,000 and a Court-authorised auditor suffices under
s. 6(b). -/
theorem mw_audit_threshold_not_triggered {gross rev : Nat} (hle : gross ≤ 2000 + rev) :
    mwRequiresCertifiedCompanyAuditor gross rev = false := by
  have hsub : gross - rev ≤ 2000 := by
    by_cases hgr : rev ≤ gross
    · have hadd : gross - rev + rev = gross := Statutes.z_sub_add_cancel hgr
      have hle' : gross - rev + rev ≤ 2000 + rev := by rw [hadd]; exact hle
      exact Statutes.z_le_of_add_le_add_right hle'
    · have hlt : gross ≤ rev := Nat.le_of_lt (Nat.lt_of_not_ge hgr)
      rw [z_sub_eq_zero_of_le hlt]
      exact Nat.zero_le 2000
  exact decide_eq_false (Nat.not_lt_of_ge hsub)

/-- **s. 10 quadruple repeat escalation:** any lawful first-offence fine (`≤ Rs. 500`) is
strictly lawful under the subsequent-offence ceiling (`Rs. 2,000 = 4 * 500`). -/
theorem mw_first_fine_lawful_under_subsequent {f : Nat}
    (h : sentenceLawful mwFirstOffenceBand 0 f = true) :
    sentenceLawful mwSubsequentOffenceBand 0 f = true := by
  have hfpos : 0 < f := of_decide_eq_true (z_and_right (z_and_left h))
  have hfle : f ≤ 500 := of_decide_eq_true (z_and_right (z_and_right h))
  exact z_and_intro (z_and_intro rfl (decide_eq_true hfpos))
    (z_and_intro (decide_eq_true (Nat.zero_le f))
      (decide_eq_true (Nat.le_trans hfle (by decide +kernel : 500 ≤ 2000))))

/-- **s. 2(a) mutwalli-salary clarification:** a Validating Act 1913 family wakf under which
no non-mutwalli family benefit remains claimable (even if a family member receives mutwalli
remuneration solely as mutwalli) IS governed by the Mussalman Wakf Act, 1923. -/
theorem mw_family_wakf_without_nonmutwalli_benefit_covered :
    mwWithinActDefinition true true false = true := rfl

/-- **Cross-statute Treasurer saving (Act VI of 1890 vs. Act XLII of 1923 s. 12(b)(i)):**
any wakf administered by the Treasurer of Charitable Endowments is exempt from Mussalman Wakf
Act, 1923 reporting regardless of whether a Court receiver or scheme is also in place. -/
theorem mw_treasurer_administered_wakf_exempt (receiverOrScheme : Bool) :
    mwExemptBySaving true receiverOrScheme = true := rfl

theorem mw_all_boundaries :
    mwWithinActDefinition true false false = true ∧
    mwWithinActDefinition true true true = false ∧
    mwWithinActDefinition true true false = true ∧
    mwInitialStatementTimely 6 0 = true ∧ mwInitialStatementTimely 6 1 = false ∧
    mwInitialStatementTimely 5 30 = true ∧
    mwIncomeHistoryYears 2 = 2 ∧ mwIncomeHistoryYears 12 = 5 ∧
    mwAnnualAccountsTimely 1000 1001 0 = true ∧
    mwAnnualAccountsTimely 1000 1091 0 = true ∧
    mwAnnualAccountsTimely 1000 1092 0 = false ∧
    mwAnnualAccountsTimely 1000 1000 0 = false ∧
    mwAnnualAccountsTimely 1000 990 30 = false ∧
    mwAnnualAccountsTimely 1000 1121 30 = true ∧
    mwRequiresCertifiedCompanyAuditor 2500 500 = false ∧
    mwRequiresCertifiedCompanyAuditor 2501 500 = true ∧
    sentenceLawful mwFirstOffenceBand 0 500 = true ∧
    sentenceLawful mwFirstOffenceBand 0 501 = false ∧
    sentenceLawful mwSubsequentOffenceBand 0 2000 = true ∧
    sentenceLawful mwSubsequentOffenceBand 0 2001 = false ∧
    mwExemptBySaving true false = true ∧
    mwExemptBySaving false true = true ∧
    mwExemptBySaving false false = false := by
  decide +kernel

end Statutes.LandCommoditiesAndPublicAdministration
