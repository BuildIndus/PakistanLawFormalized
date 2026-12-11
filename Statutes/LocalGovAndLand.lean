import Statutes.Source

/-! # Local Government, Cantonments, Land-Revenue, Easements, Trusts, Canal & Forest Statutes

Formalization of exact statutory governance rules, board/council compositions and quorums,
candidate/officer terms, prescriptive acquisition and extinction periods (`20`/`60` years),
land-revenue assessment/detention/sale/appeal/review/revision clocks, trust investment/interest
rules, canal compensation/notice/offence ceilings, and forest settlement/offence/compounding
rules across **seven foundational federal and West Pakistan local-government, land, trust,
easement, canal, and forest statutes**, verified verbatim against the official primary-source
PDFs in `src-data/pdfs/`:

1. **Cantonments Act, 1924 (Act No. II of 1924)** (as amended up to Act XLVII of 2023) —
   Class I / II / III civil-population thresholds (`≥ 100,000`, `50,000–99,999`, `< 50,000`
   under s. 13(1)), Board compositions (`25`, `15`, `2e + 1` for `2 ≤ e ≤ 5`, and `3`-member
   s. 14 varied Board, proving the exact one-seat official majority `official = elected + 1`
   across all three ordinary classes prior to s. 13A(4) reserved seats), candidate age `≥ 25`,
   `6`-month cooling-off after resigning/retiring from Government service (current employees
   barred outright), adjudged willful-default bar (utility arrears alone do not disqualify), `≥ 2`-year sentence / `5`-year
   release bar, `3`-consecutive-meeting absence bar (with force-majeure proviso), `5`-year
   disqualification, `4`-year member term (`s. 19I(1)`) vs. untouched `5`-year Vice-President
   ceiling (`s. 21(1)`, effectively capped at `≤ 4`), `60`-day Vice-President vacancy clock,
   `2/3` elected-member Vice-President no-confidence removal, `3`-member Caretaker Board,
   `1/4` special-meeting requisition, `≥ 7`-day tax-meeting notice, `s. 39` quorum (`max 5 ⌈n/2⌉`
   vs. `2` for s. 13A(3)/s. 14 Boards — proving the 1979 statutory collision on Class III Boards!
   — plus adjourned-meeting no-quorum rule), President's casting vote (`s. 43(2)`), `1`-month
   President override suspension, tax-proposal objection (`30` days), assessment-list notice
   (`≥ 1` month), Assessment Committee (`≥ 3`), `3`-year new list, `60`-day vacancy remission
   (`15`-day backdating cap, `15`-day re-occupation notice), `30`-day tax appeal (excluding
   copy time, condonable for sufficient cause, mandatory full disputed-amount pre-deposit),
   `3`-month appellate review, `1%`/month surcharges, `30 + 30`-day bill-to-demand-to-warrant
   ladder (`Rs. 200` notice fee; after due-process SBP attachment, a default `> Rs. 100,000` is made
   good from the account or the account stays seized), building-sanction
   clocks (`30`-day MEO report, two-stage one calendar month `+ 15` days (`43`–`46` days) deemed
   unconditional sanction,
   `1`-year lapse, `≤ 2` completion extensions, `Rs. 50,000` illegal-erection fine), `6`-month
   prosecution bar (`s. 271`), `s. 273` **`2`-month prior written notice** (except urgent
   injunction-only suits) and **`6`-month suit limitation** on the face of s. 273(3) (except
   immovable-property recovery / title declaration; `8` months once Limitation Act s. 15(2)
   excludes the notice period), Schedule V executive-order appeals (`30` days except `21` days under
   s. 206, with Limitation Act, 1908 computation under s. 274(3)), and `30`-day revision (`s. 277`).
2. **Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)** (as amended
   up to Act XXXV of 2016, Act VIII of 2023, and Act XVIII of 2024; **ICT only**) — `125` Union
   Councils (`s. 6(1)`), `9` wards per UC (`s. 7(2)`), UC composition (`9` general + `4` reserved
   = `13` electoral-college seats electing Chairman & Vice-Chairman from among themselves under
   ss. 11 & 15), Metropolitan Corporation (Mayor + `3` Deputy Mayors + all UC Chairmen + reserved
   floors: women `≥ 33%`, peasants/workers `≥ 5%`, non-Muslims `≥ 5%`, youth `≥ 5%`, technocrats
   `≥ 2%` = `50%` aggregate floor, computed here on a UC-Chairmen base as a modeling choice since
   s. 12(2) leaves the computation to Government notification), voter age `≥ 18`, general candidate age `≥ 25`, youth
   candidate `< 25` (`21`-year floor omitted by Act XXXV of 2016), peasant `< 5` acres / `5`
   years, technocrat `≥ 16` years education + `≥ 5` years experience, `4`-year disqualification,
   `5`-year term, `≤ 30`-day first meeting, `≤ 6`-month post-expiry Administrator, `45`-day
   office/reserved vacancy clock, `2/3` total-membership no-confidence against Mayor/Deputy Mayor
   with two `1`-year cooling bars (`s. 34`), `120`-day Election Tribunal disposal, `30`-day IHC
   appeal / `90`-day IHC disposal (`s. 45`), `3`-month meeting bye-laws, monthly meeting, **no
   statutory numeric quorum** (`s. 83(3)` leaves quorum to rules/bye-laws) and **no statutory
   numeric general municipal appeal clock** (`s. 116`), `≤ 8%` outgoing/unapproved budget cap
   per demand for grant or appropriation (`30`-day pro-rata window), `≤ 15`-day tax exemption,
   `9`-member Local Government Commission
   (`5`-year tenure; `≤ 90`-day inquiry suspension), `4`–`6`-member Local Government Board,
   `15`-day RTI clock, `1`-year post-office employment bar, `7`-member Conciliation (Musalihat)
   Council (`≥ 1` woman, `5`-year term, `30`-day casual vacancy), `3`-member Arbitration Council,
   election offences (`ss. 46, 50–58`), three-tier Fifth-Schedule municipal court offences
   (`7 yrs / Rs. 500,000 + Rs. 50,000/day`; `3 yrs / Rs. 100,000 + Rs. 10,000/day`;
   `6 mos / Rs. 25,000 + Rs. 500/day`), `10`-day ticket deposit/contest clock (`3`-month repeat
   window), and `10%–25%` default court surcharge.
3. **West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)** (**West
   Pakistan except Tribal Areas**; note the official PDF p. 10 omits the Roman numeral `XVII`
   and prints `"LAND-REVENEU"`) — `≥ 7`-day dwelling-entry notice (`s. 30`), `Rs. 50` summons
   fine, `≤ 5%` Village Officers' cess, `3`-month mutation report (`1`-week Patwari UC copy,
   `Rs. 25` fine), `6`-year waste/barren land exemption, `≤ 1/4` net-assets assessment ceiling,
   `+1/4` circle / `+1/2` estate re-assessment caps, `30`-day reconsideration, `25`-year
   assessment duration (`10–25` years canal-irrigated), `90`-day refusal by `> 1/2` liability
   (`50%–75%` net-income allowance), `s. 82` arrest and detention (`15 + 30`-day notice ladder,
   `≤ 10`-day personal restraint with `> 24`-hour AC-II report, **`≤ 1`-month Collector Civil
   Jail confinement**, categorical exemptions for females/minors/lunatics/idiots, mandatory
   release on payment/security), `15`-year transfer / `5`-year attachment / `10`-year annulment
   (`> 1`-year arrear) ceilings, revenue sales (only after `30` full days from posting the proclamation / `10` days for animals,
   `25%` auction deposit, `30`-day full payment / `7` days movable, `30`-day set-aside &
   defaulter redemption, confirmation **after `30` days**), `30`-day boundary repair (`Rs. 50`/mark),
   `30`-day partition-mode appeal, `12`-year fraudulent distribution revision, `3`-year partition
   possession delivery, **`s. 162` appeal clocks (`30` Collector / `60` Commissioner / `90` Board
   of Revenue on point of law)**, **`s. 163` `90`-day review** (condonable, barred if appeal
   preferred), **`s. 164` `90`-day revision** (suo motu at any time), and **`s. 167` express
   Limitation Act, 1908 computation overlay**.
4. **Easements Act, 1882 (Act No. V of 1882)** (extended to the whole of Pakistan; local extent
   clause omitted by A.O. 1949) — **`s. 15` prescriptive acquisition (`20` years ordinary vs.
   `60` years against Government**, exact three categories distinguishing light/air and support
   from right of way / other easements requiring open enjoyment as of right, **`2`-year
   ending-before-suit window**, Explanation I contractual bar, **Explanation II `1`-year
   acquiesced-interruption rule**, Explanation III contractual suspension), `s. 16` reversioner
   exclusion (life interest or term `> 3` years, resisted within `≤ 3` years of determination),
   `s. 17` four non-prescriptible rights, **`s. 47` `20`-year non-enjoyment extinction** (with
   registration reset for discontinuous easements and three exceptions), `s. 51` strict `< 20`-year
   revival after destruction, and `ss. 60, 62(h)` license irrevocability & `20`-year non-use
   deemed revocation.
5. **Trusts Act, 1882 (Act No. II of 1882)** (whole of Pakistan, **except repealed to the extent
   of ICT by Act XXV of 2020, s. 111**) — `s. 20(e)` first-mortgage security margins (non-leasehold
   land value exceeds mortgage by `1/3`, buildings by `1/2`), `s. 20` proviso life-tenant written
   consent for clauses `(d)`–`(f)`, `s. 20A(1)` redeemable-stock premium bars (`15`-year
   redemption floor and `115%` par price cap for clauses `(c)` & `(d)`), `s. 21` `≤ Rs. 3,000`
   Government Savings Bank deposit, **`s. 23` breach-of-trust interest (`6%` simple for `(b)`–`(d)`,
   `6%` compound with half-yearly rests for `(e)` and at beneficiary's option vs. net profits for
   `(f)`, with beneficiary fraud/concurrence/acquiescence defences)**, `s. 34` Court summary opinion
   & good-faith duty discharge, `s. 36` `≤ 21`-year trustee lease ceiling, `s. 48` co-trustee
   unanimity, `s. 60` improper persons & `≥ 2` trustees for money custody, and `ss. 71–73` six
   exclusive discharge modes, Court replacement guard, and `6`-month continuous absence from
   Pakistan.
6. **Canal and Drainage Act, 1873 (Act No. VIII of 1873)** (local extent text: Punjab; amended
   for ICT, applied to NWFP/PATA, repealed in Balochistan) — `s. 5` `≥ 3`-month public water
   notification, `s. 8(g)` `5`-year lookback & `12×` annual net-profit valuation fallback,
   `ss. 9 & 62` `1`-year compensation claim limitations (condonable by Collector), `s. 13`
   `3`-month due date & `6%` simple interest, `s. 14` proviso `≥ 7`-day dwelling-house entry
   notice, `s. 17` `≥ 5`-owner crossing petition, `s. 19` fortnight (`14`-day) joint water-course
   notice, `s. 20` `≥ 14`-day intervening water-course show-cause notice, `s. 24` `30`-day
   water-course objection clock, `s. 29` `1`-year completion, `6%` arrears interest, and `3`-year
   continuous disuse forfeiture, `s. 53` `≥ 15`-day seized-vessel sale notice, `s. 54` `2`-month
   unclaimed goods wait + `≥ 30`-day sale notice, `s. 59` dual drainage-rate ceiling (`6%` first
   cost + net maintenance / agricultural land-revenue increase), and **`s. 70` canal-offence
   ceiling (`≤ Rs. 50` fine, `≤ 1` month imprisonment, or both)**.
7. **Forest Act, 1927 (Act No. XVI of 1927)** (territorial extent: Sindh, Punjab, and NWFP
   except the District of Hazara; extendable by Provincial Government notification) — `s. 4(3)`
   Forest Settlement-officer panel (`1–3` officers, at most `1` forest-officer), **`s. 6(c)`
   reserved-forest claim clock (`≥ 3` months)**, **`s. 17` appeal clock (`≤ 3` months** to
   Revenue officer `≥` Collector or `3`-member Forest Court deciding by majority), `s. 22`
   `5`-year revision, `s. 30(b)` `≤ 30`-year protected-forest closure, `s. 37(2)` `3–12`-year
   owner compulsory-acquisition window, `s. 38(1)` `≥ 2/3` joint-owner protection request,
   **offence ceilings** (`ss. 26(1), 33(1), 42(1), 51(2), 62`: `≤ 6` months / `≤ Rs. 500` / both;
   `s. 42(2)` aggravated transit **double** `≤ 12` months / `≤ Rs. 1,000` / both; `s. 63` mark
   counterfeiting `≤ 2` years / unlimited fine / both; `s. 77` residual `≤ 1` month / `≤ Rs. 500`;
   `s. 79(2)` failure to assist `≤ 1` month / `≤ Rs. 200`), `s. 64(1),(3)` warrantless arrest
   threshold (`≥ 1` month, excluding Chapter IV acts not under s. 30(c)), `s. 67` summary trial
   ceiling (`≤ 6` months / `≤ Rs. 500`), **`s. 68(1),(3)` compounding** (excludes ss. 62 & 63,
   Ranger+ with salary `≥ Rs. 100`, compensation **`≤ Rs. 50`**), drift-timber clocks (`s. 46`
   `≥ 2`-month notice; `s. 47(3)` `3`-month suit), seizure clocks (`s. 57` `≥ 1`-month wait when
   offender unknown; `s. 59` `1`-month appeal; `s. 83(3)` `2`-month lien surplus claim), and
   `s. 71` cattle-trespass fine ceilings (`Rs. 10` / `Rs. 2` / `Rs. 1` / `8 annas`).

## Key primary-source findings & anomalies verified directly in the official PDFs
* **Cantonments Act, 1924:** (a) Pakistan Ordinance XLIV of 1979 raised Class I / II / III
  population thresholds to `100,000` and `50,000` and fixed exact Board seats (`25`, `15`,
  `2e + 1`) preserving an exact `1`-seat official majority across all three classes. (b) Raising
  Class III elected seats from `1` to `2`–`5` in 1979 created a direct statutory overlap between
  `s. 39(1)` (quorum `max 5 ⌈n/2⌉` whenever a Board has `> 1` elected member) and `s. 39(1A)`
  (quorum `2` for a Board constituted under `s. 13A(3)`). (c) Act XLVII of 2023 enacted a
  `4`-year member term (`s. 19I(1)`) while leaving `s. 21(1)` at `"five years or the residue of
  his term of office as a member, whichever is less"`. (d) In Schedule V (p. 136), verified in
  both `-raw` and `-layout` modes, the sole `21`-day appeal period attaches to **s. 206**
  (slaughter-house prohibition), while **s. 238** (disorderly-person expulsion) is `30` days.
* **ICT Local Government Act, 2015:** (a) Act VIII of 2023 fixed `125` Union Councils; Act XVIII
  of 2024 fixed `9` wards per UC and restructured UC seats into `9` general + `4` reserved = `13`
  members who then elect Chairman and Vice-Chairman from among themselves (`ss. 11 & 15`).
  (b) Act XXXV of 2016 omitted the `21`-year age floor from `"youth"` (`s. 2(1)(eee)`), leaving
  youth candidates at voter age (`≥ 18`) and `< 25`, while all other candidates require `≥ 25`
  (`s. 25(1)(b)`). (c) The Act contains **no statutory numeric quorum** and **no statutory numeric
  general municipal appeal clock** (`s. 116`). (d) `s. 108(4)` mis-cites `"section 103"` for
  `s. 105(2)(c)`, and Seventh Schedule (p. 63) is a blank page in the official PDF. The Fifth
  Schedule does print all three Parts: Part-I and Part-II (p. 57) and **Part-III** (p. 58,
  offences 22–28, beginning with preparation/sale of food or drink by an apparently infectious
  person), matching the three tiers of `s. 105(2)(a)–(c)`.
* **West Pakistan Land-Revenue Act, 1967:** The PDF heading on p. 10 prints `"THE WEST PAKISTAN
  LAND-REVENEU ACT, 1967. WEST PAKISTAN ACT NO. OF 1967."` (omitting `XVII`). `s. 167` expressly
  applies the Limitation Act, 1908 to all Chapter XIII appeals, reviews, and revisions.
* **Trusts Act, 1882:** Footnote 1 on p. 6 confirms repeal to the extent of ICT by Act XXV of
  2020, s. 111 (where the ICT Trust Act, 2020 governs instead).
* **Canal and Drainage Act, 1873 & Forest Act, 1927:** Both retain exact colonial-era rupee/anna
  ceilings in the federal code (`Rs. 50` in Canal s. 70 & Forest s. 68(3); `8 annas` in Forest
  s. 71; verbatim PDF typos `"Panalty."` in Canal p. 26 and `"shall require"` in Forest p. 18).

Every formalized rule sits immediately beneath its verbatim `StatutoryText`. Every public
theorem is kernel-checked with **zero axioms**. -/

namespace Statutes.LocalGovAndLand

private def cantonmentsPdf : String :=
  "pdfs/administratorab18a09560ff06aef68eb7ef0621c1c7-cb4e27757bd0.pdf"

private def ictLgPdf : String :=
  "pdfs/administrator2cd0fb199558bc5fb239d66d51d21e27-cfcb2b8ead4e.pdf"

private def landRevenuePdf : String :=
  "pdfs/administratore28b1b7332386915d9316d75e71dec83-6f26187940b9.pdf"

private def easementsPdf : String :=
  "pdfs/administrator60670d614d75e2e43264070cfeefe0cb-59764f6e368d.pdf"

private def trustsPdf : String :=
  "pdfs/administrator097759e0f2a16527881669c6e1435919-9931de1a1df7.pdf"

private def canalPdf : String :=
  "pdfs/administrator309817cb2e46d8b593c66ad748a27bc7-6c14878ae666.pdf"

private def forestPdf : String :=
  "pdfs/administrator2f7f6b8cfdf87e1119c78768ad083e0c-f9f08dc5fd8f.pdf"

private def limitationActPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ### Private zero-axiom Boolean / `Nat` helpers -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha; subst hb; rfl

private theorem z_and_false_left {a : Bool} (b : Bool) (h : a = false) : (a && b) = false := by
  subst h; rfl

private theorem z_and_false_right (a : Bool) {b : Bool} (h : b = false) : (a && b) = false := by
  subst h; cases a <;> rfl

private theorem z_or_inl {a : Bool} (b : Bool) (h : a = true) : (a || b) = true := by
  subst h; rfl

private theorem z_or_inr (a : Bool) {b : Bool} (h : b = true) : (a || b) = true := by
  subst h; cases a <;> rfl

private theorem z_or_false {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by
  subst ha; subst hb; rfl

private theorem z_not_true : (!true) = false := rfl

private theorem z_not_false : (!false) = true := rfl

private theorem z_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]; exact ih

/-! ### Generic statutory timing, fraction, voting, and penalty-band combinators -/

/-- An action at `actionTime` is timely within `limit` units after `triggerTime`:
chronologically `triggerTime ≤ actionTime` and `actionTime - triggerTime ≤ limit`. -/
def timelyAfter (triggerTime actionTime limit : Nat) : Bool :=
  decide (triggerTime ≤ actionTime) && decide (actionTime - triggerTime ≤ limit)

/-- **Soundness of `timelyAfter`:** exact chronological lower bound and ceiling. -/
theorem timelyAfter_sound {t a l : Nat} (h : timelyAfter t a l = true) :
    t ≤ a ∧ a - t ≤ l :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- **Premature acts are never timely:** an act before its trigger fails regardless of `limit`. -/
theorem timelyAfter_premature {t a : Nat} (l : Nat) (h : a < t) : timelyAfter t a l = false :=
  z_and_false_left _ (decide_eq_false (Nat.not_le_of_gt h))

/-- **Boundary completeness:** acting on the exact last permitted unit `t + l` is timely. -/
theorem timelyAfter_exact_boundary (t l : Nat) : timelyAfter t (t + l) l = true := by
  have h1 : t ≤ t + l := Nat.le_add_right t l
  have h2 : t + l - t ≤ l := by
    rw [Nat.add_comm t l, z_add_sub_cancel]
    exact Nat.le_refl l
  exact z_and_intro (decide_eq_true h1) (decide_eq_true h2)

/-- **One unit past deadline fails:** acting at `t + l + 1` exceeds the limit `l`. -/
theorem timelyAfter_past_boundary (t l : Nat) : timelyAfter t (t + l + 1) l = false := by
  have hsub : t + l + 1 - t = l + 1 := by
    have heq : t + l + 1 = (l + 1) + t := by
      rw [Nat.add_comm (l + 1) t, Nat.add_assoc]
    rw [heq, z_add_sub_cancel]
  have hnot : ¬ (t + l + 1 - t ≤ l) := by
    rw [hsub]
    exact Nat.not_succ_le_self l
  exact z_and_false_right _ (decide_eq_false hnot)

/-- Mandatory minimum wait (lead-time / notice / cooling-off): `actionTime` may not occur
until at least `minWait` units after `triggerTime` (`triggerTime + minWait ≤ actionTime`). -/
def afterWait (triggerTime actionTime minWait : Nat) : Bool :=
  decide (triggerTime + minWait ≤ actionTime)

/-- **Soundness of `afterWait`.** -/
theorem afterWait_sound {t a w : Nat} (h : afterWait t a w = true) : t + w ≤ a :=
  of_decide_eq_true h

/-- **Premature action fails a waiting period.** -/
theorem afterWait_premature {t a w : Nat} (h : a < t + w) : afterWait t a w = false :=
  decide_eq_false (Nat.not_le_of_gt h)

/-- Cross-multiplied fraction floor `count / total ≥ num / den` with explicit `den > 0`
and `total > 0` guards (preventing vacuous satisfaction on empty bodies). -/
def atLeastFraction (num den count total : Nat) : Bool :=
  decide (0 < den) && (decide (0 < total) && decide (num * total ≤ den * count))

/-- **Soundness of `atLeastFraction`.** -/
theorem atLeastFraction_sound {num den count total : Nat}
    (h : atLeastFraction num den count total = true) :
    0 < den ∧ 0 < total ∧ num * total ≤ den * count :=
  ⟨of_decide_eq_true (z_and_left h),
   of_decide_eq_true (z_and_left (z_and_right h)),
   of_decide_eq_true (z_and_right (z_and_right h))⟩

/-- **Zero-denominator guard** on `atLeastFraction`. -/
theorem atLeastFraction_zero_den (num count total : Nat) :
    atLeastFraction num 0 count total = false :=
  z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0))

/-- **Zero-total guard** on `atLeastFraction`: an empty body never meets a positive quota. -/
theorem atLeastFraction_zero_total (num den count : Nat) :
    atLeastFraction num den count 0 = false :=
  z_and_false_right _ (z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0)))

/-- **Monotonicity in `count`.** -/
theorem atLeastFraction_mono {num den c₁ c₂ total : Nat} (hle : c₁ ≤ c₂)
    (h : atLeastFraction num den c₁ total = true) :
    atLeastFraction num den c₂ total = true :=
  z_and_intro (z_and_left h)
    (z_and_intro (z_and_left (z_and_right h))
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right (z_and_right h)))
        (Nat.mul_le_mul_left den hle))))

/-- Cross-multiplied strict fraction `part / whole > num / den` with `den > 0` and `whole > 0`. -/
def moreThanFraction (num den part whole : Nat) : Bool :=
  decide (0 < den) && (decide (0 < whole) && decide (num * whole < den * part))

/-- **Zero-whole guard** on `moreThanFraction`. -/
theorem moreThanFraction_zero_whole (num den part : Nat) :
    moreThanFraction num den part 0 = false :=
  z_and_false_right _ (z_and_false_left _ (decide_eq_false (Nat.lt_irrefl 0)))

/-- Cross-multiplied fraction ceiling `value / base ≤ num / den` with `den > 0`. -/
def atMostFraction (num den value base : Nat) : Bool :=
  decide (0 < den) && decide (den * value ≤ num * base)

/-- **Soundness of `atMostFraction`.** -/
theorem atMostFraction_sound {num den value base : Nat}
    (h : atMostFraction num den value base = true) :
    0 < den ∧ den * value ≤ num * base :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- Inclusive range check `lo ≤ x ≤ hi`. -/
def inRange (lo hi x : Nat) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

/-- **Soundness of `inRange`.** -/
theorem inRange_sound {lo hi x : Nat} (h : inRange lo hi x = true) : lo ≤ x ∧ x ≤ hi :=
  ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩

/-- Decision by majority of votes present and voting, with a presiding officer's second or
casting vote on an equality of votes. -/
def majorityWithCastingVote (votesFor votesAgainst : Nat) (castingVoteFor : Bool) : Bool :=
  decide (votesAgainst < votesFor) || (decide (votesFor = votesAgainst) && castingVoteFor)

/-- **Tie-breaker theorem:** on any `k`–`k` split, the presiding officer's casting vote alone
determines the outcome. -/
theorem majorityWithCastingVote_tie (k : Nat) (casting : Bool) :
    majorityWithCastingVote k k casting = casting := by
  have h1 : decide (k < k) = false := decide_eq_false (Nat.lt_irrefl k)
  have h2 : decide (k = k) = true := decide_eq_true rfl
  show (decide (k < k) || (decide (k = k) && casting)) = casting
  rw [h1, h2]
  cases casting <;> rfl

/-- Disjunctive penalty band: imprisonment up to `maxMonths`, OR fine up to `maxFineRs`,
OR both (some positive punishment required; neither ceiling may be exceeded). -/
structure OrBothBand where
  maxMonths : Nat
  maxFineRs : Nat
  deriving DecidableEq, Repr

/-- Whether `(months, fineRs)` is within an `OrBothBand`. -/
def OrBothBand.admits (b : OrBothBand) (months fineRs : Nat) : Bool :=
  (decide (0 < months) || decide (0 < fineRs)) &&
    (decide (months ≤ b.maxMonths) && decide (fineRs ≤ b.maxFineRs))

/-- **Ceiling soundness** for `OrBothBand.admits`. -/
theorem OrBothBand.admits_ceilings {b : OrBothBand} {months fineRs : Nat}
    (h : b.admits months fineRs = true) : months ≤ b.maxMonths ∧ fineRs ≤ b.maxFineRs :=
  ⟨of_decide_eq_true (z_and_left (z_and_right h)),
   of_decide_eq_true (z_and_right (z_and_right h))⟩

/-- **Zero sentence rejected:** `(0, 0)` is never an admissible punishment. -/
theorem OrBothBand.nil_rejected (b : OrBothBand) : b.admits 0 0 = false :=
  z_and_false_left _ (z_or_false (decide_eq_false (Nat.lt_irrefl 0))
    (decide_eq_false (Nat.lt_irrefl 0)))

/-- **Fine-only alternative:** a positive fine within the ceiling is valid with zero imprisonment. -/
theorem OrBothBand.fine_only (b : OrBothBand) {fineRs : Nat} (hpos : 0 < fineRs)
    (hle : fineRs ≤ b.maxFineRs) : b.admits 0 fineRs = true :=
  z_and_intro (z_or_inr _ (decide_eq_true hpos))
    (z_and_intro (decide_eq_true (Nat.zero_le b.maxMonths)) (decide_eq_true hle))

/-- **Band dominance:** any sentence admissible under a tighter band is admissible under a
wider band. -/
theorem OrBothBand.widen {b₁ b₂ : OrBothBand} {m f : Nat}
    (hm : b₁.maxMonths ≤ b₂.maxMonths) (hf : b₁.maxFineRs ≤ b₂.maxFineRs)
    (h : b₁.admits m f = true) : b₂.admits m f = true :=
  z_and_intro (z_and_left h)
    (z_and_intro
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_left (z_and_right h))) hm))
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right (z_and_right h))) hf)))

/-- Timely appeal/application computation incorporating Limitation Act, 1908 exclusions
(e.g., s. 12(2) copying time and s. 4 court-closure extension recorded as `excludedDays`). -/
def timelyWithLimitationAct (orderDay filingDay excludedDays limitDays : Nat) : Bool :=
  decide (orderDay ≤ filingDay) && decide (filingDay - orderDay - excludedDays ≤ limitDays)

/-- **Limitation Act overlay never shortens a statutory deadline:** any appeal timely on its
raw statutory clock remains timely for any non-negative `excludedDays`. -/
theorem timelyWithLimitationAct_extends {o f l : Nat} (e : Nat)
    (h : timelyAfter o f l = true) : timelyWithLimitationAct o f e l = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (Nat.sub_le (f - o) e) (of_decide_eq_true (z_and_right h))))

/-! ## 0. Territorial extent, commencement, and statutory scope of the seven Acts

The seven statutes formalized here do **not** share a single uniform territorial extent across
Pakistan:
* The **Cantonments Act, 1924** and **Easements Act, 1882** extend to the whole of Pakistan.
* The **ICT Local Government Act, 2015** extends only to the Islamabad Capital Territory.
* The **West Pakistan Land-Revenue Act, 1967** extends to the former Province of West Pakistan
  except the Tribal Areas.
* The **Trusts Act, 1882** extends to the whole of Pakistan **except** that it is repealed to the
  extent of the Islamabad Capital Territory by the ICT Trust Act, 2020 (Act XXV of 2020), s. 111.
* The **Canal and Drainage Act, 1873** carries the statutory text `"It extends to the Punjab"`
  (with statutory footnotes recording amendments for ICT, extensions to NWFP/PATA, and repeal in
  Balochistan by Balochistan Ordinance XX of 1980, s. 73).
* The **Forest Act, 1927** extends by s. 1(2) to Sindh, Punjab, and NWFP (except the District of
  Hazara), with power for a Provincial Government to extend it by notification under s. 1(3). -/

def cantonmentsExtentText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 1(1)-(3)"
    pdfFile := cantonmentsPdf
    pdfPage := 18
    verbatim := "1. Short title, extent and commencement. (1) This Act may be called the Cantonments Act, 1924. | (2) It extends to the whole of Pakistan. | (3) The Federal Government may, by notification in the official Gazette, direct that this Act, or any provisions thereof which it may specify, shall come into force on such date as it may appoint in this behalf." }

def ictLgExtentText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 1(1)-(3)"
    pdfFile := ictLgPdf
    pdfPage := 7
    verbatim := "1. Short title, extent and commencement.—(1) This Act may be called the Islamabad Capital Territory Local Government Act, 2015. (2) It extends to the Islamabad Capital Territory except any area excluded by the Government, by notification, for reasons to be recorded in writing." }

def landRevenueExtentText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 1(1)-(3)"
    pdfFile := landRevenuePdf
    pdfPage := 10
    verbatim := "1. Short title, extent and commencement. (1) This Act may be called the West Pakistan Land-revenue Act, 1967. (2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas." }

def easementsExtentText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 1 & Footnote 1"
    pdfFile := easementsPdf
    pdfPage := 5
    verbatim := "1. Short title. This Act may be called the * Easements Act, 1882. Local Extent. Omitted by A. O., 1949, Schedule. Commencement. And it shall come into force on the first day of July, 1882. | This Act has been extended to the whole of Pakistan by the Central Laws (Statute Reform) Ordinance, 1960 (21 of 1960), s. 3 and 2nd Sch. (with effect from the 14th October. 1955)." }

def trustsExtentText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 1 & Footnote 1"
    pdfFile := trustsPdf
    pdfPage := 6
    verbatim := "1. Short title, Commencement. This Act may be called the * Trusts Act, 1882; and it shall come into force on the first day of March, 1882. Local extent, Savings. It extends to the whole of Pakistan. | The Trust Act, 1882 is repealed to the extent of I.C.T by Act NO. XXV of 2020,s.111." }

def canalExtentText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 1 & Footnote 1"
    pdfFile := canalPdf
    pdfPage := 6
    verbatim := "1. Short title.—This Act may be called the * * Canal and Drainage Act, 1873. Local extent. It extends to the Punjab; and applies to all lands, whether permanently settled, temporarily settled, or free from revenue. | This Act has been amended to the extent of Islamabad Capital Territory, see Ordinance No. 27 of 1981, s. 5 and Sch. IV. This Act has been repealed in its application to the Province of Balochistan, by Balochistan Ordinance No. 20 of 1980. s. 73." }

def forestExtentText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 1(1)-(3)"
    pdfFile := forestPdf
    pdfPage := 6
    verbatim := "1. Short title and extent,___(1) This Act may be called * Forest Act, 1927. | (2) It extends to Sind, the Punjab and the North-West Frontier Province (except the District of Hazara). (3) The Provincial Government of a Province may, by notification in the official Gazette, extend this Act to the whole or any specified part thereof." }

/-- The seven Acts formalized in this module. -/
inductive LocalLandAct where
  | cantonments1924
  | ictLocalGov2015
  | landRevenue1967
  | easements1882
  | trusts1882
  | canalDrainage1873
  | forest1927
  deriving DecidableEq, Repr

/-- Territorial scope as stated in each Act's s. 1 (together with official statutory notes
on repeal in ICT for Trusts Act, 1882). -/
inductive TerritorialScope where
  | wholeOfPakistan
  | wholeOfPakistanExceptIctRepeal
  | ictOnly
  | westPakistanExceptTribalAreas
  | punjabTextWithRegionalAdaptations
  | sindhPunjabNwfpExceptHazara
  deriving DecidableEq, Repr

def actTerritorialScope : LocalLandAct → TerritorialScope
  | .cantonments1924   => .wholeOfPakistan
  | .ictLocalGov2015   => .ictOnly
  | .landRevenue1967   => .westPakistanExceptTribalAreas
  | .easements1882     => .wholeOfPakistan
  | .trusts1882        => .wholeOfPakistanExceptIctRepeal
  | .canalDrainage1873 => .punjabTextWithRegionalAdaptations
  | .forest1927        => .sindhPunjabNwfpExceptHazara

/-- **Territorial scope invariants:** Trusts Act, 1882 is repealed in ICT (where ICT Trust Act,
2020 applies), ICT Local Government Act, 2015 is confined to ICT, and Cantonments Act, 1924
and Easements Act, 1882 extend to the whole of Pakistan. -/
theorem territorial_scope_summary :
    actTerritorialScope .cantonments1924 = .wholeOfPakistan ∧
    actTerritorialScope .easements1882 = .wholeOfPakistan ∧
    actTerritorialScope .ictLocalGov2015 = .ictOnly ∧
    actTerritorialScope .trusts1882 = .wholeOfPakistanExceptIctRepeal ∧
    actTerritorialScope .landRevenue1967 = .westPakistanExceptTribalAreas ∧
    actTerritorialScope .canalDrainage1873 = .punjabTextWithRegionalAdaptations ∧
    actTerritorialScope .forest1927 = .sindhPunjabNwfpExceptHazara := by
  decide +kernel

/-! ## 1. Cantonments Act, 1924 (Act No. II of 1924)

Verified against `administratorab18a09560ff06aef68eb7ef0621c1c7-cb4e27757bd0.pdf` (updated
through the Cantonments (Amendment) Act, 2023, Act No. XLVII of 2023). -/

/-! ### 1.1 Classification of Cantonments and Board Composition (ss. 13, 13A, 14) -/

def cantonmentClassText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 13(1) (as substituted by Ordinance XLIV of 1979, s. 4)"
    pdfFile := cantonmentsPdf
    pdfPage := 28
    verbatim := "13. Classification of Cantonments. (1) Cantonments shall be divided into three classes, namely:__ (i) Class I Cantonments, in which the civil population is one hundred thousand or more ; (ii) Class II Cantonments, in which the civil population is fifty thousands or more but less than one hundred thousand; and (iii) Class III Cantonments, in which the civil population is less than fifty thousand." }

/-- Statutory cantonment classes under s. 13(1). -/
inductive CantonmentClass where
  | classI
  | classII
  | classIII
  deriving DecidableEq, Repr

/-- Civil population thresholds under s. 13(1): `100,000` for Class I, `50,000` for Class II. -/
def cantonmentClassIMinPop : Nat := 100000
def cantonmentClassIIMinPop : Nat := 50000

/-- Classification of a cantonment by civil population under s. 13(1). -/
def classifyCantonment (civilPop : Nat) : CantonmentClass :=
  if cantonmentClassIMinPop ≤ civilPop then .classI
  else if cantonmentClassIIMinPop ≤ civilPop then .classII
  else .classIII

/-- **Exact classification boundaries** under s. 13(1): `49,999` is Class III, `50,000` and
`99,999` are Class II, and `100,000` is Class I. -/
theorem cantonment_class_boundaries :
    classifyCantonment 0 = .classIII ∧
    classifyCantonment 49999 = .classIII ∧
    classifyCantonment 50000 = .classII ∧
    classifyCantonment 99999 = .classII ∧
    classifyCantonment 100000 = .classI := by
  decide +kernel

/-- **Class I threshold characterization:** a cantonment is Class I iff civil population is
at least `100,000`. -/
theorem classifyCantonment_classI_iff (pop : Nat) :
    classifyCantonment pop = .classI ↔ 100000 ≤ pop := by
  dsimp only [classifyCantonment, cantonmentClassIMinPop, cantonmentClassIIMinPop]
  by_cases h1 : 100000 ≤ pop
  · rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · rw [if_neg h1]
    by_cases h2 : 50000 ≤ pop
    · rw [if_pos h2]; exact ⟨fun h => CantonmentClass.noConfusion h, fun hp => absurd hp h1⟩
    · rw [if_neg h2]; exact ⟨fun h => CantonmentClass.noConfusion h, fun hp => absurd hp h1⟩

/-- **Class III threshold characterization:** a cantonment is Class III iff civil population is
strictly below `50,000`. -/
theorem classifyCantonment_classIII_iff (pop : Nat) :
    classifyCantonment pop = .classIII ↔ pop < 50000 := by
  dsimp only [classifyCantonment, cantonmentClassIMinPop, cantonmentClassIIMinPop]
  by_cases h1 : 100000 ≤ pop
  · rw [if_pos h1]
    have hge50 : 50000 ≤ pop := Nat.le_trans (by decide +kernel : 50000 ≤ 100000) h1
    exact ⟨fun h => CantonmentClass.noConfusion h, fun hlt => absurd hlt (Nat.not_lt_of_ge hge50)⟩
  · rw [if_neg h1]
    by_cases h2 : 50000 ≤ pop
    · rw [if_pos h2]
      exact ⟨fun h => CantonmentClass.noConfusion h, fun hlt => absurd hlt (Nat.not_lt_of_ge h2)⟩
    · rw [if_neg h2]
      exact ⟨fun _ => Nat.lt_of_not_ge h2, fun _ => rfl⟩

def cantonmentBoardClassIAndIIText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 13A(1)-(2) (as substituted by Ordinance XLIV of 1979, s. 5)"
    pdfFile := cantonmentsPdf
    pdfPage := 29
    verbatim := "13A. Constitution of Cantonment Boards.__(1) The Board for a Class I Cantonment shall consist of the following members, namely:__ (a) the Officer Commanding the station or, if the Federal Government so directs in respect of any cantonment, such other military officer as may be nominated by the Competent Authority; (b) twelve elected members ; (c) the Health Officer; (d) the Maintenance Engineer; (e) a Magistrate of the first class nominated by the District Magistrate ; and (f) nine civil or military officers nominated by the Officer Commanding the station by order in writing. (2) The Board for a Class II Cantonment shall consist of the following members, namely:— (a) the Officer Commanding the station or, if the Federal Government so directs in respect of any Cantonment, such other military officer as may be nominated by the Competent Authority; (b) seven elected members; (c) the Health Officer; (d) the Maintenance Engineer; (e) a Magistrate of the first class nominated by the District Magistrate ; and (f) four military officers nominated by the Officer Commanding the station by order in writing." }

def cantonmentBoardClassIIIText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 13A(3) (as substituted by Ordinance XLIV of 1979, s. 5)"
    pdfFile := cantonmentsPdf
    pdfPage := 30
    verbatim := "(a) the Officer Commanding the station or, if the Federal Government so directs in respect of any cantonment, such other military officer as may be nominated by the Competent Authority; (b) two elected members: Provided that the Federal Government may, by notification in the official Gazette, increase the number of elected members to such extent not exceeding five as it deems fit; (c) the Health Officer; and (d) one military officer nominated by the Officer Commanding the station by order in writing: Provided that, if the number of elected members is increased under clause (b), the number of members so nominated shall be one less than the number of elected members so increased." }

def cantonmentCivilianSubstituteText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 13A(6) (as substituted by Ordinance XLIV of 1979, s. 5)"
    pdfFile := cantonmentsPdf
    pdfPage := 30
    verbatim := "(6) The Officer Commanding the station may, with the sanction of the Competent Authority, nominate, in place of a military officer whom he is empowered to nominate under clause (f) of sub-section (1), clause (f) of sub-section (2) or clause (d) of sub-section (3), any person who is ordinarily resident in the cantonment or in the vicinity thereof." }

def cantonmentVariedBoardText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 14(2) (with Wah Cantonment proviso), (4)"
    pdfFile := cantonmentsPdf
    pdfPage := 31
    verbatim := "(a) the Officer Commanding the station ; (b) one military officer nominated by name by the Officer Commanding the station by order in writing; (c) one member, not being a person in the service of the Government, nominated by the Officer Commanding the station. | Provided that in its application to the Wah Cantonment this sub‑section shall be read as if in clause (a), at the end thereof, the words ‘or, if the Federal Government so directs, any civil or military officer nominated by the Competent Authority were added, and in clause (b) for the words ‘military officer’ the words ‘civil or military officer’ were substituted. | (4) The term of office of a Board constituted by a declaration under sub‑section (1) shall not ordinarily extend beyond one year: Provided that the Federal Government may from time to time, by a like declaration, extend the term of office of such a Board by any period not exceeding one year at a time:" }

/-- Statutory Board seat breakdown (prior to any discretionary reserved seats notified under
s. 13A(4)). -/
structure CantonmentBoardComposition where
  electedMembers     : Nat
  exOfficioAndMag    : Nat
  ocNominatedMembers : Nat
  deriving DecidableEq, Repr

/-- Total non-elected (official/nominated) seats on a Cantonment Board. -/
def CantonmentBoardComposition.officialSeats (c : CantonmentBoardComposition) : Nat :=
  c.exOfficioAndMag + c.ocNominatedMembers

/-- Total Board seats under s. 13A or s. 14(2). -/
def CantonmentBoardComposition.totalSeats (c : CantonmentBoardComposition) : Nat :=
  c.electedMembers + c.officialSeats

/-- s. 13A(1): Class I Cantonment Board — 12 elected + 4 (OC, Health Officer, Maintenance
Engineer, 1st-class Magistrate) + 9 OC-nominated = 25 members. -/
def classIBoard : CantonmentBoardComposition :=
  { electedMembers := 12, exOfficioAndMag := 4, ocNominatedMembers := 9 }

/-- s. 13A(2): Class II Cantonment Board — 7 elected + 4 (OC, Health Officer, Maintenance
Engineer, 1st-class Magistrate) + 4 OC-nominated = 15 members. -/
def classIIBoard : CantonmentBoardComposition :=
  { electedMembers := 7, exOfficioAndMag := 4, ocNominatedMembers := 4 }

/-- Valid Class III elected-member count under s. 13A(3)(b) proviso: base `2`, up to `5`. -/
def validClassIIIElectedCount (e : Nat) : Bool :=
  inRange 2 5 e

/-- s. 13A(3): Class III Cantonment Board for `e` elected members (`2 ≤ e ≤ 5`) — `e` elected
+ `2` (OC, Health Officer) + `(e - 1)` OC-nominated members. In all three classes the
OC-nominated seats are filled by military officers unless, under s. 13A(6), the OC (with the
Competent Authority's sanction) nominates a civilian ordinarily resident in or near the
cantonment instead; this changes who sits, not the seat counts modeled here. -/
def classIIIBoard (e : Nat) : CantonmentBoardComposition :=
  { electedMembers := e, exOfficioAndMag := 2, ocNominatedMembers := e - 1 }

/-- s. 14(2): Varied Board in special circumstances — OC + 1 military officer + 1 non-government
nominated member = `3` members (`0` elected). For Wah Cantonment the proviso allows a civil or
military officer nominated by the Competent Authority in clause (a) (if the Federal Government
so directs) and a civil or military officer in clause (b); the size stays `3`. Under s. 14(4)
the term does not ordinarily exceed `1` year, and each extension by like declaration is for at
most `1` year at a time, with no cap on the number of extensions; the Federal Government must
end the term once the reasons for the declaration cease. -/
def variedBoardS14 : CantonmentBoardComposition :=
  { electedMembers := 0, exOfficioAndMag := 1, ocNominatedMembers := 2 }

def variedBoardMaxTermYears : Nat := 1
def variedBoardMaxExtensionYearsEach : Nat := 1

/-- s. 14(4): a varied Board's term (in years) is lawful if the initial term is `≤ 1` year and
every extension, of which there may be any number, is `≤ 1` year. -/
def variedBoardTermLawful (initialYears : Nat) (extensionsYears : List Nat) : Bool :=
  decide (initialYears ≤ variedBoardMaxTermYears) &&
  extensionsYears.all (fun y => decide (y ≤ variedBoardMaxExtensionYearsEach))

/-- **Exact Board sizes across all statutory classes:** Class I = `25`, Class II = `15`,
Class III = `5, 7, 9, 11` for `e = 2, 3, 4, 5`, and s. 14 varied Board = `3`; a varied Board may
be extended repeatedly by `1` year at a time, but no single term or extension may exceed `1`
year. -/
theorem cantonment_board_sizes :
    classIBoard.totalSeats = 25 ∧
    classIIBoard.totalSeats = 15 ∧
    (classIIIBoard 2).totalSeats = 5 ∧
    (classIIIBoard 3).totalSeats = 7 ∧
    (classIIIBoard 4).totalSeats = 9 ∧
    (classIIIBoard 5).totalSeats = 11 ∧
    variedBoardS14.totalSeats = 3 ∧
    variedBoardTermLawful 1 [1, 1, 1] = true ∧
    variedBoardTermLawful 2 [] = false ∧
    variedBoardTermLawful 1 [1, 2] = false := by
  decide +kernel

/-- **Universal one-seat official majority invariant (s. 13A):** in every Class I, Class II,
and Class III Cantonment Board (for every valid `e ∈ [2, 5]`), the official/nominated bloc
exceeds the elected bloc by **exact 1 seat** (`officialSeats = electedMembers + 1`, so
`totalSeats = 2 * electedMembers + 1`), prior to any Federal Government s. 13A(4) reserved seats. -/
theorem cantonment_official_majority_by_one :
    classIBoard.officialSeats = classIBoard.electedMembers + 1 ∧
    classIIBoard.officialSeats = classIIBoard.electedMembers + 1 ∧
    (∀ e, validClassIIIElectedCount e = true →
      (classIIIBoard e).officialSeats = (classIIIBoard e).electedMembers + 1 ∧
      (classIIIBoard e).totalSeats = 2 * e + 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro e he
  have hbounds := inRange_sound he
  have h1 : 1 ≤ e := Nat.le_trans (by decide +kernel : 1 ≤ 2) hbounds.1
  have hsub : e - 1 + 1 = e := Statutes.z_sub_add_cancel h1
  have hoff : (classIIIBoard e).officialSeats = e + 1 := by
    dsimp only [CantonmentBoardComposition.officialSeats, classIIIBoard]
    show 2 + (e - 1) = e + 1
    rw [Nat.add_comm 2 (e - 1)]
    show (e - 1) + (1 + 1) = e + 1
    rw [← Nat.add_assoc, hsub]
  refine ⟨hoff, ?_⟩
  dsimp only [CantonmentBoardComposition.totalSeats]
  rw [hoff]
  show e + (e + 1) = 2 * e + 1
  rw [← Nat.add_assoc]
  have h2e : e + e = 2 * e := by
    rw [Nat.succ_mul 1 e, Nat.one_mul]
  rw [h2e]

/-! ### 1.2 Candidate Qualifications, Terms, Caretaker Board & Vice-President (ss. 19F, 19H, 19I, 19N, 21) -/

def cantonmentCandidateQualText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 19F(1)(e) (continued), (h), (i), (m) & 19F(2) (inserted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 33
    verbatim := "except the holders of elected public office and part time officials remunerated either by salary or fee: | Provided that the disqualification under this clause shall not apply to a person who has resigned or retired from such service and a period of not less than six months has elapsed since his retirement; | has not been adjudged a willful-defaulter of any tax or other financial dues owed to the Federal Government, a Provincial Government or a local government or any financial institution, including utility bills outstanding for six months or more; | has not been sentenced to imprisonment for a term of two years or more and in case of imprisonment for a term of two years or more, a period of five years has elapsed since his release; | does not absent himself without reasonable cause from three consecutive meetings of the Board of which he is a member: Provided that a member shall not be disqualified if the absence was necessitated by a national emergency or force majeure; | shall stand disqualified from being a candidate for election to a Board for a period of five years;" }

def cantonmentCandidateAgeText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 19F(1)(a)-(c), (e) (opening) (inserted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 32
    verbatim := "19F. Qualifications for candidates and elected members.―(1) A person shall qualify to be elected or to be chosen or to hold an elective office or membership of the Board, if he__ (a) is a citizen of Pakistan; (b) is at least twenty-five years of age; (c) is enrolled as a voter in the electoral roll of the relevant ward and, in case for reserved seats, in any electoral area for that Board; | (e) is not in the service of the Federal Government, a Provincial Government or a local government or any statutory body or a body which is controlled by any" }

def cantonmentTermAndCaretakerText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 19H(3) & 19I(1)-(2) (inserted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 34
    verbatim := "(3) A vacancy of vice-president shall be filled through bye-election within sixty days of the occurrence of vacancy. | 19I. Term of office.―(1) Subject to the provisions of this Act, a member of a Board shall hold office for a term of four years from the date of oath. (2) On expiry of term of a Board, the Federal Government shall, by notification in the official Gazette, appoint till the holding of the elections a caretaker Board comprising officer commanding the station and two nominated members, one civil and one officer of armed forces, as may be nominated by officer commanding the station." }

def cantonmentIneligibilityText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 19N (inserted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 35
    verbatim := "l9N. Ineligibility for re-election.―Where a member or vice-president has been removed, recalled or disqualified, he shall not be eligible for re-election to any office of Board for a period of five years." }

def cantonmentVicePresidentTermText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 21(1), (3)"
    pdfFile := cantonmentsPdf
    pdfPage := 40
    verbatim := "21. Term of office of Vice-President. (1) Unless he resigns his office under sub‑section (2) or is removed under sub‑section (3), the term of office of a Vice‑President shall be five years or the residue of his term of office as a member, whichever is less. | (3) A Vice‑President may be removed from his office by the Federal Government at any time during the term of his office if a no‑confidence motion is passed against him by a two‑third majority of the elected members of the Board at a meeting specially convened for this purpose, and on such removal the office shall become vacant." }

/-- Exact numeric thresholds under ss. 19F, 19H, 19I, 19N, and 21. -/
def cantonmentCandidateMinAge : Nat := 25
def cantonmentServiceCoolingMonths : Nat := 6
def cantonmentUtilityDefaultMonths : Nat := 6
def cantonmentConvictionBarYears : Nat := 2
def cantonmentReleaseCoolingYears : Nat := 5
def cantonmentAbsenceConsecutiveLimit : Nat := 3
def cantonmentDisqualificationYears : Nat := 5
def cantonmentMemberTermYears : Nat := 4
def cantonmentCaretakerBoardSize : Nat := 3
def cantonmentVpVacancyDays : Nat := 60
def cantonmentVpNominalCapYears : Nat := 5

/-- s. 19F(1)(h) scope: utility bills fall within the willful-default clause only when they have
been **outstanding for six months or more**. This is a *scope* condition on the dues that an
adjudication may cover, NOT a self-executing bar: arrears alone never disqualify (see
`cantonmentNumericCandidateQualified`, which requires an adjudication). -/
def cantonmentUtilityDuesWithinDefaultClause (utilityOutstandingMonths : Nat) : Bool :=
  decide (cantonmentUtilityDefaultMonths ≤ utilityOutstandingMonths)

/-- s. 19F(1)(b), (e), (h), (i): core qualification screen for a Cantonment Board candidate
(assuming citizenship, voter enrollment, sound mind, solvency, and clean conduct).
* **(e) service bar.** `inCoveredService` means *currently* serving the Federal / a Provincial /
  a local government, a statutory body, or a Government-controlled body. The clause itself
  excludes holders of elected public office and part-time officials remunerated by salary or
  fee, so such persons must be passed as `inCoveredService = false`. A current employee is
  disqualified outright; the proviso helps only a person who has **resigned or retired**
  (`leftCoveredService = true`), and only once `6 ≤ monthsSinceDeparture`.
* **(h) default bar.** Disqualification requires that the person `adjudgedWillfulDefaulter` of a
  tax or other financial dues (including utility bills outstanding `≥ 6` months — see
  `cantonmentUtilityDuesWithinDefaultClause`). Six months' arrears without such an
  adjudication is **not** disqualifying.
* **(i) conviction bar.** A sentence of `≥ 2` years disqualifies until `5` years after release. -/
def cantonmentNumericCandidateQualified
    (age : Nat)
    (inCoveredService leftCoveredService : Bool) (monthsSinceDeparture : Nat)
    (adjudgedWillfulDefaulter : Bool)
    (priorSentenceYears : Nat) (yearsSinceRelease : Nat) : Bool :=
  decide (cantonmentCandidateMinAge ≤ age) &&
  (!inCoveredService) &&
  ((!leftCoveredService) || decide (cantonmentServiceCoolingMonths ≤ monthsSinceDeparture)) &&
  (!adjudgedWillfulDefaulter) &&
  (decide (priorSentenceYears < cantonmentConvictionBarYears) ||
   decide (cantonmentReleaseCoolingYears ≤ yearsSinceRelease))

/-- **s. 19F(1)(e): a current Government / statutory-body employee is never qualified**, however
long ago any earlier service ended — the 6-month proviso is only for those who have left. -/
theorem cantonment_current_employee_disqualified
    (age : Nat) (left : Bool) (months : Nat) (dflt : Bool) (sentence release : Nat) :
    cantonmentNumericCandidateQualified age true left months dflt sentence release = false := by
  dsimp only [cantonmentNumericCandidateQualified]
  rw [z_not_true]
  exact z_and_false_left _ (z_and_false_left _ (z_and_false_left _ (z_and_false_right _ rfl)))

/-- s. 19F(1)(m): member disqualified for unexcused absence from `≥ 3` consecutive meetings,
unless necessitated by national emergency or force majeure. -/
def cantonmentDisqualifiedForAbsence
    (consecutiveUnexcusedAbsences : Nat) (nationalEmergencyOrForceMajeure : Bool) : Bool :=
  (!nationalEmergencyOrForceMajeure) &&
    decide (cantonmentAbsenceConsecutiveLimit ≤ consecutiveUnexcusedAbsences)

/-- s. 21(1) read with s. 19I(1): Vice-President's term is `min 5 memberResidueYears`. -/
def cantonmentVpTermYears (memberResidueYears : Nat) : Nat :=
  min cantonmentVpNominalCapYears memberResidueYears

/-- s. 21(3): Vice-President no-confidence motion requires a two-thirds majority of the
elected members of the Board. -/
def cantonmentVpNoConfidencePassed (votesFor electedMembers : Nat) : Bool :=
  atLeastFraction 2 3 votesFor electedMembers

/-- **Statutory term interaction (Act XLVII of 2023 anomaly):** because s. 19I(1) fixes a
member's term at `4` years while s. 21(1) still reads `"five years or the residue of his term
of office as a member, whichever is less"`, any member with residue `r ≤ 4` serves at most
`r ≤ 4` years as Vice-President (the `5`-year cap in s. 21(1) is never reached). -/
theorem cantonment_vp_term_effectively_capped_at_four {r : Nat}
    (hr : r ≤ cantonmentMemberTermYears) :
    cantonmentVpTermYears r = r ∧ cantonmentVpTermYears r ≤ 4 := by
  dsimp only [cantonmentVpTermYears, cantonmentVpNominalCapYears, cantonmentMemberTermYears] at *
  rw [Nat.min_def]
  have hnot : ¬ (5 ≤ r) := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hr (by decide +kernel : 4 < 5))
  rw [if_neg hnot]
  exact ⟨rfl, hr⟩

/-- **Boundary checks for ss. 19F and 21(3):** the `25`-year age floor; a current employee is
barred even `12` months after any earlier service; a resigned/retired person is barred at `5`
months and qualifies at `6`; utility arrears of `6` months are within the (h) clause's scope
but do not disqualify without an adjudication, whereas an adjudged willful defaulter is barred;
the `2`-year sentence / `5`-year release boundary; the `3`-meeting absence bar and its
force-majeure proviso; and exact Vice-President no-confidence thresholds for Class I (`12`
elected → `8`), Class II (`7` → `5`), and Class III (`2` → `2`). -/
theorem cantonment_candidate_and_vp_rules :
    cantonmentNumericCandidateQualified 24 false false 0 false 0 0 = false ∧
    cantonmentNumericCandidateQualified 25 false false 0 false 0 0 = true ∧
    cantonmentNumericCandidateQualified 30 true false 12 false 0 0 = false ∧
    cantonmentNumericCandidateQualified 30 true true 12 false 0 0 = false ∧
    cantonmentNumericCandidateQualified 30 false true 5 false 0 0 = false ∧
    cantonmentNumericCandidateQualified 30 false true 6 false 0 0 = true ∧
    cantonmentUtilityDuesWithinDefaultClause 5 = false ∧
    cantonmentUtilityDuesWithinDefaultClause 6 = true ∧
    cantonmentNumericCandidateQualified 30 false false 0 false 0 0 = true ∧
    cantonmentNumericCandidateQualified 30 false false 0 true 0 0 = false ∧
    cantonmentNumericCandidateQualified 30 false false 0 false 2 4 = false ∧
    cantonmentNumericCandidateQualified 30 false false 0 false 2 5 = true ∧
    cantonmentDisqualifiedForAbsence 3 false = true ∧
    cantonmentDisqualifiedForAbsence 3 true = false ∧
    cantonmentVpNoConfidencePassed 7 12 = false ∧
    cantonmentVpNoConfidencePassed 8 12 = true ∧
    cantonmentVpNoConfidencePassed 4 7 = false ∧
    cantonmentVpNoConfidencePassed 5 7 = true ∧
    cantonmentVpNoConfidencePassed 1 2 = false ∧
    cantonmentVpNoConfidencePassed 2 2 = true := by
  decide +kernel

/-! ### 1.3 Meetings, Quorum, Casting Vote & Override (ss. 37, 38, 39, 43, 51, 55) -/

def cantonmentMeetingsText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 37(1)-(2)"
    pdfFile := cantonmentsPdf
    pdfPage := 43
    verbatim := "37. Meetings. (1) Every Board shall ordinarily hold at least one meeting in every month on such day as may be fixed, and of which notice shall be given in such manner as may be provided, by regulations made by the Board under this Chapter. (2) The President may, whenever he thinks fit, and shall, upon a requisition in writing by not less than one‑fourth of the members of the Board, convence a special meeting." }

def cantonmentQuorumAndVoteText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 38 proviso, 39(1), (1A), (2) & 43(1)-(2)"
    pdfFile := cantonmentsPdf
    pdfPage := 44
    verbatim := "Provided that no business relating to the imposition, abolition or modification of any tax shall be transacted at a meeting unless notice of the same and of the date fixed therefor has been sent to each member not less than seven days before that date. | 39. Quorum. (1) The quorum necessary for the transaction of business at a meeting of a Board in which there is more than one elected member shall be five or one‑half of the number of members of the Board actually holding office at the time, whichever is the greater number : | (lA) The quorum necessary for the transaction of business at a meeting of a Board constituted under sub‑section (3) of section 13A or under sub‑section (1) of section 14, shall be two. (2) If a quorum is not present, the President shall adjourn the meeting and the business which would have been brought before the original meeting if there had been a quorum present thereat shall be brought before, and may be transacted at, an adjourned meeting, whether there is a quorum present or not. | 43. Method of deciding questions. (1) All questions coming before a meeting shall be decided by the majority of the votes of the members present and voting. (2) In the case of an equality of votes, the President shall have a second or casting vote." }

def cantonmentOverrideText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 51(1)"
    pdfFile := cantonmentsPdf
    pdfPage := 48
    verbatim := "51. Power to override decision of Board. (1) If the President dissents from any decision of the Board, which he considers prejudicial to the health, welfare or discipline of the troops in the cantonment, he may, for reasons to be recorded in the minutes, by order in writing, direct the suspension of action thereon for any period not exceeding one month and, if he does, so, shall forthwith refer the matter to the Competent Authority" }

def cantonmentDefectSavingText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 55(2)"
    pdfFile := cantonmentsPdf
    pdfPage := 50
    verbatim := "(2) No disqualification or defect in the election, nomination or appointment of a person acting as the President or a member of a Board or of any such committee shall vitiate any act or proceeding of the Board or committee if the majority of the persons present at the time of the act being done or the proceeding being taken were duly qualified members thereof." }

/-- s. 37(2): requisition for a special meeting requires at least `1/4` of Board members. -/
def cantonmentSpecialMeetingRequisition (requisitionists totalMembers : Nat) : Bool :=
  atLeastFraction 1 4 requisitionists totalMembers

/-- s. 38 proviso: tax business requires at least `7` days' prior notice to each member. -/
def cantonmentTaxBusinessNoticeDays : Nat := 7

def cantonmentTaxMeetingValid (noticeDay meetingDay : Nat) : Bool :=
  afterWait noticeDay meetingDay cantonmentTaxBusinessNoticeDays

/-- s. 39(1): quorum for a Board with more than one elected member — at least `5` AND at
least one-half of members actually holding office (`holdingOffice ≤ 2 * present`). -/
def cantonmentQuorumS39_1 (present holdingOffice : Nat) : Bool :=
  decide (0 < holdingOffice) && decide (5 ≤ present) && decide (holdingOffice ≤ 2 * present)

/-- s. 39(1A): quorum of `2` for a Board constituted under s. 13A(3) (Class III) or s. 14(1). -/
def cantonmentQuorumS39_1A (present : Nat) : Bool :=
  decide (2 ≤ present)

/-- s. 39(1), (1A), (2): whether an item of business may be transacted. With a quorum, any
business may proceed. Without one, s. 39(2) allows only business that would have been brought
before an original meeting **adjourned for want of quorum** to be transacted at the adjourned
meeting; other business at an inquorate meeting may not proceed. -/
def cantonmentMeetingMayProceed
    (adjournedForWantOfQuorum businessFromInquorateMeeting : Bool)
    (useS39_1A : Bool) (present holdingOffice : Nat) : Bool :=
  (adjournedForWantOfQuorum && businessFromInquorateMeeting) ||
    (if useS39_1A then cantonmentQuorumS39_1A present
     else cantonmentQuorumS39_1 present holdingOffice)

/-- s. 43(1)-(2): Cantonment Board voting with President's second/casting vote on equality. -/
def cantonmentBoardVote (votesFor votesAgainst : Nat) (presidentCastingFor : Bool) : Bool :=
  majorityWithCastingVote votesFor votesAgainst presidentCastingFor

/-- s. 51(1): President's override suspension ceiling (`1` month). -/
def cantonmentPresidentSuspensionMaxMonths : Nat := 1

/-- s. 55(2): defect in member/President qualification does not vitiate proceedings if strictly
more than half of persons present (`present < 2 * dulyQualified`) were duly qualified. -/
def cantonmentDefectSaved (dulyQualified present : Nat) : Bool :=
  moreThanFraction 1 2 dulyQualified present

/-- **Exact quorum thresholds and the 1979 Class III statutory collision (s. 39(1) vs. s. 39(1A)):**
* For a full Class I Board (`25` members), s. 39(1) requires `13` (`12` fails, `13` passes).
* For a full Class II Board (`15` members), s. 39(1) requires `8` (`7` fails, `8` passes).
* For a full base Class III Board (`5` members, `2` elected under s. 13A(3) as amended by
  Ord. XLIV of 1979), **both** textual triggers apply (`elected = 2 > 1` triggers s. 39(1),
  requiring all `5` members; `"constituted under sub-section (3) of section 13A"` triggers
  s. 39(1A), requiring only `2` members) — proving a strict divergence at `present = 2, 3, 4`.
* Without a quorum, only business carried over from a meeting adjourned for want of quorum may
  be transacted (s. 39(2)); new business may not. Also checks the `1/4` special-meeting
  requisition and the s. 55(2) more-than-half saving. -/
theorem cantonment_quorum_and_1979_collision :
    cantonmentQuorumS39_1 12 25 = false ∧
    cantonmentQuorumS39_1 13 25 = true ∧
    cantonmentQuorumS39_1 7 15 = false ∧
    cantonmentQuorumS39_1 8 15 = true ∧
    (classIIIBoard 2).electedMembers > 1 ∧
    cantonmentQuorumS39_1A 2 = true ∧
    cantonmentQuorumS39_1 2 5 = false ∧
    cantonmentQuorumS39_1 4 5 = false ∧
    cantonmentQuorumS39_1 5 5 = true ∧
    cantonmentMeetingMayProceed true true false 1 25 = true ∧
    cantonmentMeetingMayProceed true false false 1 25 = false ∧
    cantonmentMeetingMayProceed false false false 13 25 = true ∧
    cantonmentSpecialMeetingRequisition 6 25 = false ∧
    cantonmentSpecialMeetingRequisition 7 25 = true ∧
    cantonmentDefectSaved 5 10 = false ∧
    cantonmentDefectSaved 6 10 = true := by
  decide +kernel

/-- **President's casting vote on equality (s. 43(2)):** on any tie, the President's casting
vote decides the question. -/
theorem cantonment_casting_vote_decides_tie (k : Nat) (castFor : Bool) :
    cantonmentBoardVote k k castFor = castFor :=
  majorityWithCastingVote_tie k castFor

/-! ### 1.4 Taxation Objections, Remission, Appeals & Recovery Clocks (ss. 62, 68, 71, 72, 74, 76–79, 84–94) -/

def cantonmentTaxObjectionText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 62(1) (as substituted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 52
    verbatim := "62. Objections and disposal thereof.__(1) Any inhabitant of the cantonment may, within thirty days from the publication of the notice under section 61, submit to the Board an objection in writing to all or any of the proposals contained therein." }

def cantonmentAssessmentListText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 68(1), (4)"
    pdfFile := cantonmentsPdf
    pdfPage := 54
    verbatim := "68. Revision of assessment list. (1) The Board shall, at the same time, give public notice of a date, not less than one month thereafter, when it will proceed to consider the valuations and assessments entered in the assessment list, | (4) The Assessment Committee shall consist of not less than three persons, and, * * * it shall not be necessary to appoint to the Assessment Committee any member of the Board." }

def cantonmentAssessmentAmendAndNewText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 71(1A) & 72"
    pdfFile := cantonmentsPdf
    pdfPage := 55
    verbatim := "(1A) Before making any amendment under sub-section (1) the Board shall give to any person affected by the amendment notice of not less than one month that it proposes to make the amendment. | 72. Preparation of new assessment list. The Board shall prepare a new assessment list at least once in every three years," }

def cantonmentErectionAndVacancyText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 74(1)-(2) & 76 (with hill-cantonment proviso)"
    pdfFile := cantonmentsPdf
    pdfPage := 56
    verbatim := "74. Notice of erection of buildings. (1) If any building is erected or re-erected within the meaning of section 179, the owner shall give notice thereof to the Executive Officer within thirty days from the date of its completion or occupation, whichever is earlier. (2) Any person failing to give the notice required by sub-section (1) shall be punishable with fine which may extend to fifty thousand rupees or one time the amount of the tax payable on the said building, as erected or re-erected, as the case may be, in respect of a period of one year, whichever is greater. | 76. Remission of tax. In a cantonment * * *, when any building or land has remained vacant and unproductive of rent for sixty or more consecutive days * * *, the Board shall remit or refund, as the case may be, such portion of any tax assessed on the annual rental value thereof and payable as may be proportionate to the number of days during which the said building or land has remained vacant and unproductive of rent: | Provided that in any cantonment which the Federal Government, by notification in the official Gazette, has declared to be a hill cantonment and in respect of which the Federal Government by the same or a like notification has declared a portion of the year to be the season for the cantonment, when any building or land is leased for occupation through the season only, but the rent charged is the full annual rent, no remission or refund shall be admissible under this section in respect of any time outside the season during which the building or land remains vacant," }

def cantonmentVacancyNoticeText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 77A, 78(1) & 79(1)-(2)"
    pdfFile := cantonmentsPdf
    pdfPage := 57
    verbatim := "No remission or refund under * * section 76, or section 77 shall be made unless notice in writing of the fact that the building, land or tenement has become vacant and un-productive of rent has been given to the Board, and no remission or refund shall take effect in respect of any period commencing more than fifteen days before the delivery of such notice. | 78. What buildings, etc., are to be deemed vacant. (1) For the purposes of sections 76 and 77 no building, tenement or land shall be deemed vacant if maintained as a pleasure resort or town or country house, or be deemed unproductive of rent if let to a tenant who has a continuing right of occupation thereof, whether he is in actual occupation or not. | 79. Notice to be given of every occupation of vacant building or house. (1) The owner of any building, tenement or land in respect of which a remission or refund of tax has been given under section 76 or section 77 shall give notice of the re-occupation of such building tenement or land within fifteen days of such re-occupation. (2) Any owner failing to give the notice required by sub-section (1) shall be punishable with fine which shall not be less than twice the amount of the tax payable on such building, tenement or land in respect of the period during which it has been re-occupied and which may extend to five thousand rupees, or to ten times the amount of the said tax, whichever sum is greater." }

def cantonmentTaxAppealP59Text : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 84(1) & 87(a)"
    pdfFile := cantonmentsPdf
    pdfPage := 59
    verbatim := "84. Appeals against assessment. (1) An appeal against the assessment or levy of, or against the refusal to refund, any tax under this Act shall lie to the regional director . | 87. Conditions of right to appeal. No appeal shall be heard or determined under this Chapter unless:__ (a) the appeal is, in the case of a tax assessed on the annual rental value of buildings or lands or both, brought within thirty days next after the date of the authentication of the assessment list under section 69 (exclusive of the time requisite for obtaining a copy of the relevant entries therein), or, as the case may be, within thirty days" }

def cantonmentTaxAppealP60Text : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 87(a) (continued) and proviso, 87(b), 88 proviso, 89A & 91(1)-(2)"
    pdfFile := cantonmentsPdf
    pdfPage := 60
    verbatim := "of the date on which an amendment is finally made under section 71, and, in the case of any other tax, within thirty days next after the date of the receipt of the notice of assessment or of alteration of assessment or, if no notice has been given, within thirty days next after the date of the presentation of the first bill in respect thereof: | Provided that an appeal may be admitted after the expiration of the period prescribed therefor by this section if the appellant satisfies the Court before whom the appeal is preferred that he had sufficient cause for not preferring it within that period; (b) the amount, if any, in dispute in the appeal has been deposited by the appellant in the office of the Board. | Provided that it shall be lawful for the appellate authority, upon application or on its own motion, to review any order passed by it in appeal if application in this behalf is made within three months from the date of the original order. | 89A. Late payment surcharge.__A late payment surcharge at the rate of one per cent of the gross payable tax shall stand imposed on the first day of every month of delay if the tax payable for any year is not paid by the date fixed by the Board under section 89. | 91. Notice of demand. (1) If the amount of the tax , fee, rent, toll or other charges for which any bill has been presented is not paid to the Board within thirty days from the presentation thereof, the Executive Officer may cause to be served upon the person liable for the payment of the same a notice of demand in the form set forth in Schedule I. (2) For every notice of demand which the Executive Officer causes to be served on any person under this section, a fee of such amount, not exceeding two hundred rupees, as shall in each case be fixed by the Executive Officer, shall be payable by the said person and shall be included in the costs of recovery." }

def cantonmentTaxRecoveryText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 92(1), (3) & 92A(1) (as substituted/inserted by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 61
    verbatim := "92. Recovery of tax, fee, toll or other charges.__(1) If the person liable for the payment of any tax, fee, toll or other charges does not within thirty days from the service of the notice of demand pay the amount due or does not show sufficient cause for non-payment of the same to the satisfaction of the Executive Officer, such sum with all costs of recovery may be recovered under a warrant issued in the form set forth in Schedule II | In case, the amount of tax default exceeds one hundred thousand rupees, the amount of tax default shall be made good from the account of the tax defaulter or the account shall remain seized till such time the tax defaulters clears the outstanding amount of tax. | 92A. Surcharge payable on taxes, fee, etc. due.__(l) If a person on whom a notice of demand has been served under section 91 does not within a period specified in such notice pay the sum demanded in the notice, he shall be liable to pay a surcharge in addition to the sum and other charges due at the rate of one percent of the sum due, for each complete month from the date of expiry of the period as aforesaid." }

def cantonmentSurplusRefundText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 94(3)"
    pdfFile := cantonmentsPdf
    pdfPage := 62
    verbatim := "if the same is claimed by written application to the Board within one year from the date of the notice, a refund thereof shall be made to such person. Any surplus not claimed within one year as aforesaid shall be the property of the Board." }

/-- Exact Chapter V tax clocks, floors, and caps. -/
def cantonmentTaxObjectionDays : Nat := 30
def cantonmentAssessmentCommitteeMin : Nat := 3
def cantonmentAssessmentNoticeMonths : Nat := 1
def cantonmentNewAssessmentMaxYears : Nat := 3
def cantonmentErectionNoticeDays : Nat := 30
def cantonmentVacancyRemissionMinDays : Nat := 60
def cantonmentVacancyBackdateMaxDays : Nat := 15
def cantonmentReoccupationNoticeDays : Nat := 15
def cantonmentTaxAppealDays : Nat := 30
def cantonmentTaxReviewMonths : Nat := 3
def cantonmentTaxBillGraceDays : Nat := 30
def cantonmentTaxDemandGraceDays : Nat := 30
def cantonmentTaxDemandFeeMaxRs : Nat := 200
def cantonmentBankSeizureThresholdRs : Nat := 100000
def cantonmentLateSurchargePctPerMonth : Nat := 1
def cantonmentSurplusClaimYears : Nat := 1

/-- s. 62(1): timeliness of written objection to a preliminary tax proposal (`30` days). -/
def cantonmentTaxObjectionTimely (pubDay objDay : Nat) : Bool :=
  timelyAfter pubDay objDay cantonmentTaxObjectionDays

/-- s. 76, s. 77A & s. 78(1): eligibility for vacancy tax remission (`≥ 60` consecutive days
vacant and unproductive of rent, with written notice delivered to the Board).
`excludedResortOffSeasonOrContinuingTenant` is `true` when the period is not remissible at all:
the building is maintained as a pleasure resort or town or country house, or is let to a
tenant with a continuing right of occupation (s. 78(1)); or, in a notified hill cantonment, the
building is leased for the season only at full annual rent and the vacancy falls outside the
season (s. 76 proviso). In-season vacancy of such a building still qualifies, but is remitted
in proportion to the season's length, which this predicate does not compute. -/
def cantonmentVacancyRemissionEligible
    (consecutiveVacantDays : Nat) (writtenNoticeGiven : Bool)
    (excludedResortOffSeasonOrContinuingTenant : Bool) : Bool :=
  writtenNoticeGiven && (!excludedResortOffSeasonOrContinuingTenant) &&
  decide (cantonmentVacancyRemissionMinDays ≤ consecutiveVacantDays)

/-- s. 79(2): fine band for failing to give 15-day re-occupation notice: floor `2 * tax`,
ceiling `max 5000 (10 * tax)`. -/
def cantonmentReoccupationFineAdmissible (taxDue fineRs : Nat) : Bool :=
  inRange (2 * taxDue) (max 5000 (10 * taxDue)) fineRs

/-- **Non-emptiness of the s. 79(2) fine band:** for every `taxDue`, `2 * taxDue ≤ max 5000 (10 * taxDue)`,
so the floor never exceeds the ceiling. -/
theorem cantonment_reoccupation_fine_band_nonempty (taxDue : Nat) :
    cantonmentReoccupationFineAdmissible taxDue (2 * taxDue) = true := by
  dsimp only [cantonmentReoccupationFineAdmissible, inRange]
  have h1 : 2 * taxDue ≤ 2 * taxDue := Nat.le_refl _
  have h2 : 2 * taxDue ≤ 10 * taxDue := Nat.mul_le_mul_right taxDue (by decide +kernel : 2 ≤ 10)
  have h3 : 2 * taxDue ≤ max 5000 (10 * taxDue) := Nat.le_trans h2 (Statutes.z_le_max_right 5000 _)
  exact z_and_intro (decide_eq_true h1) (decide_eq_true h3)

/-- s. 87: admissibility of a Chapter V tax appeal.
* (a) Brought within `30` days of the trigger (authentication of the assessment list, final
  amendment, receipt of notice of assessment, or presentation of the first bill). The time
  needed to obtain a copy of the relevant entries (`copyDays`) is excluded **only** for an
  appeal against a tax assessed on annual rental value, counted from authentication of the
  assessment list (`annualValueListAppeal`); for other taxes `copyDays` is ignored. The proviso
  lets the appellate authority admit a late appeal for sufficient cause.
* (b) The amount in dispute has been **deposited in the office of the Board**
  (`depositedInBoardOfficeAmount`). -/
def cantonmentTaxAppealAdmissible
    (annualValueListAppeal : Bool)
    (triggerDay appealDay copyDays : Nat)
    (sufficientCauseCondoned : Bool)
    (disputedAmount depositedInBoardOfficeAmount : Nat) : Bool :=
  (timelyWithLimitationAct triggerDay appealDay (if annualValueListAppeal then copyDays else 0)
      cantonmentTaxAppealDays ||
    (decide (triggerDay ≤ appealDay) && sufficientCauseCondoned)) &&
  decide (disputedAmount ≤ depositedInBoardOfficeAmount)

/-- **Mandatory pre-deposit under s. 87(b):** without depositing the full disputed amount, even
a timely tax appeal cannot be heard or determined. -/
theorem cantonment_tax_appeal_requires_deposit
    {t a c disp dep : Nat} (av cond : Bool) (hshort : dep < disp) :
    cantonmentTaxAppealAdmissible av t a c cond disp dep = false :=
  z_and_false_right _ (decide_eq_false (Nat.not_le_of_gt hshort))

/-- s. 91(1) + s. 92(1): earliest day a distress/sealing warrant may issue is after `30` days
from bill presentation plus `30` days from demand service (`60` days minimum combined). -/
def cantonmentWarrantEarliestEligible (billDay demandDay warrantDay : Nat) : Bool :=
  afterWait billDay demandDay cantonmentTaxBillGraceDays &&
  afterWait demandDay warrantDay cantonmentTaxDemandGraceDays

/-- **Combined 60-day recovery floor (ss. 91–92):** no warrant may validly issue fewer than
`60` days after presentation of the bill (absent s. 95 imminent-removal proceedings). -/
theorem cantonment_warrant_min_60_days {bill demand warrant : Nat}
    (h : cantonmentWarrantEarliestEligible bill demand warrant = true) :
    bill + 60 ≤ warrant := by
  have h1 : bill + 30 ≤ demand := of_decide_eq_true (z_and_left h)
  have h2 : demand + 30 ≤ warrant := of_decide_eq_true (z_and_right h)
  have h3 : (bill + 30) + 30 ≤ demand + 30 := Nat.add_le_add_right h1 30
  have h4 : bill + 60 = (bill + 30) + 30 := by
    rw [Nat.add_assoc]
  rw [h4]
  exact Nat.le_trans h3 h2

/-- s. 92(3): after due process of law the executive officer may request the State Bank of
Pakistan to attach or seize a defaulter's bank account, whatever the amount; that request is not
modeled here. The `> Rs. 100,000` threshold governs what follows: where the default exceeds
it, the default **shall** be made good from the account, or the account remains seized until
the default is cleared. `attachedAfterDueProcess` records a due-process attachment request. -/
def cantonmentBankAccountMakeGoodApplies (attachedAfterDueProcess : Bool) (defaultRs : Nat) : Bool :=
  attachedAfterDueProcess && decide (cantonmentBankSeizureThresholdRs < defaultRs)

/-- **Chapter V tax boundary checks:** the `30`-day objection clock; `60`-day vacancy
remission, its written-notice condition and the s. 76 proviso / s. 78 exclusions; copy-time
exclusion available only for appeals against annual-value assessment-list entries; the s. 87(b)
deposit condition; and the s. 92(3) `> Rs. 100,000` make-good rule after due-process SBP
attachment. -/
theorem cantonment_tax_boundaries :
    cantonmentTaxObjectionTimely 10 40 = true ∧
    cantonmentTaxObjectionTimely 10 41 = false ∧
    cantonmentVacancyRemissionEligible 59 true false = false ∧
    cantonmentVacancyRemissionEligible 60 true false = true ∧
    cantonmentVacancyRemissionEligible 60 false false = false ∧
    cantonmentVacancyRemissionEligible 365 true true = false ∧
    cantonmentTaxAppealAdmissible true 10 45 5 false 5000 5000 = true ∧
    cantonmentTaxAppealAdmissible false 10 45 5 false 5000 5000 = false ∧
    cantonmentTaxAppealAdmissible false 10 40 5 false 5000 5000 = true ∧
    cantonmentTaxAppealAdmissible true 10 45 5 false 5000 4999 = false ∧
    cantonmentBankAccountMakeGoodApplies true 100000 = false ∧
    cantonmentBankAccountMakeGoodApplies true 100001 = true ∧
    cantonmentBankAccountMakeGoodApplies false 100001 = false := by
  decide +kernel

/-! ### 1.5 Building-Sanction Clocks & Penalties (ss. 179A, 181, 182, 183, 183A, 184) -/

def cantonmentMeoReportText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 181(3)"
    pdfFile := cantonmentsPdf
    pdfPage := 92
    verbatim := "(3) The Board before sanctioning the erection or re-erection of a building on land which is under the management of the Military Estates Officer, shall refer the application to the Military Estates Officer for ascertaining whether there is any objection on the part of Government to such erection or re­erection ; and the Military Estates Officer shall return the application together with his report thereon to the Board within thirty days after it has been received by him." }

def cantonmentDeemedSanctionAndLapseText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 181(6), 182(2) proviso, 183 & 183A"
    pdfFile := cantonmentsPdf
    pdfPage := 93
    verbatim := "(6) Where the Board neglects or omits, for one month after the receipt of a valid notice, to make and to deliver to the person who has given the notice any order of any nature specified in this section, and such person thereafter by a written communication sent by registered post to the Board calls the attention of the Board to the neglect or omission, then, if such neglect or omission continues for a further period of fifteen days from the date of such communication the Board shall be deemed to have given sanction to the erection or re‑erection, as the case may be, unconditionally: Provided that, in any case to which the provisions of sub‑section (3) apply, the period of one month herein specified shall be reckoned from the date on which the Board has received the report referred to in that sub‑section. | Provided that the Board shall not be liable to make any compensation in respect of the prohibition of the re‑erection of any building which for a period of three years or more immediately preceding such refusal has not been in existence or has been unfit for human habitation. | 183. Lapse of sanction. Every sanction for the erection or re‑erection of a building given or deemed to have been given by the Board as hereinbefore provided shall be available for one year from the date on which it is given, and, if the building so sanctioned is not begun by the person who has obtained the sanction or some one lawfully claiming under him within that period, it shall not thereafter be begun unless the Board on application made therefor has allowed an extension of that period. | 183A. Period for completion of building. | Provided that not more than two such extensions shall be allowed by the Board in any case." }

def cantonmentIllegalBuildingText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 184 (as amended by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 94
    verbatim := "184. Illegal erection and re-erection. Whoever begins, continues or completes the erection or re‑erection of a building__ (a) without having given a valid notice as required by sections 179 and 180, or before the building has been sanctioned or is deemed to have been sanctioned, or (b) without complying with any direction made under sub‑section (1) of section 181, or (c) when sanction has been refused, or has ceased to be available, or has been suspended by the Competent Authority, under clause (b) of sub‑section (1) of section 52, shall be punishable with fine which may extend to fifty thousand rupees." }

/-- Exact Chapter XI building clocks and ceilings. -/
def cantonmentMeoReportDays : Nat := 30
def cantonmentSanctionReminderWaitDays : Nat := 15
def cantonmentSanctionValidityYears : Nat := 1
def cantonmentCompletionMaxExtensions : Nat := 2
def cantonmentNoCompDerelictYears : Nat := 3
def cantonmentIllegalBuildingMaxFineRs : Nat := 50000

/-- s. 181(6) `"one month"` is a **calendar month** (General Clauses Act, 1897, s. 3: a month
reckoned according to the British calendar), not a fixed number of days. `firstMonthDays` is
the number of days in the calendar month running from the clock-start day, which is always
between `28` (a month starting in a non-leap February) and `31` (e.g. a month starting in July). -/
def cantonmentCalendarMonthLengthValid (firstMonthDays : Nat) : Bool :=
  decide (28 ≤ firstMonthDays) && decide (firstMonthDays ≤ 31)

/-- s. 181(6) with proviso: two-stage **deemed unconditional building sanction**.
The initial one-month neglect clock starts on `clockStartDay` (receipt of the valid notice, or
receipt of the MEO report if s. 181(3) applies) and runs for one calendar month of
`firstMonthDays` days (see `cantonmentCalendarMonthLengthValid`). Only *after* that month
expires may the applicant send a registered-post reminder, and only *after* `15` further days
of continued neglect does deemed unconditional sanction arise. -/
def cantonmentDeemedBuildingSanction
    (validNoticeGiven : Bool)
    (firstMonthDays : Nat)
    (clockStartDay reminderSentDay checkDay : Nat)
    (registeredPostReminder : Bool)
    (orderDeliveredByBoard : Bool) : Bool :=
  validNoticeGiven &&
  cantonmentCalendarMonthLengthValid firstMonthDays &&
  (!orderDeliveredByBoard) &&
  registeredPostReminder &&
  afterWait clockStartDay reminderSentDay firstMonthDays &&
  afterWait reminderSentDay checkDay cantonmentSanctionReminderWaitDays

/-- **Floor for deemed building sanction (s. 181(6)):** deemed sanction requires a valid notice,
a registered-post reminder, and no order from the Board, and it never accrues before
`clockStartDay + firstMonthDays + 15`. Because a calendar month has at least `28` days, it
never accrues fewer than `28 + 15 = 43` days after the clock start. -/
theorem cantonment_deemed_sanction_min_43_days
    {v reg ord : Bool} {m s rem chk : Nat}
    (h : cantonmentDeemedBuildingSanction v m s rem chk reg ord = true) :
    v = true ∧ ord = false ∧ reg = true ∧ s + m + 15 ≤ chk ∧ s + 43 ≤ chk := by
  have h1 := z_and_left h
  have h2 := z_and_right h
  have h3 := z_and_left h1
  have h4 := z_and_right h1
  have h5 := z_and_left h3
  have h6 := z_and_right h3
  have h7 := z_and_left h5
  have h8 := z_and_right h5
  have hv := z_and_left h7
  have hlen := z_and_right h7
  have hord : ord = false := by cases ord <;> first | rfl | exact Bool.noConfusion h8
  have h28 : 28 ≤ m := of_decide_eq_true (z_and_left hlen)
  have hw1 : s + m ≤ rem := of_decide_eq_true h4
  have hw2 : rem + 15 ≤ chk := of_decide_eq_true h2
  have hfull : s + m + 15 ≤ chk := Nat.le_trans (Nat.add_le_add_right hw1 15) hw2
  have hmin : s + 28 + 15 ≤ s + m + 15 :=
    Nat.add_le_add_right (Nat.add_le_add_left h28 s) 15
  have hsum : s + 43 = s + 28 + 15 := by rw [Nat.add_assoc]
  refine ⟨hv, hord, h6, hfull, ?_⟩
  rw [hsum]
  exact Nat.le_trans hmin hfull

/-- **Earliest deemed sanction lies between `43` and `46` days (s. 181(6)):** for every valid
calendar-month length, sending the reminder the day the month expires and waiting exactly
`15` days yields deemed sanction, and that earliest date is `43`–`46` days after the clock
start (`28 + 15` for a non-leap February, `31 + 15` for e.g. July). -/
theorem cantonment_deemed_sanction_earliest_43_to_46 {m : Nat} (s : Nat)
    (hm : cantonmentCalendarMonthLengthValid m = true) :
    cantonmentDeemedBuildingSanction true m s (s + m) (s + m + 15) true false = true ∧
    43 ≤ m + 15 ∧ m + 15 ≤ 46 := by
  have h28 : 28 ≤ m := of_decide_eq_true (z_and_left hm)
  have h31 : m ≤ 31 := of_decide_eq_true (z_and_right hm)
  have hw1 : afterWait s (s + m) m = true := decide_eq_true (Nat.le_refl _)
  have hw2 : afterWait (s + m) (s + m + 15) cantonmentSanctionReminderWaitDays = true :=
    decide_eq_true (Nat.le_refl _)
  refine ⟨?_, Nat.add_le_add_right h28 15, Nat.add_le_add_right h31 15⟩
  exact z_and_intro (z_and_intro (z_and_intro (z_and_intro (z_and_intro rfl hm) rfl) rfl) hw1) hw2

/-- s. 183A proviso: Board may grant at most `2` extensions of the completion period. -/
def cantonmentCompletionExtensionAllowed (priorExtensionsGranted : Nat) : Bool :=
  decide (priorExtensionsGranted < cantonmentCompletionMaxExtensions)

/-- **Calendar-month boundaries for s. 181(6) and the s. 183A extension cap:** a month starting
in a non-leap February (`28` days) allows deemed sanction on day `43` but not day `42`; a month
starting in July (`31` days) does not allow a reminder on day `30`, and allows deemed sanction
on day `46`; a `30`-day month gives day `45`; an impossible month length (`27`) is rejected;
no sanction arises without the registered-post reminder or after a Board order; and at most
`2` completion extensions are allowed. -/
theorem cantonment_building_sanction_boundaries :
    cantonmentDeemedBuildingSanction true 28 0 28 43 true false = true ∧
    cantonmentDeemedBuildingSanction true 28 0 28 42 true false = false ∧
    cantonmentDeemedBuildingSanction true 31 0 30 46 true false = false ∧
    cantonmentDeemedBuildingSanction true 31 0 31 46 true false = true ∧
    cantonmentDeemedBuildingSanction true 30 0 30 45 true false = true ∧
    cantonmentDeemedBuildingSanction true 30 0 29 45 true false = false ∧
    cantonmentDeemedBuildingSanction true 27 0 27 42 true false = false ∧
    cantonmentDeemedBuildingSanction true 30 0 30 45 false false = false ∧
    cantonmentDeemedBuildingSanction true 30 0 30 45 true true = false ∧
    cantonmentCompletionExtensionAllowed 0 = true ∧
    cantonmentCompletionExtensionAllowed 1 = true ∧
    cantonmentCompletionExtensionAllowed 2 = false := by
  decide +kernel

/-! ### 1.6 Prosecution Bar, `s. 273` Suit Notice & Limitation, and Schedule V Appeals (ss. 271, 273, 274, 277) -/

def cantonmentLimitationAndSuitNoticeText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Sections 271, 273(1) (full), (3), (4) & 274(1)-(3)"
    pdfFile := cantonmentsPdf
    pdfPage := 123
    verbatim := "271. Limitation for prosecution. No Court shall try any person for an offence made punishable by or under this Act, after the expiry of six months from the date of the commission of the offence, unless complaint in respect of the offence has been made to a Magistrate within the six months aforesaid. | 273. Notice to be given of suits. (1) No suit shall be instituted against any Board or against any member of a Board, or against any officer or servant of a Board, in respect of any act done, or purporting to have been done, in pursuance of this Act or of any rule or bye-law made thereunder, until the expiration of two months after notice in writing has been left at the office of the Board, and, in the case of such member officer or servant, unless notice in writing has also been delivered to him or left at his office or place of abode, and unless such notice states explicitly the cause of action, the nature of the relief sought, the amount of compensation claimed, and the name and place of abode of the intending plaintiff, and unless the plaint contains a statement that such notice has been so delivered or left. | (3) No suit, such as is described in sub‑section (1), shall, unless it is an action for the recovery of immoveable property or for a declaration of title thereto, be instituted after the expiry of six months from the date on which the cause of action arises. (4) Nothing in sub‑section (1) shall be deemed to apply to a suit in which the only relief claimed is an injunction of which the object would be defeated by the giving of the notice or the postponement of the institution of the suit or proceeding. | 274. Appeals from executive orders. (1) Any person aggrieved by any order described in the second column of Schedule V may appeal to the authority specified in that behalf in the third column thereof. (2) No such appeal shall be admitted if it is made after the expiry of the period specified in that behalf in the fourth column of the said Schedule. (3) The period specified as aforesaid shall be computed in accordance with the provisions of the Limitation Act, 1908 (IX of 1908), with respect to the computation of periods of limitation thereunder." }

def cantonmentRevisionText : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Section 277(1) (as amended by Act XLVII of 2023)"
    pdfFile := cantonmentsPdf
    pdfPage := 124
    verbatim := "(1) Where an appeal from an order made by the Board has been disposed of by the Regional Director either party to the proceedings may, within thirty days from the date thereof, apply, through the Competent Authority to the Director General, or to such authority as the secretary administrative division may appoint in this behalf, for a revision of the decision." }

def cantonmentScheduleVP134Text : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Schedule V (Section 126)"
    pdfFile := cantonmentsPdf
    pdfPage := 134
    verbatim := "SCHEDULE V. (See section 274.) APPEALS FROM ORDERS. | 126 | Thirty days from service of notice." }

def cantonmentScheduleVP135Text : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Schedule V (Sections 134, 140, 176, 181)"
    pdfFile := cantonmentsPdf
    pdfPage := 135
    verbatim := "134 | Thirty days from service of notice. | 140 | Thirty days from service of notice. | 176 | Thirty days from service of notice. | 181 | Thirty days from the date on which the refusal shall have been communicated to the person applying for sanctions." }

def cantonmentScheduleVP136Text : StatutoryText :=
  { act := "Cantonments Act, 1924 (Act No. II of 1924)"
    citation := "Schedule V (Sections 185, 188, 206, 238)"
    pdfFile := cantonmentsPdf
    pdfPage := 136
    verbatim := "185 | Thirty days from service of notice. | 188 | Thirty days from service of notice. | 206 | Twenty-one days from service of notice. | 238 | Thirty days from service of notice." }

/-- Exact Chapter XV limitation & notice periods (in months / days). -/
def cantonmentProsecutionLimitMonths : Nat := 6
def cantonmentSuitNoticeMonths : Nat := 2
def cantonmentSuitLimitationMonths : Nat := 6
def cantonmentRevisionDays : Nat := 30

/-- s. 271: prosecution barred after `6` months unless complaint made to Magistrate within `6` months. -/
def cantonmentProsecutionTimely (offenceMonth complaintMonth : Nat) : Bool :=
  timelyAfter offenceMonth complaintMonth cantonmentProsecutionLimitMonths

/-- s. 273(1) notice formalities. A valid notice must (i) be left at the office of the Board;
(ii) where the defendant is a member, officer or servant, ALSO be delivered to him or left at
his office or place of abode; (iii) state explicitly the cause of action, the nature of the
relief sought, the amount of compensation claimed, and the name and place of abode of the
intending plaintiff; and (iv) the plaint must state that the notice was so delivered or left. -/
def cantonmentS273NoticeValid
    (leftAtBoardOffice : Bool)
    (defendantIsMemberOfficerOrServant deliveredToDefendantOrLeftAtOfficeOrAbode : Bool)
    (statesCauseReliefCompensationAndPlaintiff : Bool)
    (plaintStatesNoticeDeliveredOrLeft : Bool) : Bool :=
  leftAtBoardOffice &&
  ((!defendantIsMemberOfficerOrServant) || deliveredToDefendantOrLeftAtOfficeOrAbode) &&
  statesCauseReliefCompensationAndPlaintiff &&
  plaintStatesNoticeDeliveredOrLeft

/-- **Facial text of s. 273(1), (3), (4) only** (in months) for suits against a Cantonment
Board, member, officer, or servant. `noticeValid` is the output of `cantonmentS273NoticeValid`.
* Under s. 273(1), `2` months must expire after written notice unless s. 273(4) applies (suit
  seeking **only** an injunction whose object would be defeated by notice/postponement).
* Under s. 273(3), read on its face, the suit must be instituted within `6` months of cause of
  action unless it is for recovery of immovable property or declaration of title thereto.
This predicate does NOT apply Limitation Act, 1908 s. 15(2); a court computing limitation
uses `cantonmentSuitMaintainableWithLimitationAct` instead. -/
def cantonmentSuitMaintainableS273
    (accrualMonth noticeMonth suitMonth : Nat)
    (noticeValid : Bool)
    (immovablePropertyOrTitleSuit : Bool)
    (urgentInjunctionOnlySuit : Bool) : Bool :=
  decide (accrualMonth ≤ suitMonth) &&
  (urgentInjunctionOnlySuit ||
    (noticeValid && decide (accrualMonth ≤ noticeMonth) &&
      afterWait noticeMonth suitMonth cantonmentSuitNoticeMonths)) &&
  (immovablePropertyOrTitleSuit ||
    timelyAfter accrualMonth suitMonth cantonmentSuitLimitationMonths)

/-- Limitation Act, 1908 s. 15(2), applied to the s. 273(3) period through s. 29(2)(a) (s. 273
contains no express exclusion of s. 15): where a valid s. 273(1) notice was given, the `2`-month
notice period is excluded when computing the `6`-month period. -/
def cantonmentS273ExcludedNoticeMonths (noticeValid : Bool) : Nat :=
  if noticeValid then cantonmentSuitNoticeMonths else 0

/-- s. 273 as a court computes limitation: identical to `cantonmentSuitMaintainableS273` except
that the 6-month s. 273(3) period is extended by the notice period excluded under Limitation
Act s. 15(2). With valid notice served at accrual, the last timely month is month `8`. -/
def cantonmentSuitMaintainableWithLimitationAct
    (accrualMonth noticeMonth suitMonth : Nat)
    (noticeValid : Bool)
    (immovablePropertyOrTitleSuit : Bool)
    (urgentInjunctionOnlySuit : Bool) : Bool :=
  decide (accrualMonth ≤ suitMonth) &&
  (urgentInjunctionOnlySuit ||
    (noticeValid && decide (accrualMonth ≤ noticeMonth) &&
      afterWait noticeMonth suitMonth cantonmentSuitNoticeMonths)) &&
  (immovablePropertyOrTitleSuit ||
    timelyAfter accrualMonth suitMonth
      (cantonmentSuitLimitationMonths + cantonmentS273ExcludedNoticeMonths noticeValid))

/-- **Facial s. 273 ordinary-suit window:** for an ordinary damages/non-title,
non-urgent-injunction suit, the *facial* predicate requires BOTH `noticeMonth + 2 ≤ suitMonth`
AND `suitMonth - accrualMonth ≤ 6`. This is the s. 273(3) text alone; once Limitation Act
s. 15(2) excludes the notice period, the ceiling becomes `8` months (see
`cantonment_s273_limitation_act_s15_exclusion`). -/
theorem cantonment_s273_ordinary_suit_window {acc notc suit : Nat}
    (h : cantonmentSuitMaintainableS273 acc notc suit true false false = true) :
    acc ≤ notc ∧ notc + 2 ≤ suit ∧ suit - acc ≤ 6 := by
  have h1 := z_and_left h
  have hlim := z_and_right h
  have hnotc := z_and_right h1
  have hnotc_l := z_and_left hnotc
  have hwait := z_and_right hnotc
  exact ⟨of_decide_eq_true (z_and_right hnotc_l),
         of_decide_eq_true hwait,
         of_decide_eq_true (z_and_right hlim)⟩

/-- **s. 273(1)–(4) on its face:** an urgent injunction-only suit needs no 2-month notice; an
ordinary suit with notice at accrual is facially timely in months `2`–`6` and not in month
`7`; an immovable-property recovery or title-declaration suit is exempt from the 6-month bar
(but still needs the 2-month notice). -/
theorem cantonment_s273_carveouts :
    cantonmentSuitMaintainableS273 0 0 0 false false true = true ∧
    cantonmentSuitMaintainableS273 0 0 1 true false false = false ∧
    cantonmentSuitMaintainableS273 0 0 2 true false false = true ∧
    cantonmentSuitMaintainableS273 0 0 6 true false false = true ∧
    cantonmentSuitMaintainableS273 0 0 7 true false false = false ∧
    cantonmentSuitMaintainableS273 0 0 24 true true false = true ∧
    cantonmentSuitMaintainableS273 0 0 1 true true false = false := by
  decide +kernel

def limitationActS15Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act No. IX of 1908)"
    citation := "Section 15(2)"
    pdfFile := limitationActPdf
    pdfPage := 8
    verbatim := "(2) In computing the period of limitation prescribed for any suit of which notice has been given in accordance with the requirements of any enactment for the time being in force, the period of such notice shall be excluded." }

def limitationActS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act No. IX of 1908)"
    citation := "Section 29(2)(a)"
    pdfFile := limitationActPdf
    pdfPage := 13
    verbatim := "Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law | the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and" }

/-- **s. 273(1) notice formalities:** notice left only at the Board office suffices against the
Board itself but not against a member/officer/servant who was not personally served; missing
particulars or a plaint silent about service invalidates the notice. -/
theorem cantonment_s273_notice_formalities :
    cantonmentS273NoticeValid true false false true true = true ∧
    cantonmentS273NoticeValid true true false true true = false ∧
    cantonmentS273NoticeValid true true true true true = true ∧
    cantonmentS273NoticeValid true false false false true = false ∧
    cantonmentS273NoticeValid true false false true false = false ∧
    cantonmentS273NoticeValid false false false true true = false := by
  decide +kernel

/-- **Limitation Act s. 15(2) exclusion of the s. 273(1) notice period:** with valid notice
served at accrual (month `0`), a suit in month `7` is barred on the facial text of s. 273(3)
but timely once the `2`-month notice period is excluded; month `8` is the last timely month and
month `9` is barred. Without valid notice no period is excluded. -/
theorem cantonment_s273_limitation_act_s15_exclusion :
    cantonmentSuitMaintainableS273 0 0 7 true false false = false ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 7 true false false = true ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 8 true false false = true ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 9 true false false = false ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 1 true false false = false ∧
    cantonmentS273ExcludedNoticeMonths false = 0 ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 0 false false true = true ∧
    cantonmentSuitMaintainableWithLimitationAct 0 0 7 false false true = false := by
  decide +kernel

/-- All nine active executive-order heads in Schedule V (verified verbatim in `-raw` & `-layout`). -/
inductive CantonmentScheduleVHead where
  | s126RepairOrRemove
  | s134DrainOrFillWater
  | s140SanitaryRepair
  | s176MedicalExpulsion
  | s181BuildingRefusal
  | s185AlterOrDemolish
  | s188BuildingOverDrain
  | s206SlaughterHouseRestriction
  | s238DisorderlyPersonExpulsion
  deriving DecidableEq, Repr

/-- Exact appeal period (in days) under Schedule V (read with s. 274(2)-(3) Limitation Act
overlay): `21` days solely for s. 206 (slaughter-house restriction), `30` days for all other
eight Schedule V heads (including s. 181 building refusal and s. 238 disorderly-person expulsion). -/
def cantonmentScheduleVAppealDays : CantonmentScheduleVHead → Nat
  | .s206SlaughterHouseRestriction => 21
  | _                              => 30

/-- s. 274(2)-(3): admissibility of a Schedule V appeal with Limitation Act, 1908 computation. -/
def cantonmentScheduleVAppealTimely
    (head : CantonmentScheduleVHead) (triggerDay appealDay excludedDays : Nat) : Bool :=
  timelyWithLimitationAct triggerDay appealDay excludedDays (cantonmentScheduleVAppealDays head)

/-- **Schedule V anomaly verified:** s. 206 carries the uniquely shorter `21`-day window,
strictly shorter than every other Schedule V executive-order appeal (`30` days). -/
theorem cantonment_schedule_v_days :
    cantonmentScheduleVAppealDays .s206SlaughterHouseRestriction = 21 ∧
    cantonmentScheduleVAppealDays .s181BuildingRefusal = 30 ∧
    cantonmentScheduleVAppealDays .s238DisorderlyPersonExpulsion = 30 ∧
    cantonmentScheduleVAppealTimely .s206SlaughterHouseRestriction 0 21 0 = true ∧
    cantonmentScheduleVAppealTimely .s206SlaughterHouseRestriction 0 22 0 = false ∧
    cantonmentScheduleVAppealTimely .s238DisorderlyPersonExpulsion 0 30 0 = true ∧
    cantonmentScheduleVAppealTimely .s238DisorderlyPersonExpulsion 0 31 0 = false := by
  decide +kernel

/-! ## 2. Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)

Verified against `administrator2cd0fb199558bc5fb239d66d51d21e27-cfcb2b8ead4e.pdf` (updated
through Act XXXV of 2016, Act VIII of 2023, and Act XVIII of 2024; **ICT territorial extent
only**).

**Key primary-source findings recorded here:**
* **Union Councils:** Act VIII of 2023 fixed `125` Union Councils (`s. 6(1)`). Act XVIII of 2024
  delimited each UC into `9` wards (`s. 7(2)`) and restructured `s. 11` and `s. 15`: voters
  directly elect `9` general members; those `9` elect `4` reserved members (`1` woman, `1`
  peasant/worker/businessman/technocrat, `1` youth, `1` non-Muslim), forming a `13`-member
  electoral college that elects Chairman and Vice-Chairman *from among themselves* (`s. 15(3)`).
  Thus `s. 11` lists `15` seat labels (`2` offices + `9` general + `4` reserved) while `s. 15(3)`
  draws the two offices from inside the `13` seats.
* **No statutory numeric quorum or general municipal appeal clock:** `s. 83(3)` refers to
  `"subject to quorum"` without specifying a number or fraction (`s. 66(1)` and `s. 67(1)` leave
  meeting procedure to rules/bye-laws), and `s. 116` leaves municipal appeal clocks `"within such
  time as may be prescribed"`.
* **Youth candidate age:** Act XXXV of 2016 omitted the `21`-year floor from `s. 2(1)(eee)`, so
  youth candidates are enrolled voters (`≥ 18` under `s. 19(1)(b)`) who are `< 25`, while all
  other candidates must be `≥ 25` (`s. 25(1)(b)`).
* **Drafting glitches in the official PDF:** `s. 108(4)` cross-references `"section 103"` for
  `s. 105(2)(c)`, and Seventh Schedule (p. 63) is a blank page. (The Fifth Schedule does print
  Part-III, on p. 58: see `ictLgFifthSchPartIIIText`.) -/

/-! ### 2.1 Union Councils & Metropolitan Corporation Composition (ss. 4, 6, 7, 11, 12, 15) -/

def ictLgUcCountAndBoundaryText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 4(3) & 6(1) (s. 6(1) substituted by Act VIII of 2023, s. 2)"
    pdfFile := ictLgPdf
    pdfPage := 12
    verbatim := "(3) Any two or more adjoining Union Councils within Islamabad Capital Territory may, after inviting public objections through a resolution passed by two-third majority of the total membership of each of the Union Councils, make a proposal to the Government for a change in their respective boundaries | 6. Local Government and Delimitation.— (1) There shall be one hundred and twenty-five Union Councils within the Islamabad Capital Territory under this Act." }

def ictLgWardsText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 7(2) (as substituted by Act XVIII of 2024, s. 2)"
    pdfFile := ictLgPdf
    pdfPage := 13
    verbatim := "(2) The Election Commission shall delimit Union Council into nine wards for the election of members on general seats." }

def ictLgUcAndMcCompositionText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 11 (substituted by Act XVIII of 2024, s. 3) & 12(1) (amended by Act XXXV of 2016)"
    pdfFile := ictLgPdf
    pdfPage := 14
    verbatim := "11. Union Council.—A Union Council shall consist of the following members elected under Chapter-V:— (i) Chairman and Vice-Chairman, as joint candidates; (ii) nine general members; (iii) one woman; (iv) one peasant or worker or businessman or technocrat; (v) one youth member; and (vi) one non-Muslim. | 12. Metropolitan Corporation.—(1) The Metropolitan Corporation shall consist of the following members elected under Chapter V,— (i) Mayor and three Deputy Mayors, as joint candidates; (ii) Chairmen of all Union Councils; (iii) women; (iv) peasants/workers; (v) technocrats; (vi) youth members; and (vii) non-Muslims." }

def ictLgMcQuotasAndUcElectionText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 12(2)-(3) & 15(1)-(3) (s. 15 substituted by Act XVIII of 2024, s. 5)"
    pdfFile := ictLgPdf
    pdfPage := 15
    verbatim := "(2) The number of women should not be less than 33 per cent, peasants/workers not less than 5 per cent, non-Muslims not less than 5 per cent, youth not less 5 per cent each and technocrat not less than 2 per cent. The numbers shall be computed by the government accordingly through a notification issued from time to time. | 15. Election, of the members of the Union Councils.—(1) All nine general members of each Union Council shall be directly elected by the voters registered in the concerned Union Council. (2) Save as otherwise provided, in the first meeting of the Union Council to be convened and presided over by the Secretary of the Union Council and to the exclusion of any other business, the general members of the Union Council shall elect through secret ballot one women, one peasant or worker or businessman or technocrat, one youth member and one non-Muslim member mentioned at serial number (iii) to (vi) of section 11 of this Act: | (3) After the completion of the process of the election under sub-section (2), the Secretary of the Union Council shall convene and preside meeting of the Union Council to elect a Chairman and Vice-Chairman as joint candidate from members mentioned at serial number (ii) to (vi) of section 11 of this Act:" }

/-- Exact UC and MC structural counts under ss. 6(1), 7(2), 11, 12, and 15. -/
def ictLgUnionCouncilCount : Nat := 125
def ictLgWardsPerUc : Nat := 9
def ictLgUcGeneralSeats : Nat := 9
def ictLgUcReservedSeats : Nat := 4  -- 1 woman + 1 peasant/worker/businessman/technocrat + 1 youth + 1 non-Muslim
def ictLgUcElectoralCollegeSeats : Nat := ictLgUcGeneralSeats + ictLgUcReservedSeats  -- 13
def ictLgUcOfficeLabels : Nat := 2   -- Chairman + Vice-Chairman (elected from the 13 under s. 15(3))
def ictLgUcListedSeatCategories : Nat := ictLgUcOfficeLabels + ictLgUcElectoralCollegeSeats -- 15
def ictLgMcDeputyMayors : Nat := 3
def ictLgMcExecutiveTicket : Nat := 1 + ictLgMcDeputyMayors -- Mayor + 3 Deputy Mayors = 4

/-- s. 12(2): minimum reserved-seat percentages in the Metropolitan Corporation. -/
def ictLgMcWomenMinPct : Nat := 33
def ictLgMcPeasantsWorkersMinPct : Nat := 5
def ictLgMcNonMuslimsMinPct : Nat := 5
def ictLgMcYouthMinPct : Nat := 5
def ictLgMcTechnocratsMinPct : Nat := 2

/-- s. 12(2): cross-multiplied reserved-seat compliance test against a base count `baseMembers`.
**Modeling choice, not statutory text:** s. 12(2) gives only percentages; it does not say of
what total they are computed, and it delegates the computation to the Federal Government
(`"The numbers shall be computed by the government accordingly through a notification"`). This
file uses the UC Chairmen of s. 12(1)(ii) as `baseMembers`. A notification could instead use
the whole Corporation, including the reserved seats themselves, which yields larger numbers
(see `ictLg_composition_and_125_uc_minimums`). -/
def ictLgMcReservedCompliant
    (baseMembers women peasantsWorkers nonMuslims youth technocrats : Nat) : Bool :=
  atLeastFraction ictLgMcWomenMinPct 100 women baseMembers &&
  atLeastFraction ictLgMcPeasantsWorkersMinPct 100 peasantsWorkers baseMembers &&
  atLeastFraction ictLgMcNonMuslimsMinPct 100 nonMuslims baseMembers &&
  atLeastFraction ictLgMcYouthMinPct 100 youth baseMembers &&
  atLeastFraction ictLgMcTechnocratsMinPct 100 technocrats baseMembers

/-- **Aggregate 50% reserved-seat floor in the Metropolitan Corporation (s. 12(2)):**
the five statutory minimum percentages sum to `33 + 5 + 5 + 5 + 2 = 50%`, so any compliant
allocation yields `2 * totalReserved ≥ baseMembers`! -/
theorem ictLg_mc_reserved_floor_at_least_half
    {base w pw nm y t : Nat}
    (h : ictLgMcReservedCompliant base w pw nm y t = true) :
    50 * base ≤ 100 * (w + pw + nm + y + t) := by
  have h1234 := z_and_left h
  have ht := (atLeastFraction_sound (z_and_right h)).2.2
  have h123 := z_and_left h1234
  have hy := (atLeastFraction_sound (z_and_right h1234)).2.2
  have h12 := z_and_left h123
  have hnm := (atLeastFraction_sound (z_and_right h123)).2.2
  have hw := (atLeastFraction_sound (z_and_left h12)).2.2
  have hpw := (atLeastFraction_sound (z_and_right h12)).2.2
  have hs1 : 33 * base + 5 * base ≤ 100 * w + 100 * pw := Nat.add_le_add hw hpw
  have hs2 : (33 * base + 5 * base) + 5 * base ≤ (100 * w + 100 * pw) + 100 * nm :=
    Nat.add_le_add hs1 hnm
  have hs3 : ((33 * base + 5 * base) + 5 * base) + 5 * base ≤
      ((100 * w + 100 * pw) + 100 * nm) + 100 * y := Nat.add_le_add hs2 hy
  have hs4 : (((33 * base + 5 * base) + 5 * base) + 5 * base) + 2 * base ≤
      (((100 * w + 100 * pw) + 100 * nm) + 100 * y) + 100 * t := Nat.add_le_add hs3 ht
  have hlhs : 50 * base = (((33 * base + 5 * base) + 5 * base) + 5 * base) + 2 * base := by
    rw [← Statutes.z_add_mul, ← Statutes.z_add_mul, ← Statutes.z_add_mul, ← Statutes.z_add_mul]
  have hrhs : 100 * (w + pw + nm + y + t) =
      (((100 * w + 100 * pw) + 100 * nm) + 100 * y) + 100 * t := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [hlhs, hrhs]
  exact hs4

/-- **UC structure and reserved-seat minimums on the Chairmen-only base (modeling choice):**
with `125` UC Chairmen as the base, the smallest integers meeting s. 12(2) are `42` women, `7`
peasants/workers, `7` non-Muslims, `7` youth, and `3` technocrats (`66` reserved seats). On a
base that also counts those `66` reserved seats (`125 + 66 = 191`), `42` women is only `≈ 22%`
and fails the `33%` floor, so the numbers depend on the denominator the Government's
notification adopts. -/
theorem ictLg_composition_and_125_uc_minimums :
    ictLgUcElectoralCollegeSeats = 13 ∧
    ictLgUcListedSeatCategories = 15 ∧
    ictLgMcExecutiveTicket = 4 ∧
    ictLgMcReservedCompliant 125 42 7 7 7 3 = true ∧
    ictLgMcReservedCompliant 125 41 7 7 7 3 = false ∧
    ictLgMcReservedCompliant 125 42 6 7 7 3 = false ∧
    ictLgMcReservedCompliant 125 42 7 7 7 2 = false ∧
    42 + 7 + 7 + 7 + 3 = 66 ∧
    ictLgMcReservedCompliant (125 + 66) 42 7 7 7 3 = false ∧
    100 * 42 / (125 + 66) = 21 := by
  decide +kernel

/-! ### 2.2 Candidate Ages, Definitions, Terms, Vacancies & No-Confidence (ss. 2, 19, 25, 26, 29, 31, 34, 38, 45) -/

def ictLgPeasantTechnocratText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 2(1)(jj), (xx)"
    pdfFile := ictLgPdf
    pdfPage := 10
    verbatim := "(jj) “peasant” means a landless farm worker or, a person, who during the period of five years preceding the year in which the election is held, owningless than five acres of land as sole owner for subsistence living; | (xx) “technocrat” means a person who is the holder of a degree requiring conclusion of at least sixteen years of education recognized by the Higher Education Commission and at least five years of experience in the relevant field;" }

def ictLgYouthDefText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 2(1)(eee) (amended by Act XXXV of 2016, s. 2)"
    pdfFile := ictLgPdf
    pdfPage := 11
    verbatim := "(eee) “youth” means a person who is enrolled as a voter in the respective Union Council and is * less than twenty-five years of age on last day fixed for filing of nomination papers;" }

def ictLgVoterAgeText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 19(1)"
    pdfFile := ictLgPdf
    pdfPage := 16
    verbatim := "19. Electoral rolls.—(1) A person shall be entitled to be enrolled as a voter if he,— (a) is a citizen of Pakistan; (b) is not less than eighteen years of age; and (c) fulfils such other conditions as the Election Commission may specify." }

def ictLgCandidateAgeText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 25(1) (amended by Act XXXV of 2016, s. 11)"
    pdfFile := ictLgPdf
    pdfPage := 17
    verbatim := "25. Qualifications for candidates.—(1) A person shall qualify to be elected as a member or to hold an elected office of a local government, if he,— (a) is a citizen of Pakistan; (b) except the youth, is not less than twenty five years of age on the last day fixed for filing the nomination papers; or (c) is enrolled as a voter in the electoral rolls of the Union Council." }

def ictLgDisqualAndTermText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 26(2)(a) & 29(1)-(2)"
    pdfFile := ictLgPdf
    pdfPage := 18
    verbatim := "he shall stand disqualified from being a candidate for election to any office of a local government for a period of four years; | 29. Term of office.—(1) Subject to the this Act, the term of office of a local government shall be five years commencing on the date on which it holds its first meeting. (2) The first meeting of a local government shall be held not later than thirty days from the day on which the names of its members are notified." }

def ictLgAdminAndVacancyText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 29(3) & 31(1)-(2) (s. 31 amended by Act XXXV of 2016, s. 12)"
    pdfFile := ictLgPdf
    pdfPage := 19
    verbatim := "(3) On the expiry of the term of office of a local government, the Government may appoint an administrator to perform the functions of the local government until the elected local government assumes office which period shall not exceed six months. | 31. Vacancy.—(1) If the office of a Mayor, Deputy Mayor, Chairman or Vice Chairman, or a member indirectly elected on a reserved seat, for any reason, falls vacant during the term of office of a local government, the new Mayor, Deputy Mayor, Chairman, Vice Chairman or member shall be elected in the prescribed manner within forty-five days from the date when such vacancy is notified | (2) All by-election for the vacant seats of members of Union Councils and Reserved Seats of Metropolitan Corporation shall be held once a year on a date or dates fixed by the Election Commission of Pakistan." }

def ictLgNoConfidenceAndTribunalText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 34(1)-(3) & 38(4)"
    pdfFile := ictLgPdf
    pdfPage := 20
    verbatim := "34. Vote of no-confidence.—(1) Subject to this section, a Mayor or Deputy Mayor, shall cease to hold office if a vote of no-confidence is passed against him in the prescribed manner by two-third majority of the total number of members of the local government. (2) A motion of no-confidence shall not be moved before the expiry of one year of his assumption of office as the Mayor or Deputy Mayor. (3) Where a motion of no-confidence against the Mayor or Deputy Mayor, has been moved and fails for want of the requisite majority of votes in a meeting, no similar motion shall be moved against him before the expiry of one year from the date when such motion was moved. | (4) The Election Tribunal shall decide an election petition within one hundred and twenty days from the date of filing of the election petition." }

def ictLgElectionAppealText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 45(1)-(2)"
    pdfFile := ictLgPdf
    pdfPage := 22
    verbatim := "45. Appeal against the orders of Election Tribunal.—(1) Any person aggrieved by a final order of an Election Tribunal may, within thirty days of the communication of such order, prefer an appeal to the Islamabad High Court. (2) The Islamabad High Court shall decide an appeal preferred under sub-section (1) within ninety days." }

/-- Exact numeric ages, terms, and election clocks under ICT LG Act, 2015. -/
def ictLgVoterMinAge : Nat := 18
def ictLgGeneralCandidateMinAge : Nat := 25
def ictLgYouthMaxAgeExclusive : Nat := 25
def ictLgPeasantMaxAcresExclusive : Nat := 5
def ictLgPeasantLookbackYears : Nat := 5
def ictLgTechnocratMinEduYears : Nat := 16
def ictLgTechnocratMinExpYears : Nat := 5
def ictLgDisqualificationYears : Nat := 4
def ictLgTermYears : Nat := 5
def ictLgFirstMeetingMaxDays : Nat := 30
def ictLgAdministratorMaxMonths : Nat := 6
def ictLgOfficeVacancyDays : Nat := 45
def ictLgNoConfidenceCoolingYears : Nat := 1
def ictLgTribunalDisposalDays : Nat := 120
def ictLgIhcAppealDays : Nat := 30
def ictLgIhcDisposalDays : Nat := 90

/-- s. 25(1)(b) read with s. 2(1)(eee) and s. 19(1)(b): candidate age screen.
* General / non-youth candidate: `age ≥ 25`.
* Youth candidate: enrolled voter (`age ≥ 18`) and strictly `< 25` (Act XXXV of 2016 omitted
  the former `21`-year floor). -/
def ictLgCandidateAgeEligible (isYouthSeat : Bool) (age : Nat) : Bool :=
  if isYouthSeat then
    decide (ictLgVoterMinAge ≤ age) && decide (age < ictLgYouthMaxAgeExclusive)
  else
    decide (ictLgGeneralCandidateMinAge ≤ age)

/-- **Disjoint partition of adult candidate ages at 25 (ss. 2(1)(eee), 19(1)(b), 25(1)(b)):**
for any enrolled voter (`age ≥ 18`), `age` is eligible for a youth seat **if and only if** it
is ineligible for a non-youth seat (strict split at `25`). -/
theorem ictLg_youth_and_general_age_partition {age : Nat} (hvoter : 18 ≤ age) :
    ictLgCandidateAgeEligible true age = !(ictLgCandidateAgeEligible false age) := by
  dsimp only [ictLgCandidateAgeEligible, ictLgVoterMinAge, ictLgYouthMaxAgeExclusive,
    ictLgGeneralCandidateMinAge]
  have h18 : decide (18 ≤ age) = true := decide_eq_true hvoter
  rw [h18]
  by_cases h25 : 25 ≤ age
  · have hlt : ¬ (age < 25) := Nat.not_lt_of_ge h25
    rw [decide_eq_true h25, decide_eq_false hlt]; rfl
  · have hlt : age < 25 := Nat.lt_of_not_ge h25
    rw [decide_eq_false h25, decide_eq_true hlt]; rfl

/-- s. 34(1)-(3): validity and success of a no-confidence motion against the Mayor or a Deputy
Mayor — requires `≥ 1` year since assumption of office, `≥ 1` year since any prior failed
motion (if `hasPriorFailedMotion`), AND at least `2/3` of total membership. -/
def ictLgNoConfidenceSucceeds
    (assumedOfficeYear motionYear : Nat)
    (hasPriorFailedMotion : Bool) (priorFailedMotionYear : Nat)
    (votesFor totalMembers : Nat) : Bool :=
  afterWait assumedOfficeYear motionYear ictLgNoConfidenceCoolingYears &&
  ((!hasPriorFailedMotion) ||
    afterWait priorFailedMotionYear motionYear ictLgNoConfidenceCoolingYears) &&
  atLeastFraction 2 3 votesFor totalMembers

/-- s. 45(1): appeal to Islamabad High Court within `30` days of communication of Tribunal's
final order (Limitation Act, 1908 ss. 4 & 12(2) overlays apply in High Court proceedings). -/
def ictLgElectionAppealTimely (commDay appealDay excludedDays : Nat) : Bool :=
  timelyWithLimitationAct commDay appealDay excludedDays ictLgIhcAppealDays

theorem ictLg_age_no_confidence_and_clocks :
    ictLgCandidateAgeEligible true 17 = false ∧
    ictLgCandidateAgeEligible true 18 = true ∧
    ictLgCandidateAgeEligible true 24 = true ∧
    ictLgCandidateAgeEligible true 25 = false ∧
    ictLgCandidateAgeEligible false 24 = false ∧
    ictLgCandidateAgeEligible false 25 = true ∧
    ictLgNoConfidenceSucceeds 2025 2025 false 0 150 191 = false ∧
    ictLgNoConfidenceSucceeds 2025 2026 false 0 127 191 = false ∧
    ictLgNoConfidenceSucceeds 2025 2026 false 0 128 191 = true ∧
    ictLgNoConfidenceSucceeds 2025 2027 true 2027 150 191 = false ∧
    ictLgNoConfidenceSucceeds 2025 2028 true 2027 150 191 = true ∧
    ictLgElectionAppealTimely 10 40 0 = true ∧
    ictLgElectionAppealTimely 10 41 0 = false := by
  decide +kernel

/-! ### 2.3 Meetings, Quorum Absence, Budget Caps, Commission, Boards, RTI & Councils (ss. 66–125) -/

def ictLgMeetingsAndQuorumAbsenceText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 67(1), (3) (see also s. 66(1) p. 27 & s. 83(3) p. 34)"
    pdfFile := ictLgPdf
    pdfPage := 28
    verbatim := "67. Meetings.—(1) A local government shall, within three months of the assumption of office, frame bye-laws for the conduct of its meetings. | (3) A local government shall hold at least one meeting during a month." }

def ictLgBudgetCapsP34Text : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 81(4) & 83(3), (5)"
    pdfFile := ictLgPdf
    pdfPage := 34
    verbatim := "(4) Where a new local government is to take over during a financial year as a result of fresh elections, the outgoing local government shall not spend funds or make commitments for any expenditure under any demand for grant or appropriation in excess of eight percent per month of the budgeted funds for the remainder of its term in office in that financial year. | (3) The budget of a local government shall, subject to quorum, be approved by simple majority and the local government shall not take up any other business during the budget session. | (5) A budget shall not be approved if the sums required to meet estimated expenditure including previous liabilities and commitments exceed the estimated receipts." }

def ictLgBudgetCapsP35Text : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 83(6)-(7)"
    pdfFile := ictLgPdf
    pdfPage := 35
    verbatim := "pro-rata basis, in accordance with the budgetary provisions of the preceding financial year for a period not exceeding thirty days. (7) A local government shall not spend funds or make commitments for any expenditure, under any demand for grant or appropriation, in excess of eight percent of the amount budgeted in the preceding year within the period of thirty days mentioned in sub-section (6)." }

def ictLgTaxExemptText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 91(2)"
    pdfFile := ictLgPdf
    pdfPage := 37
    verbatim := "(2) The Government may, for reasons to be recorded in writing and by notification, exempt the levy of any tax or fee of a local government for specified period of not more than fifteen days on any special occasion or in order to alleviate the specific hardship suffered by people at large or a section of people." }

def ictLgCommissionText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 95(2), (5)"
    pdfFile := ictLgPdf
    pdfPage := 38
    verbatim := "(2) The Commission shall consist of the following: (a) a Chairman, who shall be a retired civil servant or an eminent citizen of integrity and good track record, to be appointed by the Government; (b) two members of the Senate, one each nominated by the leader of the House and leader of the Opposition in the Senate; (c) two members of the National Assembly, one each nominated by the leader of the House and leader of the Opposition in the National Assembly; (d) two eminent, qualified and experienced technocrat members nominated by the Government, including at least one woman; (e) Representative of Chief Commissioner Islamabad Capital Territory office not below the rank of BS­19; (f) Director, Development and Finance, Islamabad Capital Territory; | (5) Subject to sub-section (6), the tenure of the members of the Local Government Commission, other than the Chairman, Secretary and representatives of Chief Commissioner and Chairman Capital Development Authority, shall be five years." }

def ictLgSuspensionAndBoardText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 96(3) & 98(1)"
    pdfFile := ictLgPdf
    pdfPage := 40
    verbatim := "(3) The Government may, on the recommendation of the Commission, suspend a Mayor or a Chairman for a maximum period of ninety days for fair conduct of inquiry under sub-section (1) or for preventing the Mayor or Chairman from continuing with any unlawful activity during the pendency of the inquiry. | 98. Local Government Board.—(1) There shall be constituted a Board to be called the Local Government Board consisting of a Chairman and not less than three and not more than five members to be appointed by the Government on such terms and conditions as the Government may determine." }

def ictLgRtiAndAppealDelegationText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 113(2) & 116"
    pdfFile := ictLgPdf
    pdfPage := 46
    verbatim := "(2) Every designated functionary of a local government shall, within fifteen days of an application, provide requisite information to the applicant on payment of such fee as may be prescribed. | 116. Appeals.―A person aggrieved by any order passed by a local government or its functionaries may prefer an appeal to such authority, in such a manner and within such time as may be prescribed and an order passed in appeal shall be final." }

def ictLgEmploymentBarAndMusalihatText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 123 & 124(2)-(3)"
    pdfFile := ictLgPdf
    pdfPage := 47
    verbatim := "123. Bar against employment.—The Mayor, Chairman, Deputy Mayor, Vice Chairman or a member of a local government shall not be employed under such local government for a period of one year from the date on which he ceases to be the Mayor, Chairman, Deputy Mayor, Vice Chairman or member. | (2) A Council shall consist of a panel of seven members, including at least one woman, to be nominated by the Government from amongst residents of the local government but the members of the local government shall not be appointed as members of the Council. (3) The members of Council shall be nominated for a term of five years or until earlier replaced by the Government." }

def ictLgMusalihatVacancyAndArbitrationText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 124(4) & 125(2)"
    pdfFile := ictLgPdf
    pdfPage := 48
    verbatim := "(4) Any casual vacancy in the panel of members of the Council shall be filled by the Government, as soon as may be, but not later than thirty days from the occurrence of the vacancy. | (2) The Arbitration Council shall consist of a Chairman and two members having legal background." }

/-- Exact governance clocks and institutional sizes under ICT LG Act, 2015. -/
def ictLgMeetingByeLawsMonths : Nat := 3
def ictLgMonthlyMeetingsMin : Nat := 1
def ictLgHasStatutoryNumericQuorum : Bool := false -- s. 83(3) leaves quorum to rules/bye-laws
def ictLgHasStatutoryMunicipalAppealClock : Bool := false -- s. 116 leaves time to rules
def ictLgOutgoingMonthlySpendMaxPct : Nat := 8
def ictLgProRataBudgetMaxDays : Nat := 30
def ictLgTaxExemptionMaxDays : Nat := 15
def ictLgCommissionNamedSeats : Nat := 1 + 2 + 2 + 2 + 1 + 1 -- 9 named members in s. 95(2)
def ictLgCommissionMinWomen : Nat := 1
def ictLgCommissionTenureYears : Nat := 5
def ictLgMayorSuspensionMaxDays : Nat := 90
def ictLgBoardMinMembers : Nat := 4 -- Chairman + 3
def ictLgBoardMaxMembers : Nat := 6 -- Chairman + 5
def ictLgRtiResponseDays : Nat := 15
def ictLgEmploymentCoolingYears : Nat := 1
def ictLgMusalihatPanelSize : Nat := 7
def ictLgMusalihatMinWomen : Nat := 1
def ictLgMusalihatTermYears : Nat := 5
def ictLgMusalihatVacancyDays : Nat := 30
def ictLgArbitrationCouncilSize : Nat := 3 -- Chairman + 2 legal members

/-- s. 81(4) & s. 83(7): the `8%` ceiling for ONE demand for grant or appropriation:
`100 * spentOrCommitted ≤ 8 * budgeted`, where `spentOrCommitted` counts both funds spent and
commitments made under that head, and `budgeted` is that head's budgeted amount (for s. 81(4),
per month of the outgoing government's remaining term; for s. 83(7), the preceding year's amount
within the 30-day window of s. 83(6)). -/
def ictLgInterimSpendCompliant (spentOrCommitted budgeted : Nat) : Bool :=
  atMostFraction ictLgOutgoingMonthlySpendMaxPct 100 spentOrCommitted budgeted

/-- s. 81(4) & s. 83(7) apply the `8%` ceiling **under any demand for grant or appropriation**,
i.e. to every head separately: each `(spentOrCommitted, budgeted)` pair must comply. Being
within `8%` of the aggregate budget is not enough. -/
def ictLgInterimSpendCompliantAllHeads (heads : List (Nat × Nat)) : Bool :=
  heads.all (fun h => ictLgInterimSpendCompliant h.1 h.2)

/-- **The 8% cap is per head, not aggregate:** two heads budgeted at `Rs. 1,000,000` each, with
`Rs. 100,000` and `Rs. 50,000` spent or committed, total `150,000 ≤ 8% × 2,000,000 = 160,000`,
yet the first head exceeds its own `80,000` ceiling, so the interim spending is not compliant. -/
theorem ictLg_interim_cap_is_per_appropriation :
    ictLgInterimSpendCompliant (100000 + 50000) (1000000 + 1000000) = true ∧
    ictLgInterimSpendCompliantAllHeads [(100000, 1000000), (50000, 1000000)] = false ∧
    ictLgInterimSpendCompliantAllHeads [(80000, 1000000), (50000, 1000000)] = true := by
  decide +kernel

/-- s. 83(5): balanced-budget rule — estimated expenditure (including liabilities) must not
exceed estimated receipts. -/
def ictLgBudgetBalanced (estimatedExpenditure estimatedReceipts : Nat) : Bool :=
  decide (estimatedExpenditure ≤ estimatedReceipts)

theorem ictLg_governance_bodies_and_budget_caps :
    ictLgCommissionNamedSeats = 9 ∧
    ictLgHasStatutoryNumericQuorum = false ∧
    ictLgHasStatutoryMunicipalAppealClock = false ∧
    inRange ictLgBoardMinMembers ictLgBoardMaxMembers 4 = true ∧
    inRange ictLgBoardMinMembers ictLgBoardMaxMembers 6 = true ∧
    inRange ictLgBoardMinMembers ictLgBoardMaxMembers 7 = false ∧
    ictLgInterimSpendCompliant 80000 1000000 = true ∧
    ictLgInterimSpendCompliant 80001 1000000 = false ∧
    ictLgBudgetBalanced 500000 500000 = true ∧
    ictLgBudgetBalanced 500001 500000 = false ∧
    ictLgMusalihatPanelSize = 7 ∧
    ictLgArbitrationCouncilSize = 3 := by
  decide +kernel

/-! ### 2.4 Election & Municipal Offences, Ticketing & Default Surcharge (ss. 46–58, 105, 107, 108) -/

def ictLgElectionCorruptText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 46"
    pdfFile := ictLgPdf
    pdfPage := 22
    verbatim := "46. Corrupt practice.―A person guilty of bribery, personating or undue influence shall be punishable with imprisonment for a term which may extend to three years or with fine which may extend to one hundred thousand rupees or with both." }

def ictLgCanvassingAndDisorderText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 51 & 52"
    pdfFile := ictLgPdf
    pdfPage := 24
    verbatim := "51. Prohibition of canvassing.—A person is guilty of an offence punishable with fine which may extend to two thousand rupees, if he, on the polling day in connection with the election,— | (b) within a radius of two hundred meters of the polling station— | (iv) exhibits, except with the permission of the returning officer and at place reserved for the candidate or his polling agent beyond the radius of one hundred meters of the polling station, any notice, sign banner or flag | 52. Disorderly conduct near polling station.— A person is guilty of an offence punishable with imprisonment for a term which may extend to three months, or with fine which may extend to three thousand rupees or with both," }

def ictLgOfficialBreachText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 57 & 58"
    pdfFile := ictLgPdf
    pdfPage := 26
    verbatim := "57. Breaches of official duty in connection with election.—A Returning Officer, Assistant Returning Officer, Presiding Officer, Assistant Presiding Officer, or any other person employed by any such officer in connection with his official duties imposed by or under this Act is guilty of an offence punishable with imprisonment for a term which may extend to two years or with fine which may extend to fifty thousand rupees or with both, | 58. Assistance by Government servants.—A person in the service of the Government, a local government or a body owned or controlled by the Government or a local government is guilty of an offence punishable with imprisonment for a term which may extend to six months or with fine which may extend to twenty thousand rupees, or with both" }

def ictLgMunicipalOffencesText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Section 105(2)(a)-(d)"
    pdfFile := ictLgPdf
    pdfPage := 43
    verbatim := "(a) Part-I of Fifth Schedule, such person shall be punishable with imprisonment for a term which may extend to seven years, or with fine which may extend to five hundred thousand rupees or with both and where an accused was directed by the Inspector for immediate discontinuance of the offence, the Court may impose a further fine which may extend to fifty thousand rupees for every day for the period the accused has persisted in the offence from the date of its commission; (b) Part-II of Fifth Schedule, such person shall be punishable with imprisonment which may extend to three years or fine which may extend to one hundred thousand rupees or with both and where an accused was directed by the Inspector for immediate discontinuance of the offence, the Court may impose a further fine which may extend to ten thousand rupees for every day for the period the accused persisted in the offence from the date of its commission; (c) Part-III of Fifth Schedule, such person shall be punishable with imprisonment which may extend to six months or fine which may extend to twenty five thousand rupees or with both and where an accused was directed by the Inspector for immediate discontinuance of the offence, the Court may impose a further fine which may extend to five hundred rupees for every day for the period the accused persisted in the offence from the date of its commission; and (d) Sixth Schedule, such person shall, in the first instance, be liable to fine by issuing a ticket specified in Seventh Schedule and where an accused repeats the offence within a period of three months for which the accused was subjected to fine, he shall be liable to the same punishment as provided in clause (c)." }

def ictLgTicketingAndDefaultText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Sections 107(1), (3)-(4) & 108(3)"
    pdfFile := ictLgPdf
    pdfPage := 44
    verbatim := "if such offence has been committed for the first time by the accused within three months. | (3) The fine may be deposited in the bank account of the local government within ten days from the date of imposition of fine for credit in the Public Account of the local government. (4) The person to whom a ticket has been issued under this section may either contest the imposition of fine in the Court within ten days from the date of the issuance of the ticket or deposit the fine within that period | deposits the fine forthwith along with the penalty which shall not be less than ten percent and not more than twenty five percent of the amount of fine determined by the Court" }

/-- Election offence ceilings (in months and rupees). -/
def ictLgCorruptPracticeBand : OrBothBand := { maxMonths := 36, maxFineRs := 100000 }
def ictLgOfficialBreachBand : OrBothBand := { maxMonths := 24, maxFineRs := 50000 }
def ictLgSecrecyAndAssistBand : OrBothBand := { maxMonths := 6, maxFineRs := 20000 }
def ictLgDisorderlyConductBand : OrBothBand := { maxMonths := 3, maxFineRs := 3000 }
def ictLgCanvassingRadiusMeters : Nat := 200
def ictLgBannerMinRadiusMeters : Nat := 100

def ictLgFifthSchPartIIIText : StatutoryText :=
  { act := "Islamabad Capital Territory Local Government Act, 2015 (Act No. X of 2015)"
    citation := "Fifth Schedule, Part-III, items 22-23 (offences punishable under s. 105(2)(c))"
    pdfFile := ictLgPdf
    pdfPage := 58
    verbatim := "PART-III | 22. Preparation and sale of article or articles of food or drink by a person apparently suffering from any infectious or contagious disease that may endanger the health of people. 23. Establishing any cattle market without permission of the local government." }

/-- s. 105(2): three-tier municipal court offence ceilings and daily continuing-fine ceilings. -/
def ictLgFifthSchPartIBand : OrBothBand := { maxMonths := 84, maxFineRs := 500000 }
def ictLgFifthSchPartIDailyMaxRs : Nat := 50000
def ictLgFifthSchPartIIBand : OrBothBand := { maxMonths := 36, maxFineRs := 100000 }
def ictLgFifthSchPartIIDailyMaxRs : Nat := 10000
def ictLgFifthSchPartIIIBand : OrBothBand := { maxMonths := 6, maxFineRs := 25000 }
def ictLgFifthSchPartIIIDailyMaxRs : Nat := 500

/-- s. 107 & s. 108(3): ticketing clocks (`3`-month first-offence lookback, `10`-day deposit or
contest window) and default surcharge band (`10%` to `25%` of fine). -/
def ictLgTicketRepeatLookbackMonths : Nat := 3
def ictLgTicketDepositOrContestDays : Nat := 10

def ictLgTicketActionTimely (issueDay actionDay : Nat) : Bool :=
  timelyAfter issueDay actionDay ictLgTicketDepositOrContestDays

def ictLgDefaultPenaltyInBand (fineRs penaltyRs : Nat) : Bool :=
  atLeastFraction 10 100 penaltyRs fineRs && atMostFraction 25 100 penaltyRs fineRs

/-- **Strict three-tier progression in s. 105(2):** Part-III is strictly nested inside Part-II,
which is strictly nested inside Part-I (in imprisonment, base fine, and daily fine). -/
theorem ictLg_municipal_offence_ladder :
    ictLgFifthSchPartIIIBand.maxMonths < ictLgFifthSchPartIIBand.maxMonths ∧
    ictLgFifthSchPartIIBand.maxMonths < ictLgFifthSchPartIBand.maxMonths ∧
    ictLgFifthSchPartIIIBand.maxFineRs < ictLgFifthSchPartIIBand.maxFineRs ∧
    ictLgFifthSchPartIIBand.maxFineRs < ictLgFifthSchPartIBand.maxFineRs ∧
    ictLgFifthSchPartIIIDailyMaxRs < ictLgFifthSchPartIIDailyMaxRs ∧
    ictLgFifthSchPartIIDailyMaxRs < ictLgFifthSchPartIDailyMaxRs ∧
    ictLgTicketActionTimely 5 15 = true ∧
    ictLgTicketActionTimely 5 16 = false ∧
    ictLgDefaultPenaltyInBand 1000 99 = false ∧
    ictLgDefaultPenaltyInBand 1000 100 = true ∧
    ictLgDefaultPenaltyInBand 1000 250 = true ∧
    ictLgDefaultPenaltyInBand 1000 251 = false := by
  decide +kernel

/-! ## 3. West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)

Verified against `administratore28b1b7332386915d9316d75e71dec83-6f26187940b9.pdf`.
**Territorial extent (s. 1(2), p. 10):** Whole of the former Province of West Pakistan, except
the Tribal Areas.
**Primary-source typography note:** The official PDF p. 10 prints `"THE WEST PAKISTAN
LAND-REVENEU ACT, 1967. WEST PAKISTAN ACT NO. OF 1967."` (omitting the Act number `XVII`). -/

/-! ### 3.1 Dwelling Entry, Summons, Village Officers' Cess & Mutation Records (ss. 30, 35, 37, 42, 48) -/

def lraDwellingEntryText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 30 first proviso"
    pdfFile := landRevenuePdf
    pdfPage := 18
    verbatim := "Provided that no premises used as human dwelling shall be entered upon except with the consent of the occupier thereof, or without serving on the occupier a notice of not less than seven days in the prescribed form:" }

def lraSummonsAndCessText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 35 & 37(1)"
    pdfFile := landRevenuePdf
    pdfPage := 19
    verbatim := "35. Penalty. If a person required by summons, notice, order or proclamation proceeding from a Revenue Officer to attend at a certain time and place within the limits of the estate in which he ordinarily resides or in which he holds or cultivates land, fails to comply with the requisition, he shall be liable at the discretion of the Revenue Officer to a fine which may extend to fifty rupees. | 37. Village Officers’ cess. (1) Government may, by notification, impose on all or any of the estates in the Province, a cess to be called the Village Officers’ cess, at such rate or rates, not exceeding five per centum of the land-revenue, as it may think fit, for remunerating Village Officers, other than those who are Government servants." }

def lraMutationReportText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 42(1)"
    pdfFile := landRevenuePdf
    pdfPage := 20
    verbatim := "42. Making of that part of periodical records which relates to land owners. (1) Any person acquiring by inheritance, purchase, mortgage, gift, or otherwise, any right in an estate as a land-owner, or a tenant for a fixed term exceeding one year, shall, within three months from the date of such acquisition, report his acquisition of right to the Patwari of the estate, who shall – | (c) send a copy of the report, within a week of its receipt by him, to the Union Committee, Town Committee or Union Council within which the estate is situated." }

def lraMutationPenaltyText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 48"
    pdfFile := landRevenuePdf
    pdfPage := 23
    verbatim := "48. Penalty. A person neglecting to make, within three months from the date of his acquisition of a right referred to in section 42, the report required to be made under that section or who fails to furnish the information or produce the documents required by section 47, shall be liable, at the discretion of Collector, to a fine not exceeding twenty-five rupees." }

/-- Exact preliminary/record clocks and caps under ss. 30, 35, 37, 42, 48. -/
def lraDwellingEntryNoticeDays : Nat := 7
def lraSummonsMaxFineRs : Nat := 50
def lraVillageCessMaxPct : Nat := 5
def lraMutationReportMonths : Nat := 3
def lraPatwariCopyDays : Nat := 7
def lraMutationNeglectMaxFineRs : Nat := 25

/-- s. 30 proviso: entry into a human dwelling requires either occupier consent OR `≥ 7` days' notice. -/
def lraDwellingEntryLawful (occupierConsent : Bool) (noticeDay entryDay : Nat) : Bool :=
  occupierConsent || afterWait noticeDay entryDay lraDwellingEntryNoticeDays

/-- s. 37(1): Village Officers' cess may not exceed `5%` of land-revenue. -/
def lraVillageCessValid (cessRs landRevenueRs : Nat) : Bool :=
  atMostFraction lraVillageCessMaxPct 100 cessRs landRevenueRs

/-! ### 3.2 Assessment Ceilings, Duration & Refusal (ss. 56, 58, 61, 62, 64, 66, 68) -/

def lraAssessmentBaseAndLimitText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 56(1)(e) & 58"
    pdfFile := landRevenuePdf
    pdfPage := 25
    verbatim := "(e) waste and barren land not under cultivation for a continuous period of not less than six year immediately before the date of notification or general assessment or re-assessment under section 59; provided that where any waste and barren land is brought under cultivation at any time after the date of such notification, such land shall not be liable to the payment of land-revenue for a period of six years from the date it is so brought under cultivation. | 58. Limit of assessment. | shall not, in the case of an assessment circle, exceed one-fourth of the estimated money-value of the net assets of such assessment circle." }

def lraReassessmentCapsText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 61(3) & 62(1)"
    pdfFile := landRevenuePdf
    pdfPage := 26
    verbatim := "(3) Subject to the provisions of sub-section (4), the average rate of assessment imposed under the provisions of sub-section (1) on any assessment circle forming part of any area in respect of which a notification has been issued under sub-section (2) of section 59 shall not exceed the rate of assessment imposed at the last previous assessment by more than one-fourth; provided that the rate of assessment imposed on any estate shall not exceed the rate of assessment of the last previous assessment on the estate by more than one-half. | 62. Application for reconsideration of assessment. (1) Any land-owner may, within thirty days from the date of the announcement of the assessment, present a petition to the Revenue Officer for a reconsideration of the amount, form or conditions of the assessment." }

def lraAssessmentDurationAndRefusalText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 64(2) & 66(1), (3)"
    pdfFile := landRevenuePdf
    pdfPage := 27
    verbatim := "(2) The period fixed under sub-section (1) shall be twenty-five years: Provided that a period not exceeding twenty-five years and not shorter than ten years may be fixed for any area, specified by the Board of Revenue, in which canal irrigation has been introduced after the date of the orders passed under the provisions of sub-section (1) of section 61 at the last previous assessment or in which it has been proposed to introduce such irrigation during the period fixed. | 66. Refusal to be liable for assessment and consequences thereof. (1) At any time within ninety days from the date of the announcement of an assessment, the land-owner or, where there are more land-owners than one, any of them who would be individually or collectively liabel for more than half the sum assessed, may give notice to the Revenue Officer of refusal to be liable for the assessment. | (3) While the estate is in the possession of the Collector the land-owner or land-owners shall be entitled to receive from Government an allowance, to be fixed by the Board of Revenue, which shall not be less than fifty or more than seventy-five per cent of the net income realised by Government from the estate." }

def lraDistributionAmendText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 68(1)"
    pdfFile := landRevenuePdf
    pdfPage := 28
    verbatim := "68. Application for amendment of the distribution of an assessment. (1) Any person affected by a record under sub-section (1) or sub-section (3) of the last foregoing section or by the revision of a record under sub-section (2) of that section, may, within thirty days from the date of the publication of the record, present a petition to the Revenue Officer for a re-consideration of the record so far as it affects him." }

/-- Exact Chapter VII assessment parameters. -/
def lraBarrenExemptionYears : Nat := 6
def lraReconsiderationDays : Nat := 30
def lraGeneralAssessmentYears : Nat := 25
def lraCanalAssessmentMinYears : Nat := 10
def lraAssessmentRefusalDays : Nat := 90

/-- s. 58: assessment circle levy `≤ 1/4` of net assets (`4 * levy ≤ netAssets`). -/
def lraAssessmentWithinNetAssetsCap (levy netAssets : Nat) : Bool :=
  atMostFraction 1 4 levy netAssets

/-- s. 61(3): re-assessment increase caps (`≤ 5/4` of prior rate on an assessment circle;
`≤ 3/2` of prior rate on any individual estate; disapplied by s. 61(4) for unassessed,
newly canal-irrigated, or urban assessment circle lands). -/
def lraCircleReassessmentValid (oldRate newRate : Nat) : Bool :=
  atMostFraction 5 4 newRate oldRate

def lraEstateReassessmentValid (oldRate newRate : Nat) : Bool :=
  atMostFraction 3 2 newRate oldRate

/-- s. 66(1) & (3): refusal notice within `90` days by owner(s) liable for strictly `> 1/2`
of sum assessed; allowance band `50%` to `75%` of net income. -/
def lraAssessmentRefusalValid
    (announceDay noticeDay ownerLiability totalAssessment : Nat) : Bool :=
  timelyAfter announceDay noticeDay lraAssessmentRefusalDays &&
  moreThanFraction 1 2 ownerLiability totalAssessment

def lraRefusalAllowanceInBand (allowance netIncome : Nat) : Bool :=
  atLeastFraction 50 100 allowance netIncome && atMostFraction 75 100 allowance netIncome

/-- **Circle cap implies estate cap (s. 61(3)):** any re-assessment satisfying the tighter
`+25%` (`5/4`) circle ceiling automatically satisfies the `+50%` (`3/2`) estate ceiling. -/
theorem lra_circle_cap_implies_estate_cap {oldRate newRate : Nat}
    (h : lraCircleReassessmentValid oldRate newRate = true) :
    lraEstateReassessmentValid oldRate newRate = true := by
  have hle : 4 * newRate ≤ 5 * oldRate := (atMostFraction_sound h).2
  have h1 : 2 * (2 * newRate) ≤ 5 * oldRate := by
    rw [← Statutes.z_mul_assoc]; exact hle
  have h2 : 5 * oldRate ≤ 6 * oldRate := Nat.mul_le_mul_right oldRate (by decide +kernel : 5 ≤ 6)
  have h3 : 2 * (2 * newRate) ≤ 2 * (3 * oldRate) := by
    have h6 : 6 * oldRate = 2 * (3 * oldRate) := by rw [← Statutes.z_mul_assoc]
    rw [← h6]; exact Nat.le_trans h1 h2
  have h4 : 2 * newRate ≤ 3 * oldRate := Nat.le_of_mul_le_mul_left h3 (by decide +kernel : 0 < 2)
  exact z_and_intro (decide_eq_true (by decide +kernel : 0 < 2)) (decide_eq_true h4)

theorem lra_preliminary_and_assessment_boundaries :
    lraDwellingEntryLawful false 0 6 = false ∧
    lraDwellingEntryLawful false 0 7 = true ∧
    lraDwellingEntryLawful true 0 0 = true ∧
    lraVillageCessValid 50 1000 = true ∧
    lraVillageCessValid 51 1000 = false ∧
    lraAssessmentWithinNetAssetsCap 250 1000 = true ∧
    lraAssessmentWithinNetAssetsCap 251 1000 = false ∧
    lraAssessmentRefusalValid 0 90 501 1000 = true ∧
    lraAssessmentRefusalValid 0 90 500 1000 = false ∧
    lraRefusalAllowanceInBand 500 1000 = true ∧
    lraRefusalAllowanceInBand 750 1000 = true ∧
    lraRefusalAllowanceInBand 751 1000 = false := by
  decide +kernel

/-! ### 3.3 Arrest & Detention Cap for Arrears and Holding-Management Caps (ss. 82, 84, 85, 86) -/

def lraArrestP30Text : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 82(1), (3)"
    pdfFile := landRevenuePdf
    pdfPage := 30
    verbatim := "82. Arrest and detention of defaulter. (1) If after lapse of fifteen days of the service of notice of demand under section 81 on a defaulter, the arrears of land-revenue due from him, or any part thereof, remain unpaid, a Revenue Officer may issue a further notice to the defaulter requiring him to pay such amount, and if after laps of thirty days of the service of such further notice, such amount or any part thereof still remains unpaid, the Revenue Officer may issue a warrant directing an officer named therein to arrest the defaulter and bring him before the Revenue Officer. | (3) When the defaulter is brought before the Revenue Officer, the Revenue Officer may cause him to be taken before the Collector, or make keep him under personal restraint for a period not exceeding ten days, and then, if the arrear is still unpaid, cause him to be taken before the Collector." }

def lraArrestP31AndTransferText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 82(4)-(8) & 84(2)"
    pdfFile := landRevenuePdf
    pdfPage := 31
    verbatim := "(4) Where the Revenue Officer keeping a defaulter under personal restraint is an Assistant Collector of the second grade, he shall without delay report his action to the Collector, if the period of such restraint exceed twenty-four hours. (5) When the defaulter is brought before the Collector, the Collector may issue an order to the officer-in-charge of the Civil Jail of the District, directing him to confine the defaulter in jail for such period, not exceeding one month from the date of the order, as the Collector thinks fit. (6) The process of arrest and detention shall not be executed against a defaulter who is a female, a minor, a lunatic or an idiot. (7) A warrant of arrest issued against a defaulter under sub-section (1) shall not be executed, if the arrears due from him are paid or the defaulter furnishes security in the manner provided in clause (b) of sub-section (8). (8) Any defaulter, who, under sub-section (3) is being kept under personal restraint, or under sub-section (5) is being confined in the Civil Jail, shall forthwith be set at liberty— (a) on the arrears due from such defaulter being paid; or (b) on the defaulter furnishing to the Revenue Officer ordering his arrest or the Collector, security to the satisfaction of the Revenue Officer or the Collector, as the case may be, for the payment of the arrears due from him. | or for a term not exceeding fifteen years from the commencement of the agricultural year next following the date of the transfer." }

def lraAttachAndAnnulText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 85(4) & 86(1), (3) proviso"
    pdfFile := landRevenuePdf
    pdfPage := 32
    verbatim := "(4) Land shall not be attached for the same arrear for a longer term than five years from the commencement of the agricultural year next following the date of the attachment, | 86. Annulment of assessment of holding. (1) When an arrear of land-revenue has been due for a longer period than one year, and the foregoing processes are not deemed sufficient for the recovery thereof, the Board of Revenue may, in addition to or instead of all or any of these processes, order the existing assessment of the holding in respect of which the arrear is due to be annulled. | Provided that the term for which land may be so managed or farmed shall not be longer than ten years from the commencement of the agricultural year next following the date of the annulment." }

/-- Exact Chapter VIII arrest, detention, and coercive management ceilings. -/
def lraFirstNoticeWaitDays : Nat := 15
def lraFurtherNoticeWaitDays : Nat := 30
def lraPersonalRestraintMaxDays : Nat := 10
def lraAc2ReportThresholdHours : Nat := 24
def lraCivilJailMaxMonths : Nat := 1
def lraTransferMaxYears : Nat := 15
def lraAttachmentMaxYears : Nat := 5
def lraAnnulmentMinArrearYearsExclusive : Nat := 1
def lraAnnulmentFarmMaxYears : Nat := 10

/-- s. 82(6): categories of defaulters categorically immune from arrest and detention. -/
inductive LraDefaulterStatus where
  | adultMaleOfSoundMind
  | female
  | minor
  | lunatic
  | idiot
  deriving DecidableEq, Repr

def lraArrestableStatus : LraDefaulterStatus → Bool
  | .adultMaleOfSoundMind => true
  | _                     => false

/-- s. 82(1), (6), (7): lawfulness of issuing and executing an arrest warrant for arrears of
land-revenue. The further notice may issue only after `15` days from **service** of the s. 81
notice of demand (`demandServiceDay + 15 ≤ furtherNoticeIssuedDay`), and the warrant only after
`30` days from **service** of that further notice (`furtherNoticeServedDay + 30 ≤ warrantDay`);
a further notice cannot be served before it is issued. -/
def lraArrestWarrantExecutable
    (status : LraDefaulterStatus)
    (demandServiceDay furtherNoticeIssuedDay furtherNoticeServedDay warrantDay : Nat)
    (arrearsPaidOrSecurityFurnished : Bool) : Bool :=
  lraArrestableStatus status &&
  (!arrearsPaidOrSecurityFurnished) &&
  afterWait demandServiceDay furtherNoticeIssuedDay lraFirstNoticeWaitDays &&
  decide (furtherNoticeIssuedDay ≤ furtherNoticeServedDay) &&
  afterWait furtherNoticeServedDay warrantDay lraFurtherNoticeWaitDays

/-- s. 82(3), (4), (6), (8): lawfulness of personal restraint by the Revenue Officer, in
**hours**. Requires a defaulter arrested on a s. 82(1) warrant and brought before the Revenue
Officer (`broughtOnWarrant`); not exempt under s. 82(6); not yet paid or secured (s. 82(8));
restraint `≤ 10` days (`240` hours); and, where the officer is an Assistant Collector of the
second grade and restraint exceeds `24` hours, a report to the Collector (s. 82(4)). This
covers the warrant, duration, report, and exemption gates only, not every procedural step. -/
def lraPersonalRestraintLawful
    (status : LraDefaulterStatus) (broughtOnWarrant : Bool)
    (restraintHours : Nat) (paidOrSecured : Bool)
    (officerIsAc2 collectorReported : Bool) : Bool :=
  lraArrestableStatus status && broughtOnWarrant && (!paidOrSecured) &&
  decide (restraintHours ≤ lraPersonalRestraintMaxDays * 24) &&
  ((!officerIsAc2) || decide (restraintHours ≤ lraAc2ReportThresholdHours) || collectorReported)

/-- s. 82(5), (6), (8): lawfulness of Civil Jail confinement. Requires the Collector's order to
the officer-in-charge of the district Civil Jail (`collectorOrderIssued`), a non-exempt
defaulter not yet paid or secured, and confinement `≤ 1` month from the date of the order. This
covers the order, duration, and exemption gates only. -/
def lraCivilJailConfinementLawful
    (status : LraDefaulterStatus) (collectorOrderIssued : Bool)
    (jailMonths : Nat) (paidOrSecured : Bool) : Bool :=
  lraArrestableStatus status && collectorOrderIssued && (!paidOrSecured) &&
  decide (jailMonths ≤ lraCivilJailMaxMonths)

/-- **Combined 45-day notice floor before arrest warrant (s. 82(1)):** no arrest warrant may
validly issue fewer than `15 + 30 = 45` days after service of the s. 81 notice of demand
(and fewer than `30` days after service of the further notice). -/
theorem lra_arrest_warrant_min_45_days
    {st : LraDefaulterStatus} {d fi fs w : Nat} {paid : Bool}
    (h : lraArrestWarrantExecutable st d fi fs w paid = true) :
    st = .adultMaleOfSoundMind ∧ paid = false ∧ fs + 30 ≤ w ∧ d + 45 ≤ w := by
  have h1 := z_and_left h
  have h2 := z_and_right h
  have h1a := z_and_left h1
  have hserv : fi ≤ fs := of_decide_eq_true (z_and_right h1)
  have h3 := z_and_left h1a
  have h4 := z_and_right h1a
  have hst : st = .adultMaleOfSoundMind := by
    cases st <;> first | rfl | exact Bool.noConfusion (z_and_left h3)
  have hpaid : paid = false := by
    cases paid <;> first | rfl | exact Bool.noConfusion (z_and_right h3)
  have hw1 : d + 15 ≤ fs := Nat.le_trans (of_decide_eq_true h4) hserv
  have hw2 : fs + 30 ≤ w := of_decide_eq_true h2
  have hw3 : (d + 15) + 30 ≤ fs + 30 := Nat.add_le_add_right hw1 30
  have hsum : d + 45 = (d + 15) + 30 := by rw [Nat.add_assoc]
  refine ⟨hst, hpaid, hw2, ?_⟩
  rw [hsum]
  exact Nat.le_trans hw3 hw2

/-- **s. 82 boundary checks:** females, minors, lunatics, and idiots can never be arrested;
payment/security bars execution; the 30-day clock runs from *service* of the further notice
(a further notice issued on day `15` but served on day `20` permits a warrant on day `50`, not
`45`); restraint is capped at `240` hours and an AC-II restraint beyond `24` hours needs a
report to the Collector; Civil Jail needs the Collector's order and is capped at `1` month; and
the attachment (`5` yr) < annulment farm (`10` yr) < transfer (`15` yr) ceilings. -/
theorem lra_detention_immunities_and_caps :
    lraArrestWarrantExecutable .female 0 15 15 45 false = false ∧
    lraArrestWarrantExecutable .minor 0 15 15 45 false = false ∧
    lraArrestWarrantExecutable .lunatic 0 15 15 45 false = false ∧
    lraArrestWarrantExecutable .idiot 0 15 15 45 false = false ∧
    lraArrestWarrantExecutable .adultMaleOfSoundMind 0 15 15 45 true = false ∧
    lraArrestWarrantExecutable .adultMaleOfSoundMind 0 15 15 45 false = true ∧
    lraArrestWarrantExecutable .adultMaleOfSoundMind 0 15 20 45 false = false ∧
    lraArrestWarrantExecutable .adultMaleOfSoundMind 0 15 20 50 false = true ∧
    lraArrestWarrantExecutable .adultMaleOfSoundMind 0 15 14 45 false = false ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind true 240 false false false = true ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind true 241 false false false = false ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind false 10 false false false = false ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind true 24 false true false = true ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind true 25 false true false = false ∧
    lraPersonalRestraintLawful .adultMaleOfSoundMind true 25 false true true = true ∧
    lraPersonalRestraintLawful .female true 1 false false false = false ∧
    lraCivilJailConfinementLawful .adultMaleOfSoundMind true 1 false = true ∧
    lraCivilJailConfinementLawful .adultMaleOfSoundMind true 2 false = false ∧
    lraCivilJailConfinementLawful .adultMaleOfSoundMind false 1 false = false ∧
    lraCivilJailConfinementLawful .adultMaleOfSoundMind true 1 true = false ∧
    lraAttachmentMaxYears < lraAnnulmentFarmMaxYears ∧
    lraAnnulmentFarmMaxYears < lraTransferMaxYears := by
  decide +kernel

/-! ### 3.4 Revenue Sales, Deposits & 30-Day Sale Confirmation (ss. 95, 98, 100, 103, 104, 108, 110) -/

def lraSaleProclamationWaitText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 95(1)"
    pdfFile := landRevenuePdf
    pdfPage := 35
    verbatim := "95. Time and conduct of sale. (1) The sale shall not take place on a Sunday or other holiday, or till after the expiration of at least thirty days from the date on which the copy of the proclamation was posted in the office of the Collector." }

def lraSaleDepositAndConfirmText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 98, 100, 103(1) & 104(1)-(2)"
    pdfFile := landRevenuePdf
    pdfPage := 36
    verbatim := "98. Deposit by purchaser in case of sale of immovable property. When the highest bid at an auction has been ascertained, the person who made that bid shall, on the requisition of the officer conducting the sale, pay to that officer a deposit of twenty-five per centum on the amount of his bid | 100. Time for payment in full. The full amount of the purchase money shall be paid by the purchaser before the close of the thirtieth day from that on which he was declared to be the purchaser. | 103. Application to set aside sale. (1) At any time within thirty days from the date of the sale, application may be made to the Commissioner to set aside the sale on the ground of some material irregularity or mistake in publishing or conducting it. | 104. Order confirming or setting aside sale. (1) After the expiration of thirty days from the date of the sale, if such application as is mentioned in section 103 has not been made, or if such application has been made and rejected, the Commissioner shall make an order confirming the sale, and if such application has been made and allowed, the commissioner shall make an order setting aside the sale. (2) If at any time within thirty days from the date of the sale, the defaulter pays the arrear in respect of which the property has been sold, together with the costs incurred for the recovery of such arrear, the Commissioner shall make an order setting aside the sale." }

def lraMovableSaleText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 108(1)(b), 108(2) & 110(1)-(2)"
    pdfFile := landRevenuePdf
    pdfPage := 37
    verbatim := "(b) in the case of sale of animals, the period of thirty days prescribed in section 95, were a period of ten days. | (2) Perishable articles shall be sold by auction with the least possible delay in accordance with such order as may from time to time be made by the Collector, either generally or specially in that behalf, and the sale of such articles shall be finally concluded on the spot by the officer conducting such sale and shall not require confirmation. | (1) In case of sale of movable property, other than perishable articles, the party who is declared to be the purchaser shall be required to deposit immediately twenty-five per centum on the amount of his bid, | (2) The full amount of purchase-money shall be paid by the purchaser before the close of the seventh day after he is informed of the sale having been confirmed," }

/-- Exact revenue-sale clocks and deposit rate. -/
def lraSaleProclamationDays : Nat := 30
def lraAnimalSaleProclamationDays : Nat := 10
def lraSaleDepositPct : Nat := 25
def lraImmovableFullPayDays : Nat := 30
def lraMovableFullPayDays : Nat := 7
def lraSaleSetAsideOrRedeemDays : Nat := 30

/-- s. 95(1) & s. 108(1)(b): lawfulness of a sale date. The sale may not be held on a Sunday or
other holiday (`isHoliday` must be `true` for Sundays as well as gazetted holidays), nor "till
after the expiration of at least thirty days" from posting the proclamation in the Collector's
office (`10` days for animals). Like the s. 104 confirmation clock, the period must have fully
expired, so the sale day must be strictly later: `postingDay + 30 < saleDay`
(`postingDay + 10 < saleDay` for animals). Perishable articles are outside this predicate:
s. 108(1) does not apply s. 95 to them, and s. 108(2) requires their sale with the least
possible delay, concluded on the spot without confirmation. -/
def lraSaleDateLawful (isAnimals isHoliday : Bool) (postingDay saleDay : Nat) : Bool :=
  (!isHoliday) &&
  decide (postingDay +
    (if isAnimals then lraAnimalSaleProclamationDays else lraSaleProclamationDays) < saleDay)

/-- s. 98 & s. 110(1): the statute requires the declared purchaser to deposit **twenty-five
per centum** of the bid (on requisition for immovable property; immediately for non-perishable
movables). The statutory deposit is exactly `25%`; this predicate is a sufficiency check that a
deposit covers at least that amount (`25 * bid ≤ 100 * deposit`, with positive bid). -/
def lraAuctionDepositSufficient (depositRs bidRs : Nat) : Bool :=
  atLeastFraction lraSaleDepositPct 100 depositRs bidRs

/-- s. 104(1)-(2): Commissioner's confirmation of sale — strictly after expiration of `30` days
from the sale (`saleDay + 30 < confirmDay`, i.e., the 30-day set-aside/redemption window has
closed), with neither a timely defaulter redemption under s. 104(2) nor an allowed/pending
s. 103 set-aside application. -/
def lraSaleConfirmable
    (saleDay confirmDay : Nat)
    (defaulterRedeemedWithin30Days : Bool)
    (s103AppPendingOrAllowed : Bool) : Bool :=
  decide (saleDay + lraSaleSetAsideOrRedeemDays < confirmDay) &&
  (!defaulterRedeemedWithin30Days) &&
  (!s103AppPendingOrAllowed)

/-- **Disjointness of redemption/set-aside and confirmation (ss. 103–104):** on any day `d`
within the 30-day window (`timelyAfter saleDay d 30 = true`), the Commissioner may **never**
confirm the sale (confirmation can occur only on `saleDay + 31` or later). -/
theorem lra_sale_cannot_confirm_during_30_day_window
    {saleDay d : Nat} (r a : Bool)
    (ht : timelyAfter saleDay d lraSaleSetAsideOrRedeemDays = true) :
    lraSaleConfirmable saleDay d r a = false := by
  have hbounds := timelyAfter_sound ht
  have hle : d ≤ saleDay + 30 := by
    have hsub := Statutes.z_sub_add_cancel hbounds.1
    have hadd : d - saleDay + saleDay ≤ 30 + saleDay := Nat.add_le_add_right hbounds.2 saleDay
    rw [hsub, Nat.add_comm 30 saleDay] at hadd
    exact hadd
  have hnot : ¬ (saleDay + 30 < d) := Nat.not_lt_of_ge hle
  exact z_and_false_left _ (z_and_false_left _ (decide_eq_false hnot))

/-- **Sale boundaries:** a non-animal sale is unlawful on day `30` after posting and lawful on
day `31`, unlawful on a Sunday/holiday; an animal sale is unlawful on day `10` and lawful on
day `11`; a deposit of `25%` suffices and `24.999%` does not; and confirmation is possible only
after day `30`, absent redemption or a pending/allowed s. 103 application. -/
theorem lra_sale_boundaries :
    lraSaleDateLawful false false 0 31 = true ∧
    lraSaleDateLawful false false 0 30 = false ∧
    lraSaleDateLawful false true 0 31 = false ∧
    lraSaleDateLawful true false 0 10 = false ∧
    lraSaleDateLawful true false 0 11 = true ∧
    lraAuctionDepositSufficient 25000 100000 = true ∧
    lraAuctionDepositSufficient 24999 100000 = false ∧
    lraSaleConfirmable 0 30 false false = false ∧
    lraSaleConfirmable 0 31 false false = true ∧
    lraSaleConfirmable 0 31 true false = false ∧
    lraSaleConfirmable 0 31 false true = false := by
  decide +kernel

/-! ### 3.5 Boundaries, Partition Clocks & Chapter XIII Appeals, Review & Revision (ss. 130, 134, 142, 144, 146, 161–164, 167, 179) -/

def lraBoundaryRepairAndPenaltyText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 134(1)"
    pdfFile := landRevenuePdf
    pdfPage := 44
    verbatim := "134. Penalty. (1) If any person wilfully destroys or injures or without lawful authority removes a boundary or survey mark lawfully erected, he may be ordered by a Revenue Officer to pay such fine not exceeding fifty rupees for each mark so destroyed, injured or removed" }

def lraBoundaryRepairClockText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 130(1)"
    pdfFile := landRevenuePdf
    pdfPage := 43
    verbatim := "130. Recovery of cost incurred by Government. (1) If the persons interested in the land fail to erect or repair a boundary or survey mark within thirty days from the date of their being required by a Revenue Officer to do so, the Revenue Officer may cause it to be erected or repaired." }

def lraPartitionClocksP46Text : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 142(2) & 144(3)"
    pdfFile := landRevenuePdf
    pdfPage := 46
    verbatim := "(2) An appeal may be preferred from an order under sub-section (1) within thirty days from the date thereof, | (3) Where new estates have been created at a partition and the land-revenue has been fraudulently or erroneously distributed among them, the Board of Revenue may, within twelve years from the time of discovery of the fraud or error, order a new distribution of the land-revenue among the several estates," }

def lraPartitionPossessionText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 146"
    pdfFile := landRevenuePdf
    pdfPage := 47
    verbatim := "146. Delivery of possession of property allotted on partition. An owner to whom any land is allotted in proceedings for partition shall be entitled to possession thereof as against the other parties to the proceedings and their legal representatives, and a Revenue Officer shall, on application made to him for the purpose by any such owner at any time within three years from the date recorded in the instrument of partition under section 145, give effect to that instrument so far as it concerns the applicant as if it were a decree for immovable property." }

def lraAppealHierarchyText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Section 161(1)"
    pdfFile := landRevenuePdf
    pdfPage := 49
    verbatim := "161. Appeals. (1) Save as otherwise provided by this Act, an appeal shall lie from an original or appellate order of a Revenue Officer as follows, namely— (a) to the Collector, when the order is made by an Assistant Collector, of either grade; (b) to the Commissioner, when the order is made by a Collector; (c) to the Board of Revenue only on a point of law, when the order is made by a Commissioner: Provided that— (i) when an original order is confirmed on first appeal, a further appeal shall not lie; (ii) when any such order is modified or reversed on appeal by the Collector, the order made by the Commissioner on further appeal, if any, to him shall be final." }

def lraAppealAndReviewClocksText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 162, 163(2) & 163(2) provisos (a)-(b), (d)"
    pdfFile := landRevenuePdf
    pdfPage := 50
    verbatim := "162. Limitation for appeals. Save as otherwise provided by this Act, the period of limitation for an appeal under section 161 shall run from the date of the order appealed against and shall be— (a) thirty days, where the appeal lies to the Collector; (b) sixty days, where the appeal lies to the Commissioner; (c) ninety days, where the appeal lies to the Board of Revenue. | (2) Any person considering himself aggrieved by an order passed by a Commissioner, Collector or an Assistant Collector, and who, from the discovery of new and important matter or evidence which, after the exercise of due diligence was not within his knowledge or could not be produced by him at the time when the order was passed, or on account of some mistake or error apparent on the face of the record or for any other sufficient reason, desires to obtain a review of the order passed against him, | (a) an order passed by his predecessor-in-office shall not be reviewed under sub-section (1) or sub-section (2) by the— (i) Commissioner, without first obtaining the sanction of the Board of Revenue; (ii) Collector, without first obtaining the sanction of the Commissioner, and no order shall be reviewed by any other Revenue Officer, without first obtaining the sanction of the Revenue Officer to whose control he is immediately subject; | (b) an application for review of an order shall not be entertained unless it is made within ninety days from the passing of the order, or unless the applicant satisfies the Revenue Officer that he had sufficient cause for not making the application within that period; | (d) an order against which an appeal has been preferred shall not be reviewed." }

def lraRevisionAndLimitationActText : StatutoryText :=
  { act := "West Pakistan Land-Revenue Act, 1967 (West Pakistan Act No. XVII of 1967)"
    citation := "Sections 163(4), 164(1)-(2) & 167"
    pdfFile := landRevenuePdf
    pdfPage := 51
    verbatim := "(4) An appeal shall not lie from an order refusing to review or confirming on review a previous order. | 164. Revision. (1) The Board of Revenue, may, at any time, on its own motion, or on an application made to it within ninety days of the passing of any order, call for the record of any case pending before, or disposed of by, any Revenue Officer subordinate to it. (2) A Commissioner or Collector may, at any time, of his own motion or on an application made to him within ninety days of the passing of any order, call for the record of any case pending before, or disposed of by, any Revenue Officer under his control. | 167. Computation of period limited under this Chapter. In the computation of the period for an appeal from, or an application for the review or revision of, an order under this Act, the limitation therefor shall be governed by the provisions of the limitation Act, 1908 (Act IX of 1908)." }

/-- Exact Chapter X–XI & XIII clocks. -/
def lraBoundaryRepairDays : Nat := 30
def lraBoundaryMarkFinePerMarkRs : Nat := 50
def lraPartitionAppealDays : Nat := 30
def lraFraudulentDistributionYears : Nat := 12
def lraPartitionPossessionYears : Nat := 3
def lraReviewDays : Nat := 90
def lraRevisionAppDays : Nat := 90

/-- Appellate fora under ss. 161–162. -/
inductive LraAppealForum where
  | collector
  | commissioner
  | boardOfRevenue
  deriving DecidableEq, Repr

/-- s. 162: exact appeal limitation periods (`30` / `60` / `90` days). -/
def lraAppealLimitDays : LraAppealForum → Nat
  | .collector      => 30
  | .commissioner   => 60
  | .boardOfRevenue => 90

/-- s. 161(1) + s. 162 + s. 163(4) + s. 167: admissibility of an appeal under Chapter XIII.
* Board of Revenue appeals lie **only on a point of law** (`s. 161(1)(c)`).
* No further appeal lies if the original order was confirmed on first appeal (`s. 161(1)`
  proviso (i)).
* Where the Collector modified or reversed the order on appeal, the Commissioner's order on
  further appeal is **final** (`s. 161(1)` proviso (ii)), so no appeal lies from it to the Board
  of Revenue (`commissionerOrderFinalUnderProvisoII`).
* No appeal lies from an order refusing review or confirming an order on review (`s. 163(4)`).
* Computation incorporates Limitation Act, 1908 exclusions (`s. 167`: e.g. s. 12(2) copying
  time and s. 4 court-closure extension in `excludedDays`). -/
def lraAppealAdmissible
    (forum : LraAppealForum)
    (orderDay filingDay excludedDays : Nat)
    (isPointOfLaw : Bool)
    (isFurtherAppealAfterConfirmation : Bool)
    (commissionerOrderFinalUnderProvisoII : Bool)
    (fromRefusalToReviewOrConfirmationOnReview : Bool) : Bool :=
  (!isFurtherAppealAfterConfirmation) &&
  (!fromRefusalToReviewOrConfirmationOnReview) &&
  (match forum with
   | .boardOfRevenue => isPointOfLaw && !commissionerOrderFinalUnderProvisoII
   | _ => true) &&
  timelyWithLimitationAct orderDay filingDay excludedDays (lraAppealLimitDays forum)

/-- s. 163(2) provisos (a)–(b), (d) + s. 167: admissibility of a party's review application.
* `reviewGroundAndSanctionMet`: the substantive gate — a s. 163(2) ground (new and important
  matter or evidence not available despite due diligence, an error apparent on the face of the
  record, or other sufficient reason) AND, if the order was passed by a predecessor-in-office,
  the prior sanction required by proviso (a).
* Proviso (b) is a separate *time* gate: filed within `90` days (Limitation Act computation
  under s. 167) OR the delay condoned for sufficient cause (`delayCondonedForSufficientCause`).
  Condoning delay does not supply a review ground.
* Proviso (d): barred if an appeal has already been preferred. -/
def lraReviewAppAdmissible
    (orderDay filingDay excludedDays : Nat)
    (appealAlreadyPreferred : Bool)
    (delayCondonedForSufficientCause : Bool)
    (reviewGroundAndSanctionMet : Bool) : Bool :=
  (!appealAlreadyPreferred) &&
  reviewGroundAndSanctionMet &&
  decide (orderDay ≤ filingDay) &&
  (timelyWithLimitationAct orderDay filingDay excludedDays lraReviewDays ||
    delayCondonedForSufficientCause)

/-- s. 164(1)-(2) + s. 167: revision may be exercised suo motu **at any time**, or on party
application within `90` days (with Limitation Act computation under s. 167). -/
def lraRevisionEntertainable
    (isSuoMotu : Bool) (orderDay actionDay excludedDays : Nat) : Bool :=
  decide (orderDay ≤ actionDay) &&
  (isSuoMotu || timelyWithLimitationAct orderDay actionDay excludedDays lraRevisionAppDays)

/-- **Chapter XIII ladder and gates:** the strict `30 < 60 < 90` appeal ladder (s. 162); the
Board of Revenue point-of-law gate; the proviso (i) bar after confirmation on first appeal;
the proviso (ii) finality of a Commissioner's order following a Collector's modification or
reversal; the s. 163(4) bar on appeals from refusing or confirming on review; review requiring
both a ground/sanction and timeliness or condoned delay, and barred after an appeal; and
revision within `90` days on application or at any time suo motu. -/
theorem lra_appeal_review_revision_ladder :
    lraAppealLimitDays .collector = 30 ∧
    lraAppealLimitDays .commissioner = 60 ∧
    lraAppealLimitDays .boardOfRevenue = 90 ∧
    lraAppealLimitDays .collector < lraAppealLimitDays .commissioner ∧
    lraAppealLimitDays .commissioner < lraAppealLimitDays .boardOfRevenue ∧
    lraAppealAdmissible .boardOfRevenue 0 90 0 false false false false = false ∧
    lraAppealAdmissible .boardOfRevenue 0 90 0 true false false false = true ∧
    lraAppealAdmissible .boardOfRevenue 0 90 0 true false true false = false ∧
    lraAppealAdmissible .commissioner 0 60 0 false true false false = false ∧
    lraAppealAdmissible .collector 0 30 0 false false false true = false ∧
    lraAppealAdmissible .collector 0 35 5 false false false false = true ∧
    lraReviewAppAdmissible 0 90 0 true false true = false ∧
    lraReviewAppAdmissible 0 90 0 false false true = true ∧
    lraReviewAppAdmissible 0 90 0 false false false = false ∧
    lraReviewAppAdmissible 0 120 0 false true true = true ∧
    lraReviewAppAdmissible 0 120 0 false true false = false ∧
    lraReviewAppAdmissible 0 120 0 false false true = false ∧
    lraRevisionEntertainable false 0 90 0 = true ∧
    lraRevisionEntertainable false 0 91 0 = false ∧
    lraRevisionEntertainable true 0 1000 0 = true := by
  decide +kernel

/-- **Monotonicity of appeal windows up the Revenue hierarchy:** any appeal timely at a lower
forum (Collector → Commissioner → Board of Revenue) is also within the higher forum's clock. -/
theorem lra_appeal_window_monotone {o f e : Nat} :
    (timelyWithLimitationAct o f e (lraAppealLimitDays .collector) = true →
      timelyWithLimitationAct o f e (lraAppealLimitDays .commissioner) = true) ∧
    (timelyWithLimitationAct o f e (lraAppealLimitDays .commissioner) = true →
      timelyWithLimitationAct o f e (lraAppealLimitDays .boardOfRevenue) = true) := by
  constructor
  · intro h
    exact z_and_intro (z_and_left h)
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
        (by decide +kernel : 30 ≤ 60)))
  · intro h
    exact z_and_intro (z_and_left h)
      (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
        (by decide +kernel : 60 ≤ 90)))

/-! ## 4. Easements Act, 1882 (Act No. V of 1882)

Verified against `administrator60670d614d75e2e43264070cfeefe0cb-59764f6e368d.pdf`.
Extended to the whole of Pakistan by Ordinance XXI of 1960, s. 3 & 2nd Sch. (w.e.f.
14 October 1955; local extent clause omitted by A.O. 1949; commenced 1 July 1882). -/

/-! ### 4.1 Prescriptive Acquisition: `20` Years Private vs. `60` Years Government (ss. 15–17) -/

def easementsS15MainText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 15 (main clauses, 2-year suit window & Explanations I-IV)"
    pdfFile := easementsPdf
    pdfPage := 12
    verbatim := "15. Acquisition by prescription. —Where the access and use of light or air to and for any building have been peaceably enjoyed therewith, as an easement, without interruption, and for twenty years, and where support from one person’s land or things affixed thereto has been peaceably received by another person’s land subjected to artificial pressure or by things affixed thereto, as an easement, without interruption, and for twenty years, and where a right of way or any other easement has been peaceably and openly enjoyed by any person claiming title thereto, as an easement, and as of right, without interruption, and for twenty years, the right to such access and use of light or air, support or other easement shall be absolute. Each of the said periods of twenty years shall be taken to be a period ending within two years next before the institution of the suit wherein the claim to which such period relates is contested. Explanation I. —Nothing is an enjoyment within the meaning of this section when it has been had in pursuance of an agreement with the owner or occupier of the property over which the right is claimed, and it is apparent from the agreement that such right has not been granted as an easement, or, if granted as an easement, that it has been granted for a limited period, or subject to a condition on the fulfilment of which it is to cease. Explanation II. —Nothing is an interruption within the meaning of this section unless where there is an actual cessation of the enjoyment by reason of an obstruction by the act of some person other than the claimant, and unless such obstruction is submitted to or acquiesced in for one year after the claimant has notice thereof and of the person making or authorizing the same to be made. Explanation III. —Suspension of enjoyment in pursuance of a contract between the dominant and servient owners is not an interruption within the meaning of this section. Explanation IV. —In the case of an easement to pollute water, the said period of twenty years begins when the pollution first prejudices perceptibly the servient heritage." }

def easementsS15GovAndS16S17Text : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Sections 15 (Government substitution), 16 (with Illustration) & 17(a)-(b)"
    pdfFile := easementsPdf
    pdfPage := 13
    verbatim := "When the property over which a right is claimed under this section belongs to the Government, this section shall be read as if, for the words “twenty years” the words “sixty years” were substituted. | 16. Exclusion in favour of reverionser of servoient heritage. —Provided that, when any land upon, over or from which any easement has been enjoyed or derived has been held under or by virtue of any interest for life or any term of years exceeding three years from the granting thereof, the time of the enjoyment of such easement during the continuance of such interest or term shall be excluded in the computation of the said last-mentioned period of twenty years, in case the claim is, within three years next after the determination of such interest or term, resisted by the person entitled, on such determination, to the said land. | A sues for a declaration that he is entitled to a right of way over B’s land. A proves that he has enjoyed the right for twenty-five years; but B shows that during ten of these years C had a life-interest in the land; that on C’s death B became entitled to the land; and that within two years after C’s death he contested A’s claim to the right. The suit must be dismissed, as A, with reference to the provisions of this section, has only proved enjoyment for fifteen years. | 17. Rights which cannot be acquired by prescription. —Easements acquired under section 15 are said to be acquired by prescription, and are called prescriptive rights. None of the following rights can be so acquired: | (a) a right which would tend to the total destruction of the subject of the right, or the property on which, if the acquisition were made, liability would be imposed; (b) a right to the free passage of light or air to an open space of ground;" }

def easementsS17CDText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 17(c)-(d)"
    pdfFile := easementsPdf
    pdfPage := 14
    verbatim := "(c) a right to surface-water not flowing in a stream and not permanently collected in a pool, tank or otherwise; (d) a right to underground water not passing in a defined channel." }

/-- Exact prescriptive parameters under ss. 15–16. -/
def easementPrivatePrescriptionYears : Nat := 20
def easementGovernmentPrescriptionYears : Nat := 60
def easementSuitWindowYears : Nat := 2
def easementInterruptionAcquiescenceYears : Nat := 1
def easementReversionerTermFloorExclusive : Nat := 3
def easementReversionerResistanceWindowYears : Nat := 3

/-- The three doctrinal classes of prescriptive easements in s. 15 (plus s. 17 excluded rights). -/
inductive EasementPrescriptionKind where
  | lightOrAirToBuilding
  | supportToArtificialPressure
  | rightOfWayOrOther
  deriving DecidableEq, Repr

/-- The four categories of rights barred from prescriptive acquisition by s. 17. -/
inductive EasementNonPrescriptibleKind where
  | totalDestructionOfSubject
  | lightOrAirToOpenSpace
  | uncollectedSurfaceWater
  | undefinedChannelUndergroundWater
  deriving DecidableEq, Repr

/-- Required prescriptive period under s. 15: `20` years against a private owner, `60` years
when the servient property belongs to the Government. -/
def easementRequiredPrescriptionYears (againstGovernment : Bool) : Nat :=
  if againstGovernment then easementGovernmentPrescriptionYears
  else easementPrivatePrescriptionYears

/-- s. 15 Explanation II & III: whether an obstruction counts as a statutory interruption
defeating prescription. Requires actual cessation by act of another (not contractual suspension),
notice to claimant of both obstruction and obstructor, AND submission/acquiescence for `≥ 1` year. -/
def easementIsStatutoryInterruption
    (actualCessationByOther : Bool)
    (contractualSuspension : Bool)
    (claimantHadNoticeOfObstructionAndMaker : Bool)
    (acquiescedYearsAfterNotice : Nat) : Bool :=
  actualCessationByOther &&
  (!contractualSuspension) &&
  claimantHadNoticeOfObstructionAndMaker &&
  decide (easementInterruptionAcquiescenceYears ≤ acquiescedYearsAfterNotice)

/-- s. 16: excluded years in favour of a reversioner of servient heritage.
When the servient land was held for life OR for a term of years **exceeding `3` years**
(`termYears > 3`), AND the reversioner resists the claim within `3` years next after
determination of that interest (`timelyAfter determinationYear resistanceYear 3`), the
`enjoyedDuringLimitedInterestYears` are excluded from the prescriptive computation. -/
def easementReversionerExcludedYears
    (isLifeInterest : Bool) (termYears : Nat)
    (determinationYear resistanceYear : Nat) (reversionerResisted : Bool)
    (enjoyedDuringLimitedInterestYears : Nat) : Nat :=
  if (isLifeInterest || decide (easementReversionerTermFloorExclusive < termYears)) &&
     reversionerResisted &&
     timelyAfter determinationYear resistanceYear easementReversionerResistanceWindowYears
  then enjoyedDuringLimitedInterestYears
  else 0

/-- s. 15 Explanation IV: for an **easement to pollute water**, the twenty-year period begins
only when the pollution first prejudices the servient heritage perceptibly, so earlier years of
imperceptible pollution do not count. For any other easement all enjoyed years count. Pass the
result as `grossQualifyingYears` to `easementPrescriptiveAcquired`. -/
def easementQualifyingGrossYears
    (isPollutionEasement : Bool) (enjoyedYears yearsSinceFirstPerceptiblePrejudice : Nat) : Nat :=
  if isPollutionEasement then min enjoyedYears yearsSinceFirstPerceptiblePrejudice
  else enjoyedYears

/-- s. 15 & s. 16: full prescriptive acquisition predicate.
* Distinguishes the three s. 15 classes: `lightOrAirToBuilding` and `supportToArtificialPressure`
  require peaceable enjoyment as an easement without statutory interruption; `rightOfWayOrOther`
  additionally requires **open** enjoyment **as of right**.
* Excludes enjoyment under an Explanation I non-easement/limited/conditional agreement.
* `grossQualifyingYears` is the enjoyment period that the Act counts: for a pollution
  easement it must start from the first perceptible prejudice (Explanation IV; compute it with
  `easementQualifyingGrossYears`).
* Checks that net qualifying years (`grossQualifyingYears - reversionerExcluded`) meet the
  `20`-year (or `60`-year Government) requirement AND that the period ends within `2` years next before
  institution of the suit (`timelyAfter periodEndYear suitYear 2`). -/
def easementPrescriptiveAcquired
    (kind : EasementPrescriptionKind)
    (againstGovernment : Bool)
    (excludedByS17 : Bool)
    (peaceably asEasement openly asOfRight : Bool)
    (underExpl1BarAgreement : Bool)
    (statutoryInterruption : Bool)
    (grossQualifyingYears reversionerExcludedYears : Nat)
    (periodEndYear suitYear : Nat) : Bool :=
  (!excludedByS17) &&
  peaceably &&
  asEasement &&
  (!underExpl1BarAgreement) &&
  (!statutoryInterruption) &&
  (match kind with
   | .rightOfWayOrOther => openly && asOfRight
   | _                  => true) &&
  decide (easementRequiredPrescriptionYears againstGovernment ≤
    grossQualifyingYears - reversionerExcludedYears) &&
  timelyAfter periodEndYear suitYear easementSuitWindowYears

/-- **Exact `3×` Government multiplier under s. 15:** the Government period is `60` years,
exactly `3 ×` the `20`-year private period. -/
theorem easement_government_is_triple_private :
    easementRequiredPrescriptionYears true = 3 * easementRequiredPrescriptionYears false ∧
    easementRequiredPrescriptionYears false = 20 ∧
    easementRequiredPrescriptionYears true = 60 := by
  decide +kernel

/-- **s. 15 Explanation II & III boundary checks:** an obstruction acquiesced in for `0` years
does not interrupt and one acquiesced in for `1` year does; a contractual suspension does not
interrupt; nor does an obstruction of which the claimant had no notice. -/
theorem easement_interruption_rules :
    easementIsStatutoryInterruption true false true 0 = false ∧
    easementIsStatutoryInterruption true false true 1 = true ∧
    easementIsStatutoryInterruption true true true 5 = false ∧
    easementIsStatutoryInterruption true false false 5 = false := by
  decide +kernel

/-- **s. 15 Explanation III, for all inputs:** a suspension of enjoyment under a contract
between dominant and servient owners is never a statutory interruption. -/
theorem easement_contractual_suspension_never_interrupts (a n : Bool) (y : Nat) :
    easementIsStatutoryInterruption a true n y = false :=
  z_and_false_left _ (z_and_false_left _ (z_and_false_right _ z_not_true))

/-- **s. 15 Explanation II, for all inputs:** an obstruction acquiesced in for less than one
year after notice is never a statutory interruption. -/
theorem easement_short_acquiescence_never_interrupts (a c n : Bool) :
    easementIsStatutoryInterruption a c n 0 = false :=
  z_and_false_right _ (decide_eq_false (Nat.not_succ_le_zero 0))

/-- **s. 16 Illustration (quoted in `easementsS15GovAndS16S17Text`):** A enjoys a right of way for
`25` years, during `10` of which C held a life interest; B (reversioner) resists within `2`
years of C's death (`≤ 3`), so `10` years are excluded, leaving `15 < 20`, and the claim fails.
A term of exactly `3` years is not excluded, one of `4` years is. Also checks the `2`-year suit
window, the `59`/`60`-year Government boundary, open-and-as-of-right enjoyment required for a
right of way but not for light, and the s. 17 bar. -/
theorem easement_prescription_and_s16_illustration :
    easementReversionerExcludedYears true 0 1880 1882 true 10 = 10 ∧
    easementReversionerExcludedYears false 3 1880 1882 true 10 = 0 ∧
    easementReversionerExcludedYears false 4 1880 1882 true 10 = 10 ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      25 (easementReversionerExcludedYears true 0 1880 1882 true 10) 1882 1883 = false ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      20 0 1882 1883 = true ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      20 0 1882 1884 = true ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      20 0 1882 1885 = false ∧
    easementPrescriptiveAcquired .rightOfWayOrOther true false true true true true false false
      59 0 1882 1883 = false ∧
    easementPrescriptiveAcquired .rightOfWayOrOther true false true true true true false false
      60 0 1882 1883 = true ∧
    easementPrescriptiveAcquired .lightOrAirToBuilding false false true true false false false false
      20 0 1882 1883 = true ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true false false false false
      20 0 1882 1883 = false ∧
    easementPrescriptiveAcquired .lightOrAirToBuilding false true true true true true false false
      100 0 1882 1883 = false := by
  decide +kernel

/-- **s. 15 Explanation IV:** water pollution practised for `25` years but perceptibly
prejudicing the servient heritage for only `15` years yields `15` qualifying years and no
prescriptive right; with `20` years of perceptible prejudice the right is acquired. A
non-pollution easement counts all its enjoyed years. -/
theorem easement_pollution_period_starts_at_perceptible_prejudice :
    easementQualifyingGrossYears true 25 15 = 15 ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      (easementQualifyingGrossYears true 25 15) 0 1882 1883 = false ∧
    easementPrescriptiveAcquired .rightOfWayOrOther false false true true true true false false
      (easementQualifyingGrossYears true 25 20) 0 1882 1883 = true ∧
    easementQualifyingGrossYears false 25 0 = 25 := by
  decide +kernel

/-! ### 4.2 Extinction by Non-Enjoyment (`20` Years), Revival (`< 20` Years) & Licenses (ss. 47, 51, 60, 62) -/

def easementsS47StartText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 47 (first two paragraphs)"
    pdfFile := easementsPdf
    pdfPage := 23
    verbatim := "47. Extinction by non-enjoyment. —A continuous easement is extinguished when it totally ceases to be enjoyed as such for an unbroken period of twenty years. A discontinuous easement is extinguished when, for a like period, it has not been enjoyed as such." }

def easementsS47ProvisoAndExceptionsText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 47 (reckoning of period), proviso & exceptions (a)-(c)"
    pdfFile := easementsPdf
    pdfPage := 24
    verbatim := "Such period shall be reckoned, in the case of a continuous easement, from the day on which its enjoyment was obstructed by the servient owner, or rendered impossible by the dominant owner; and, in the case of a discontinuous easement, from the day on which it was last enjoyed by any person as dominant owner: | Provided that if, in the case of a discontinuous easement, the dominant owner, within such period, registers, under the lRegistration Act, 1908(XVI of 1908), a declaration of his intention to retain such easement, it shall not be extinguished until a period of twenty years has elapsed from the date of the registration. | An easement is not extinguished under this section– (a) where the cessation is in pursuance of a contract between the dominant and servient owners; (b) where the dominant heritage is held in co-ownership, and one of the co-owners enjoys the easement within the said period, or (c) where the easement is a necessary easement." }

def easementsS51RevivalText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 51"
    pdfFile := easementsPdf
    pdfPage := 25
    verbatim := "51. Revival of easement. —An easement extinguished under section 45 revives (a) when the destroyed heritage is, before twenty years have expired, restored by the deposit of alluvion; (b) when the destroyed heritage is a servient building and before twenty years have ex pired such building is rebuilt upon the same site; and (c) when the destroyed heritage is a dominant building and before twenty years have expired such building is rebuilt upon the same site and in such a manner as not to impose a greater burden on the servient heritage." }

def easementsLicenseRevocableText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 60"
    pdfFile := easementsPdf
    pdfPage := 26
    verbatim := "60. License when revocable. —A license may be revoked by the grantor, unless– (a) it is coupled with a transfer of property and such transfer is in force: (b) the licensee, acting upon the license, has executed a work of a permanent character and incurred expenses in the execution." }

def easementsLicenseNonUseText : StatutoryText :=
  { act := "Easements Act, 1882 (Act No. V of 1882)"
    citation := "Section 62(h)"
    pdfFile := easementsPdf
    pdfPage := 27
    verbatim := "62. License when deemed revoked. —A license is deemed to be revoked– | (h) where the license totally ceases to be used as such for an unbroken period of twenty years, and such cessation is not in pursuance of a contract between the grantor and the licensee:" }

/-- Exact extinction, revival, and license non-use periods (`20` years). -/
def easementNonEnjoymentExtinctionYears : Nat := 20
def easementRevivalMaxYearsExclusive : Nat := 20
def licenseNonUseRevocationYears : Nat := 20

/-- s. 47: extinction of an easement by `20` years' unbroken non-enjoyment.
* `nonEnjoyStartYear` is the statutory commencement of the period: for a **continuous**
  easement, the day its enjoyment was obstructed by the servient owner or rendered impossible
  by the dominant owner; for a **discontinuous** easement, the day it was last enjoyed by any
  person as dominant owner. Only lawful enjoyment as of right restarts the clock: use at
  another place, time, or for another purpose than the easement allows does not.
* Saved if (a) contractual cessation, (b) co-owner enjoys within the 20-year period, OR
  (c) necessary easement.
* For a **discontinuous** easement only, registering a declaration of retention under the
  Registration Act, 1908 within the initial `20` years resets the `20`-year clock from
  `registrationYear`. A registration is considered only if it has taken place by `checkYear`. -/
def easementExtinguishedByNonEnjoyment
    (isContinuous : Bool)
    (nonEnjoyStartYear checkYear : Nat)
    (contractualCessation coOwnerEnjoyedWithinPeriod isNecessaryEasement : Bool)
    (registeredDeclaration : Bool) (registrationYear : Nat) : Bool :=
  (!contractualCessation) &&
  (!coOwnerEnjoyedWithinPeriod) &&
  (!isNecessaryEasement) &&
  if (!isContinuous) && registeredDeclaration && decide (registrationYear ≤ checkYear) &&
     timelyAfter nonEnjoyStartYear registrationYear easementNonEnjoymentExtinctionYears
  then afterWait registrationYear checkYear easementNonEnjoymentExtinctionYears
  else afterWait nonEnjoyStartYear checkYear easementNonEnjoymentExtinctionYears

/-- The heritage destroyed under s. 45, for the three revival heads of s. 51(a)–(c). -/
inductive EasementDestroyedHeritage where
  | landRestoredByAlluvion
  | servientBuilding
  | dominantBuilding
  deriving DecidableEq, Repr

/-- s. 51 (first paragraph): revival of an easement extinguished by destruction under s. 45.
The restoration must occur **before `20` years have expired** (strict `< 20`), and
`sameSiteOrAlluvion` must hold: land restored by deposit of alluvion under (a), or a building
rebuilt **upon the same site** under (b)–(c). The no-greater-burden condition applies only to
rebuilding a **dominant** building (c). Revival under s. 46 and of suspended easements is not
modeled here. -/
def easementRevivesAfterDestruction
    (heritage : EasementDestroyedHeritage)
    (destructionYear restorationYear : Nat)
    (sameSiteOrAlluvion : Bool)
    (imposesGreaterBurden : Bool) : Bool :=
  decide (destructionYear ≤ restorationYear) &&
  decide (restorationYear - destructionYear < easementRevivalMaxYearsExclusive) &&
  sameSiteOrAlluvion &&
  (match heritage with
   | .dominantBuilding => !imposesGreaterBurden
   | _ => true)

/-- s. 60 & s. 62(h): grantor revocability and 20-year non-use deemed revocation of a license. -/
def licenseRevocableByGrantor
    (coupledWithTransferInForce executedPermanentWorkWithExpense : Bool) : Bool :=
  (!coupledWithTransferInForce) && (!executedPermanentWorkWithExpense)

def licenseDeemedRevokedByNonUse
    (unbrokenNonUseYears : Nat) (pursuantToContract : Bool) : Bool :=
  (!pursuantToContract) && decide (licenseNonUseRevocationYears ≤ unbrokenNonUseYears)

/-- **s. 47 necessary-easement immunity:** an easement of necessity is NEVER extinguished by
non-enjoyment, regardless of how many decades pass. -/
theorem easement_necessary_never_extinguished_by_non_enjoyment
    (cont : Bool) (s c : Nat) (cc co reg : Bool) (ry : Nat) :
    easementExtinguishedByNonEnjoyment cont s c cc co true reg ry = false :=
  z_and_false_left _ (z_and_false_right _ z_not_true)

/-- **ss. 47, 51, 60, 62(h) boundary checks:** a continuous easement survives `19` years of
non-enjoyment and is extinguished at `20`; a discontinuous easement whose retention was
registered in year `15` survives to year `25` and is extinguished at `35`, while registration
does not help a continuous easement; revival requires restoration within `< 20` years and on the
same site (or by alluvion), with the greater-burden bar applying to a dominant building but not
a servient one; and license revocability and `20`-year non-use revocation. -/
theorem easement_extinction_revival_and_license_boundaries :
    easementExtinguishedByNonEnjoyment true 1900 1919 false false false false 0 = false ∧
    easementExtinguishedByNonEnjoyment true 1900 1920 false false false false 0 = true ∧
    easementExtinguishedByNonEnjoyment false 1900 1925 false false false true 1915 = false ∧
    easementExtinguishedByNonEnjoyment false 1900 1935 false false false true 1915 = true ∧
    easementExtinguishedByNonEnjoyment true 1900 1925 false false false true 1915 = true ∧
    easementRevivesAfterDestruction .servientBuilding 1900 1919 true false = true ∧
    easementRevivesAfterDestruction .servientBuilding 1900 1920 true false = false ∧
    easementRevivesAfterDestruction .servientBuilding 1900 1910 false false = false ∧
    easementRevivesAfterDestruction .dominantBuilding 1900 1910 true true = false ∧
    easementRevivesAfterDestruction .dominantBuilding 1900 1910 true false = true ∧
    easementRevivesAfterDestruction .servientBuilding 1900 1910 true true = true ∧
    easementRevivesAfterDestruction .landRestoredByAlluvion 1900 1919 true false = true ∧
    licenseRevocableByGrantor false false = true ∧
    licenseRevocableByGrantor true false = false ∧
    licenseRevocableByGrantor false true = false ∧
    licenseDeemedRevokedByNonUse 19 false = false ∧
    licenseDeemedRevokedByNonUse 20 false = true ∧
    licenseDeemedRevokedByNonUse 25 true = false := by
  decide +kernel

/-! ## 5. Trusts Act, 1882 (Act No. II of 1882)

Verified against `administrator097759e0f2a16527881669c6e1435919-9931de1a1df7.pdf`.
**Territorial scope note (p. 6, s. 1 & fn. 1):** Extends to the whole of Pakistan, **except**
repealed to the extent of Islamabad Capital Territory by Act XXV of 2020, s. 111 (where the
ICT Trust Act, 2020 governs). Savings exclude Muslim law as to waqf, undivided family relations,
public or private religious or charitable endowments, and war-prize trusts. -/

/-! ### 5.1 Investment Rules, Mortgage Margins & Savings-Bank Cap (ss. 20, 20A, 21) -/

def trustsInvestmentP14Text : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Sections 20(e)-(h), 20 proviso, 20A(1) & 21"
    pdfFile := trustsPdf
    pdfPage := 14
    verbatim := "(e) on a first mortgage of immoveable property situate in a Province : Provided that the property is not a leasehold for a term of years and that the value of the property exceeds by one-third, or, if consisting of buildings, exceeds by one­half, the mortgage­money; | Provided that, where there is a person competent to contract and entitled in possession to receive the income of the trust-property for his life, or for any greater estate, no investment on any security mentioned or referred to in clauses (d), (e) and (f) shall be made without his consent in writing. | Provided that a trustee may not purchase at a price exceeding its redemption value any security mentioned or referred to in clauses (c) and (d) of section 20 which is liable to be redeemed within fifteen years of the date of purchase at par or at some other fixed rate, or purchase any such security as is mentioned or referred to in the said clauses which is liable to be redeemed at par or at some other fixed rate at a price exceeding fifteen per centum above par or such other fixed rate. | Nothing in section 20 shall apply to investments made before this Act comes into force, or shall be deemed to preclude an investment on a mortgage of immoveable property already pledged as security for and advance under the Land Improvement Loans Act, 1883, or, in case the trust-money does not exceed three thousand rupees, a deposit thereof in a Government Savings Bank." }

/-- Statutory investment clauses enumerated in s. 20(a)–(h) (including Pakistan amendments
`(g)` WAPDA / listed securities by Act XII of 1994 and `(h)` AMC Rules 1995 units by Finance
Act III of 1998). -/
inductive TrustInvestmentClause where
  | clauseA_govtSecurities
  | clauseB_pre1947Bonds
  | clauseBB_indiaStock
  | clauseC_guaranteedCompany
  | clauseD_municipalOrPortDebentures
  | clauseE_firstMortgage
  | clauseF_instrumentOrHighCourtRule
  | clauseG_wapdaOrListed
  | clauseH_amcUnits
  deriving DecidableEq, Repr

/-- s. 20 proviso: written consent of a competent life-or-greater income beneficiary in
possession is required specifically for clauses `(d)`, `(e)`, and `(f)`. -/
def trustInvestmentNeedsLifeTenantConsent : TrustInvestmentClause → Bool
  | .clauseD_municipalOrPortDebentures => true
  | .clauseE_firstMortgage             => true
  | .clauseF_instrumentOrHighCourtRule => true
  | _                                  => false

/-- s. 20(e): first-mortgage investment. The mortgage must be a **first** mortgage of
immoveable property **situate in a Province** (`situateInProvince`); the property must not be a
leasehold for a term of years; and its value must exceed the mortgage-money by `1/3` for land
(`4 * mortgage ≤ 3 * value`) or by `1/2` if consisting of buildings (`3 * mortgage ≤ 2 * value`),
with `mortgageRs > 0`. Section 21 separately preserves investments made before the Act and a
mortgage of property already pledged for an advance under the Land Improvement Loans Act, 1883;
those are outside this predicate. -/
def trustMortgageInvestmentValid
    (isFirstMortgage situateInProvince isLeasehold consistsOfBuildings : Bool)
    (propertyValueRs mortgageMoneyRs : Nat) : Bool :=
  isFirstMortgage &&
  situateInProvince &&
  (!isLeasehold) &&
  decide (0 < mortgageMoneyRs) &&
  if consistsOfBuildings
  then decide (3 * mortgageMoneyRs ≤ 2 * propertyValueRs)
  else decide (4 * mortgageMoneyRs ≤ 3 * propertyValueRs)

/-- **Buildings require a stricter security margin than non-building land (s. 20(e)):**
any non-leasehold first mortgage that satisfies the buildings margin (`value ≥ 3/2 * mortgage`)
automatically satisfies the general land margin (`value ≥ 4/3 * mortgage`). -/
theorem trusts_building_margin_implies_land_margin {v m : Nat}
    (h : trustMortgageInvestmentValid true true false true v m = true) :
    trustMortgageInvestmentValid true true false false v m = true := by
  have h1 := z_and_left h
  have hbm : 3 * m ≤ 2 * v := of_decide_eq_true (z_and_right h)
  have h9 : 9 * m ≤ 6 * v := by
    have hm3 : 3 * (3 * m) ≤ 3 * (2 * v) := Nat.mul_le_mul_left 3 hbm
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at hm3
    exact hm3
  have h8 : 8 * m ≤ 9 * m := Nat.mul_le_mul_right m (by decide +kernel : 8 ≤ 9)
  have h8v : 2 * (4 * m) ≤ 2 * (3 * v) := by
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
    exact Nat.le_trans h8 h9
  have h43 : 4 * m ≤ 3 * v := Nat.le_of_mul_le_mul_left h8v (by decide +kernel : 0 < 2)
  exact z_and_intro h1 (decide_eq_true h43)

/-- s. 20A(1) proviso & s. 21: redeemable-stock premium rules for s. 20(c)/(d) securities
(`15`-year minimum horizon to redemption at par/fixed rate; price cap `115%` of par/fixed rate)
and Government Savings Bank deposit cap (`≤ Rs. 3,000`). -/
def trustRedeemableMinYears : Nat := 15
def trustRedeemableMaxPctOfPar : Nat := 115
def trustSavingsBankMaxRs : Nat := 3000

def trustRedeemablePremiumAllowed
    (isClauseCOrD : Bool) (yearsToRedemption priceRs parOrFixedRs : Nat) : Bool :=
  if !isClauseCOrD then true
  else if priceRs ≤ parOrFixedRs then true
  else
    decide (trustRedeemableMinYears < yearsToRedemption) &&
    atMostFraction trustRedeemableMaxPctOfPar 100 priceRs parOrFixedRs

def trustSavingsBankDepositAllowed (trustMoneyRs : Nat) : Bool :=
  decide (trustMoneyRs ≤ trustSavingsBankMaxRs)

/-- **ss. 20–21 boundary checks:** life-tenant consent needed for clauses (d)–(f) only; the
`1/3` land and `1/2` building margins; leasehold and out-of-Province property excluded;
the s. 20A `15`-year / `115%` premium limits; and the `Rs. 3,000` Savings Bank cap. -/
theorem trusts_investment_boundaries :
    trustInvestmentNeedsLifeTenantConsent .clauseA_govtSecurities = false ∧
    trustInvestmentNeedsLifeTenantConsent .clauseD_municipalOrPortDebentures = true ∧
    trustInvestmentNeedsLifeTenantConsent .clauseE_firstMortgage = true ∧
    trustInvestmentNeedsLifeTenantConsent .clauseF_instrumentOrHighCourtRule = true ∧
    trustInvestmentNeedsLifeTenantConsent .clauseG_wapdaOrListed = false ∧
    trustMortgageInvestmentValid true true false false 400000 300000 = true ∧
    trustMortgageInvestmentValid true true false false 399999 300000 = false ∧
    trustMortgageInvestmentValid true true false true 450000 300000 = true ∧
    trustMortgageInvestmentValid true true false true 400000 300000 = false ∧
    trustMortgageInvestmentValid true true true false 500000 300000 = false ∧
    trustMortgageInvestmentValid true false false false 400000 300000 = false ∧
    trustRedeemablePremiumAllowed true 15 105 100 = false ∧
    trustRedeemablePremiumAllowed true 16 115 100 = true ∧
    trustRedeemablePremiumAllowed true 16 116 100 = false ∧
    trustSavingsBankDepositAllowed 3000 = true ∧
    trustSavingsBankDepositAllowed 3001 = false := by
  decide +kernel

/-! ### 5.2 Breach of Trust & `6%` Interest (s. 23) -/

def trustsBreachInterestText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 23"
    pdfFile := trustsPdf
    pdfPage := 15
    verbatim := "23. Liability for breach of trust. Where the trustee commits a breach of trust, he is liable to make good the loss which the trust-property or the beneficiary has thereby sustained, unless the beneficiary has by fraud induced the trustee to commit the breach, or the beneficiary, being competent to contract, has himself, without coercion or undue influence having been brought to bear on him, concurred in the breach, or subsequently acquiesced therein, with full knowledge of the facts of the case and of his rights as against the trustee. A trustee committing a breach of trust is not liable to pay interest except in the following cases: (a) where he has actually received interest: (b) where the breach consists in unreasonable delay in paying trust-money to the beneficiary: (c) where the trustee ought to have received interest, but has not done so : (d) where he may be fairly presumed to have received interest. He is liable in case (a), to account for the interest actually received, and, in cases (b), (c) and (d), to account for simple in terest at the rate of six per cent. per annum, unless the Court otherwise directs. (e) where the breach consists in failure to invest trust-money and to accumulate the interest or dividends thereon, he is liable to account for compound interest (with half-yearly rests) at the same rate. (f) where the breach consists in the employment of trust property or the proceeds thereof in trade or business, he is liable to account, at the option of the benefi ciary, either for compound interest (with half-yearly rests) at the same rate, or for the net profits made by such employment." }

/-- Statutory default interest rate on breach of trust under s. 23: `6%` per annum
(`3%` per half-yearly rest). -/
def trustBreachAnnualInterestPct : Nat := 6
def trustBreachHalfYearlyInterestPct : Nat := 3

/-- Categories of trustee breach of trust under s. 23. -/
inductive TrustBreachCategory where
  | otherLossNoInterest
  | clauseA_actuallyReceivedInterest
  | clauseB_unreasonableDelayPaying
  | clauseC_oughtToHaveReceivedInterest
  | clauseD_presumedReceivedInterest
  | clauseE_failureToInvestAndAccumulate
  | clauseF_employedInTradeOrBusiness
  deriving DecidableEq, Repr

/-- Statutory interest/accounting remedy prescribed by s. 23 for each breach category. -/
inductive TrustInterestRemedy where
  | noInterest
  | actualInterestReceived
  | simple6PctUnlessCourtDirects
  | compound6PctHalfYearlyRests
  | beneficiaryOptionCompound6PctOrNetProfits
  deriving DecidableEq, Repr

/-- s. 23 defence: trustee is relieved of breach liability if beneficiary induced the breach
by fraud, OR (being competent to contract, without coercion/undue influence, with full
knowledge of facts and rights) concurred or subsequently acquiesced. -/
def trustBreachDefenceApplies
    (beneficiaryFraud : Bool)
    (competent freeOfCoercionOrUndueInfluence fullKnowledgeOfFactsAndRights
     concurredOrAcquiesced : Bool) : Bool :=
  beneficiaryFraud ||
    (competent && freeOfCoercionOrUndueInfluence &&
      fullKnowledgeOfFactsAndRights && concurredOrAcquiesced)

/-- Exact s. 23 interest remedy mapping. -/
def trustBreachInterestRemedy : TrustBreachCategory → TrustInterestRemedy
  | .otherLossNoInterest                => .noInterest
  | .clauseA_actuallyReceivedInterest   => .actualInterestReceived
  | .clauseB_unreasonableDelayPaying    => .simple6PctUnlessCourtDirects
  | .clauseC_oughtToHaveReceivedInterest => .simple6PctUnlessCourtDirects
  | .clauseD_presumedReceivedInterest   => .simple6PctUnlessCourtDirects
  | .clauseE_failureToInvestAndAccumulate => .compound6PctHalfYearlyRests
  | .clauseF_employedInTradeOrBusiness  => .beneficiaryOptionCompound6PctOrNetProfits

/-- Simple `6%` annual interest for `years`, in whole rupees. `Nat` division by `100`
**truncates** any fractional rupee (e.g. `Rs. 10` for `1` year gives `0`, not `0.6`); this is a
modeling simplification, as s. 23 prescribes the rate but no rounding rule. -/
def trustSimple6PctInterest (principalRs years : Nat) : Nat :=
  principalRs * trustBreachAnnualInterestPct * years / 100

/-- One-year (`2` half-yearly rests at `3%` each) exact compound balance numerator over `10000`:
`principal * 103 * 103 = principal * 10609`, compared against simple 1-year numerator
`principal * 10600` (`+9` basis points = `+0.09%` compounding surplus per year!). -/
def trustCompound1YrBalanceNum (principalRs : Nat) : Nat :=
  principalRs * 103 * 103

def trustSimple1YrBalanceNum (principalRs : Nat) : Nat :=
  principalRs * 106 * 100

/-- **Half-yearly compounding strictly beats simple interest at 6% (s. 23(e)-(f) vs. s. 23(b)-(d)):**
for every positive principal `P > 0`, 1-year 6% compound interest with half-yearly rests
exceeds 1-year 6% simple interest by exactly `9 * P` ten-thousandths (`0.09%` of `P`). -/
theorem trusts_half_yearly_compound_exceeds_simple {p : Nat} (hp : 0 < p) :
    trustCompound1YrBalanceNum p = trustSimple1YrBalanceNum p + 9 * p ∧
    trustSimple1YrBalanceNum p < trustCompound1YrBalanceNum p := by
  have heq : p * 103 * 103 = p * 106 * 100 + 9 * p := by
    rw [Statutes.z_mul_assoc p 103 103, Statutes.z_mul_assoc p 106 100]
    have h1 : 103 * 103 = 10609 := rfl
    have h2 : 106 * 100 = 10600 := rfl
    rw [h1, h2, Nat.mul_comm 9 p, ← Nat.mul_add p 10600 9]
  refine ⟨heq, ?_⟩
  dsimp only [trustCompound1YrBalanceNum, trustSimple1YrBalanceNum]
  rw [heq]
  have h9p : 0 < 9 * p := Nat.mul_pos (by decide +kernel : 0 < 9) hp
  exact Nat.lt_add_of_pos_right h9p

/-- **s. 23 remedy mapping, defences and integer truncation:** each breach category maps to its
statutory remedy; fraud or informed free concurrence/acquiescence is a defence; and the
whole-rupee simple-interest helper truncates fractions. -/
theorem trusts_s23_remedy_and_defences :
    trustBreachInterestRemedy .otherLossNoInterest = .noInterest ∧
    trustBreachInterestRemedy .clauseB_unreasonableDelayPaying = .simple6PctUnlessCourtDirects ∧
    trustBreachInterestRemedy .clauseE_failureToInvestAndAccumulate = .compound6PctHalfYearlyRests ∧
    trustBreachInterestRemedy .clauseF_employedInTradeOrBusiness =
      .beneficiaryOptionCompound6PctOrNetProfits ∧
    trustBreachDefenceApplies true false false false false = true ∧
    trustBreachDefenceApplies false true true true true = true ∧
    trustBreachDefenceApplies false false true true true = false ∧
    trustBreachDefenceApplies false true false true true = false ∧
    trustBreachDefenceApplies false true true false true = false ∧
    trustSimple6PctInterest 10 1 = 0 ∧
    trustSimple6PctInterest 100 1 = 6 ∧
    trustSimple6PctInterest 1000 3 = 180 := by
  decide +kernel

/-! ### 5.3 Court Opinion, Lease Cap, Co-Trustees, Proper Number & Discharge/Appointment (ss. 34, 36, 48, 60, 71–73) -/

def trustsCourtOpinionText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 34"
    pdfFile := trustsPdf
    pdfPage := 18
    verbatim := "34. Right to apply to Court for opinion in management of trust-property. Any trustee may, without instituting a suit, apply by petition to a principal Civil Court of original jurisdiction for its opinion, advice or direction on any present questions respecting the management or administration of the trust-property other than questions of detail, difficulty or importance, not proper in the opinion of the Court for summary disposal. | The trustee stating in good faith the facts in such petition and acting upon the opinion, advice or direction given by the Court shall be deemed, so far as regards his own responsibility, to have" }

def trustsLeaseCapText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 36 (final paragraph)"
    pdfFile := trustsPdf
    pdfPage := 19
    verbatim := "Except with the permission of a principal Civil Court of original jurisdiction, no trustee shall lease trust-property for a term exceeding twenty-one years from the date of executing the lease, nor without reserving the best yearly rent that can be reasonably obtained." }

def trustsCoTrusteesText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 48"
    pdfFile := trustsPdf
    pdfPage := 21
    verbatim := "48. Co-trustees cannot act singly. When there are more trustees than one, all must join in the execution of the trust, except where the instrument of trust otherwise provides." }

def trustsProperTrusteesText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Section 60 (with Explanations I & II)"
    pdfFile := trustsPdf
    pdfPage := 23
    verbatim := "60. Right to proper trustees. The beneficiary has a right (subject to the provisions of the instrument of trust) that the trust-property shall be properly protected and held and administered by proper persons and by a proper number of such persons. | Explanation I.__The following are not proper persons within the meaning of this section:__ A person domiciled abroad: an alien enemy: a person having an interest inconsistent with that of the beneficiary: a person in insolvent circumstances; and, unless the personal law of the beneficiary allows otherwise, a married woman and a minor. Explanation II. When the administration of the trust involves the receipt and custody of money, the number of trustees should be two at least." }

def trustsDischargeAndAbsenceText : StatutoryText :=
  { act := "Trusts Act, 1882 (Act No. II of 1882)"
    citation := "Sections 71, 72 & 73"
    pdfFile := trustsPdf
    pdfPage := 27
    verbatim := "71. Discharge of trustee. The trustee may be discharged from his office only as follows:__ (a) by the extinction of the trust; (b) by the completion of his duties under the trust; (c) by such means as may be prescribed by the instrument of trust; (d) by appointment under this Act of a new trustee in his place; (e) by consent of himself and the beneficiary, or, where there are more beneficiaries than one, all the beneficiaries being competent to contract; or (f) by the Court to which a petition for his discharge is presented under this Act. 72. Petition to be discharge from trust. | But, where there is no such reason, the Court shall not discharge him, unless a proper person can be found to take his place. 73. Appointment of new trustees on death, etc. Whenever any person appointed a trustee disclaims, or any trustee, either original of substituted, dies, or is for a continuous period of six months absent from Pakistan, or leaves Pakistan for the purpose of residing abroad, or is declared an insolvent, or desires to be discharged from the trust, or refuses or becomes, in the opinion of a principal Civil Court of original jurisdiction, unfit or personally incapable to act in the trust, or accepts an inconsistent trust, a new trustee may be appointed in his place" }

/-- Exact governance constants under ss. 36, 60, and 73. -/
def trustLeaseMaxYearsWithoutCourt : Nat := 21
def trustMoneyCustodyMinTrustees : Nat := 2
def trustTrusteeAbsenceTriggerMonths : Nat := 6

/-- s. 34: a trustee is deemed to have discharged his duty when he states the facts in good
faith in a summary-disposal petition on a present management question and acts upon the
Court's opinion, advice, or direction. -/
def trustS34SafeHarbour
    (presentManagementQuestion properForSummaryDisposal
     factsStatedInGoodFaith actedOnCourtOpinion : Bool) : Bool :=
  presentManagementQuestion && properForSummaryDisposal &&
  factsStatedInGoodFaith && actedOnCourtOpinion

/-- s. 36: lease of trust property without principal Civil Court permission is valid only if
`termYears ≤ 21` AND best reasonably obtainable yearly rent is reserved. -/
def trustLeasePermitted
    (hasCourtPermission : Bool) (termYears : Nat) (bestYearlyRentReserved : Bool) : Bool :=
  hasCourtPermission ||
    (decide (termYears ≤ trustLeaseMaxYearsWithoutCourt) && bestYearlyRentReserved)

/-- s. 48: co-trustee unanimity rule (unless instrument of trust provides otherwise). -/
def trustCoTrusteesActionValid
    (instrumentAllowsNonUnanimous : Bool) (joiningTrustees totalTrustees : Nat) : Bool :=
  decide (0 < totalTrustees) &&
  (instrumentAllowsNonUnanimous || decide (joiningTrustees = totalTrustees))

/-- s. 60 & Expl. II: the beneficiary's right to a proper number of trustees. Where
administration involves receipt and custody of money there "should be" at least `2` trustees;
the right is **subject to the instrument of trust**, so an instrument providing otherwise
(`instrumentProvidesOtherwise`) displaces the two-trustee rule (at least one trustee is still
needed). -/
def trustProperNumberOfTrustees
    (instrumentProvidesOtherwise involvesMoneyCustody : Bool) (trusteeCount : Nat) : Bool :=
  if involvesMoneyCustody && !instrumentProvidesOtherwise then
    decide (trustMoneyCustodyMinTrustees ≤ trusteeCount)
  else decide (1 ≤ trusteeCount)

/-- s. 72: Court discharge requires either sufficient reason OR a proper replacement found. -/
def trustCourtDischargeAllowed (sufficientReason properReplacementFound : Bool) : Bool :=
  sufficientReason || properReplacementFound

/-- s. 73 (absence heads only): whether the power to appoint a new trustee **may** be exercised
because of the trustee's absence. It arises after a continuous absence from Pakistan of `≥ 6`
months, or at once when the trustee leaves Pakistan to reside abroad. The power is
permissive ("a new trustee may be appointed"); it does not remove the trustee by itself. -/
def trustAbsenceAllowsReplacement
    (continuousAbsenceMonths : Nat) (leftPakistanToResideAbroad : Bool) : Bool :=
  leftPakistanToResideAbroad ||
    decide (trustTrusteeAbsenceTriggerMonths ≤ continuousAbsenceMonths)

/-- **ss. 34, 36, 48, 60, 72, 73 checks:** the s. 34 safe harbour conditions; the `21`-year lease
cap without Court permission; co-trustee unanimity unless the instrument provides otherwise;
the two-trustee money-custody rule and its displacement by the instrument; Court discharge;
and the s. 73 absence heads (`6` months' continuous absence, or leaving to reside abroad). -/
theorem trusts_governance_and_discharge_rules :
    trustS34SafeHarbour true true true true = true ∧
    trustS34SafeHarbour true false true true = false ∧
    trustS34SafeHarbour true true false true = false ∧
    trustLeasePermitted false 21 true = true ∧
    trustLeasePermitted false 22 true = false ∧
    trustLeasePermitted false 10 false = false ∧
    trustLeasePermitted true 99 false = true ∧
    trustCoTrusteesActionValid false 2 3 = false ∧
    trustCoTrusteesActionValid false 3 3 = true ∧
    trustCoTrusteesActionValid true 2 3 = true ∧
    trustProperNumberOfTrustees false true 1 = false ∧
    trustProperNumberOfTrustees false true 2 = true ∧
    trustProperNumberOfTrustees true true 1 = true ∧
    trustCourtDischargeAllowed false false = false ∧
    trustCourtDischargeAllowed false true = true ∧
    trustAbsenceAllowsReplacement 5 false = false ∧
    trustAbsenceAllowsReplacement 6 false = true ∧
    trustAbsenceAllowsReplacement 0 true = true := by
  decide +kernel

/-! ## 6. Canal and Drainage Act, 1873 (Act No. VIII of 1873)

Verified against `administrator309817cb2e46d8b593c66ad748a27bc7-6c14878ae666.pdf`.
**Territorial extent note (p. 6, s. 1 & fn. 1):** Statutory text reads `"It extends to the
Punjab; and applies to all lands, whether permanently settled, temporarily settled, or free
from revenue."` Official footnotes record amendments for ICT (Ord. XXVII of 1981, s. 5 &
Sch. IV), extensions to NWFP/PATA, and repeal in Balochistan (Balochistan Ord. XX of 1980, s. 73). -/

/-! ### 6.1 Public Water Notification, Valuation, Compensation Limitations & `6%` Interest (ss. 5, 8, 9, 13, 62) -/

def canalPublicWaterNoticeText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 5"
    pdfFile := canalPdf
    pdfPage := 8
    verbatim := "5. Notification to issue when water supply is to be applied for public purposes.— Whenever it appears expedient to the Provincial Government that the water of any river or stream flowing in a natural channel, or of any lake or other natural collection of still water, should be applied or used by the Provincial Government for the purpose of any existing or projected canal or drainage-work, the Provincial Government may, by notification in the official Gazette, declare that the said water will be so applied or used after a day to be named in the said notification, not being earlier than three months from the date thereof." }

def canalValuationAndLimitationText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Sections 8(g), 8 (valuation) & 9"
    pdfFile := canalPdf
    pdfPage := 9
    verbatim := "(g) stoppage or diminution of supply of water through any natural channel which has been used for purposes of irrigation within the five years next before the date of the said notification; | where such market-value is not ascertainable, the amount shall be reckoned at twelve times the amount of the diminution of the annual net profits of such property caused by the exercise of the powers conferred by this Act. | 9. Limitation of claims.—No claim for compensation for any such stoppage, diminution or damage shall be made after the expiration of one year from such stoppage, diminution or damage unless the Collector is satisfied that the claimant had sufficient cause for not making the claim within such period." }

def canalCompensationDueAndInterestText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 13"
    pdfFile := canalPdf
    pdfPage := 10
    verbatim := "13. Compensation when due.—All sums of money payable for compensation under this Part shall become due three months after the claim for such compensation is made in respect of the stoppage, diminution or damage complained of, Interest. and simple interest at the rate of six per cent. per annum shall be allowed on any such sum remaining unpaid after the said three months, except where the non-payment of such sum is caused by the wilful neglect or refusal of the claimant to receive the same." }

def canalDrainageClaimLimitationText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 62"
    pdfFile := canalPdf
    pdfPage := 23
    verbatim := "62. Limitation of such claims. No such claim shall be entertained after the expiration of one year from the occurrence of the loss complained of, unless the Collector is satisfied that the claimant had sufficient cause for not making the claim within such period." }

/-- Exact Part II & Part VII notification, valuation, interest, and limitation constants. -/
def canalPublicWaterLeadMonths : Nat := 3
def canalNaturalChannelLookbackYears : Nat := 5
def canalFallbackProfitMultiplier : Nat := 12
def canalCompensationLimitYears : Nat := 1
def canalCompensationDueMonths : Nat := 3
def canalInterestAnnualPct : Nat := 6

/-- s. 5: named effective date for public water use must be at least `3` months after notification. -/
def canalPublicWaterEffectiveValid (notifyMonth effectiveMonth : Nat) : Bool :=
  afterWait notifyMonth effectiveMonth canalPublicWaterLeadMonths

/-- s. 8: statutory fallback compensation when market value is unascertainable (`12×` annual
net-profit diminution). -/
def canalFallbackCompensation (annualNetProfitDiminution : Nat) : Nat :=
  canalFallbackProfitMultiplier * annualNetProfitDiminution

/-- ss. 9 & 62: compensation claim limitation (`1` year from stoppage/diminution/damage/loss,
unless Collector is satisfied of sufficient cause). -/
def canalCompensationClaimEntertainable
    (lossYear claimYear : Nat) (collectorSatisfiedSufficientCause : Bool) : Bool :=
  decide (lossYear ≤ claimYear) &&
  (timelyAfter lossYear claimYear canalCompensationLimitYears ||
    collectorSatisfiedSufficientCause)

/-- s. 13: `6%` simple interest accrues on compensation remaining unpaid strictly after `3`
months from claim, EXCEPT where non-payment is caused by claimant's wilful neglect or refusal. -/
def canalCompensationInterestPayable
    (claimMonth checkMonth : Nat) (unpaid : Bool) (claimantWilfulNeglectOrRefusal : Bool) : Bool :=
  unpaid && (!claimantWilfulNeglectOrRefusal) &&
  decide (claimMonth + canalCompensationDueMonths < checkMonth)

theorem canal_compensation_and_interest_rules :
    canalPublicWaterEffectiveValid 1 3 = false ∧
    canalPublicWaterEffectiveValid 1 4 = true ∧
    canalFallbackCompensation 2500 = 30000 ∧
    canalCompensationClaimEntertainable 2020 2021 false = true ∧
    canalCompensationClaimEntertainable 2020 2022 false = false ∧
    canalCompensationClaimEntertainable 2020 2022 true = true ∧
    canalCompensationInterestPayable 1 4 true false = false ∧
    canalCompensationInterestPayable 1 5 true false = true ∧
    canalCompensationInterestPayable 1 5 true true = false := by
  decide +kernel

/-! ### 6.2 Entry Notice, Water-Course Objections, Forfeiture, Seizure Sales & Drainage Rate (ss. 14, 17, 19, 20, 24, 29, 53, 54, 59) -/

def canalDwellingEntryNoticeText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 14 proviso"
    pdfFile := canalPdf
    pdfPage := 11
    verbatim := "supplied with water flowing from any canal he shall previously give the occupier of such building, court or garden at least seven days’ notice in writing of his intention to do so." }

def canalCrossingAndWaterCourseNoticesText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Sections 17, 19 & 20"
    pdfFile := canalPdf
    pdfPage := 12
    verbatim := "On receiving a statement in writing, signed by not less than five of the owners of such lands, to the effect that suitable crossings have not been provided on any canal, | shall serve notice on all the parties concerned that, on the expiration of a fortnight from the service, he will investigate the case ; | he shall give notice to the persons responsible for the maintenance of such water-course to show cause, on a day not less than fourteen days from the date of such notice, why the said supply should not be so conveyed:" }

def canalObjectionClockText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 24"
    pdfFile := canalPdf
    pdfPage := 14
    verbatim := "24. Objections to construction or transfer applied for. Within thirty days from the publication of a notice under section 22 or section 23, as the case may be, any person interested in the land or water-course to which the notice refers may apply to the Collector by petition, stating his objection to the construction or transfer for which application has been made." }

def canalWaterCourseConditionsP15Text : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 29 Third & Sixth"
    pdfFile := canalPdf
    pdfPage := 15
    verbatim := "Third.___ The proposed water-course shall be completed to the satisfaction of the Divisional Canal-officer within one year after the applicant is placed in occupation of the land. | the Collector may recover the amount, with interest thereon at the rate of six per cent. per annum from the date on which it became due, as if it were an arrear of land-revenue," }

def canalDisuseForfeitureText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 29 (final paragraph)"
    pdfFile := canalPdf
    pdfPage := 16
    verbatim := "If any of the rules and conditions prescribed by this section are not complied with, or if any water-course constructed or transferred under this Act is disused for three years continuously, the right of the applicant, or of his representative in interest, to occupy such land or water-course shall cease absolutely." }

def canalSeizedVesselSaleText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 53"
    pdfFile := canalPdf
    pdfPage := 20
    verbatim := "53. Procedure for recovery of such charges after seizure. Within a reasonable time after any seizure under section 51 or section 52, the said Canal-officer shall give notice to the owner or person in charge of the property seized that it, or such portion of it as may be necessary, will, on a day to be named in the notice, but not sooner than fifteen days from the date of the notice, be sold in satisfaction of the claim on account of which such property was seized, unless the claim be discharged before the day so named." }

def canalAbandonedVesselText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 54"
    pdfFile := canalPdf
    pdfPage := 21
    verbatim := "54. Procedure in respect of vessels abandoned and goods unclaimed. If any vessel be found abandoned in a canal, or any cargo or goods carried in a Government vessel on a canal, or stored on or, in lands or warehouses occupied for the purposes of a canal, be left unclaimed for a period of two months, the Divisional Canal-officer may take possession of the same. The officer so taking possession may publish a notice that, if such vessel and its contents, or such cargo or goods, are not claimed previously to a day to be named in the notice, not sooner than thirty days from the date of such notice, he will sell the same ;" }

def canalDrainageRateCapText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 59(1)-(2)"
    pdfFile := canalPdf
    pdfPage := 22
    verbatim := "Such rate shall be fixed, as nearly as possible, so as not to exceed either of the following limits :— (1) six per cent. per annum on the first cost of the said works, adding thereto the estimated yearly cost of the maintenance and supervision of the same, and deducting therefrom the estimated income, if any, derived from the works, excluding the said rate : (2) in the case of agricultural land, the sum which under the rules then in force for the assessment of land-revenue, might be assessed on such land on account of the increase of the annual value or produce thereof caused by the drainage-work." }

/-- Exact Parts III, VI & VII notice, objection, forfeiture, and sale clocks. -/
def canalDwellingEntryNoticeDays : Nat := 7
def canalCrossingPetitionMinOwners : Nat := 5
def canalJointWaterCourseNoticeDays : Nat := 14
def canalInterveningShowCauseMinDays : Nat := 14
def canalWaterCourseObjectionDays : Nat := 30
def canalWaterCourseCompletionYears : Nat := 1
def canalWaterCourseDisuseForfeitYears : Nat := 3
def canalSeizedSaleNoticeMinDays : Nat := 15
def canalUnclaimedGoodsWaitMonths : Nat := 2
def canalUnclaimedSaleNoticeMinDays : Nat := 30
def canalDrainageRateCostPct : Nat := 6

/-- s. 14 proviso: entry into a dwelling-house building/court/garden not supplied with canal
water requires at least `7` days' prior written notice. -/
def canalDwellingEntryValid (suppliedWithCanalWater : Bool) (noticeDay entryDay : Nat) : Bool :=
  suppliedWithCanalWater || afterWait noticeDay entryDay canalDwellingEntryNoticeDays

/-- s. 24: objection petition to Collector within `30` days from publication of s. 22 / s. 23 notice. -/
def canalObjectionTimely (pubDay objDay : Nat) : Bool :=
  timelyAfter pubDay objDay canalWaterCourseObjectionDays

/-- s. 29: right of occupation ceases absolutely if any condition is breached OR the
water-course is disused for `≥ 3` years continuously. -/
def canalOccupationRightForfeited (breachedCondition : Bool) (continuousDisuseYears : Nat) : Bool :=
  breachedCondition || decide (canalWaterCourseDisuseForfeitYears ≤ continuousDisuseYears)

/-- s. 59: annual drainage-rate dual ceiling — (1) `100 * (rate + estIncome) ≤ 6 * firstCost +
100 * estMaintSup` (avoiding underflow by moving subtracted `estIncome` to the left!), AND
(2) for agricultural land, `rate ≤ assessableLandRevIncrease`. -/
def canalDrainageRateWithinLimits
    (isAgricultural : Bool)
    (annualRate firstCost estYearlyMaintSup estIncome assessableLandRevIncrease : Nat) : Bool :=
  decide (100 * (annualRate + estIncome) ≤
    canalDrainageRateCostPct * firstCost + 100 * estYearlyMaintSup) &&
  ((!isAgricultural) || decide (annualRate ≤ assessableLandRevIncrease))

theorem canal_notices_forfeiture_and_drainage_rate :
    canalDwellingEntryValid false 0 6 = false ∧
    canalDwellingEntryValid false 0 7 = true ∧
    canalDwellingEntryValid true 0 0 = true ∧
    canalObjectionTimely 10 40 = true ∧
    canalObjectionTimely 10 41 = false ∧
    canalOccupationRightForfeited false 2 = false ∧
    canalOccupationRightForfeited false 3 = true ∧
    canalOccupationRightForfeited true 0 = true ∧
    afterWait 0 15 canalSeizedSaleNoticeMinDays = true ∧
    afterWait 0 14 canalSeizedSaleNoticeMinDays = false ∧
    afterWait 0 30 canalUnclaimedSaleNoticeMinDays = true ∧
    canalDrainageRateWithinLimits true 1000 10000 500 100 1000 = true ∧
    canalDrainageRateWithinLimits true 1001 10000 500 100 2000 = false ∧
    canalDrainageRateWithinLimits true 900 10000 500 100 800 = false := by
  decide +kernel

/-! ### 6.3 Canal Offences & Penalty Ceiling (s. 70) -/

def canalOffenceHeadsText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 70(1)-(11)"
    pdfFile := canalPdf
    pdfPage := 25
    verbatim := "70. Offences under Act.—Whoever, without proper authority and voluntarily, does any of the acts following, that is to say :— (1) damages, alters, enlarges or obstructs any canal or drainage-work ; (2) interferes with, increases or diminishes the supply of water in, or the flow of water from, through, over or under, any canal or drainage-work ;" }

def canalOffencePenaltyText : StatutoryText :=
  { act := "Canal and Drainage Act, 1873 (Act No. VIII of 1873)"
    citation := "Section 70 (penalty clause; note PDF prints 'Panalty.')"
    pdfFile := canalPdf
    pdfPage := 26
    verbatim := "(12) violates any rule made under this Act, for breach whereof a penalty may be incurred, Panalty. shall be liable, on conviction before a Magistrate of such class as the lProvincial Government directs 2in this behalf, to a fine not exceeding fifty rupees, or to imprisonment not exceeding one month, or to both." }

/-- s. 70: exact statutory penalty band for all 12 canal offence heads — imprisonment up to
`1` month, OR fine up to `Rs. 50`, OR both. -/
def canalS70OffenceBand : OrBothBand := { maxMonths := 1, maxFineRs := 50 }

theorem canal_s70_penalty_boundaries :
    canalS70OffenceBand.admits 0 0 = false ∧
    canalS70OffenceBand.admits 1 0 = true ∧
    canalS70OffenceBand.admits 0 50 = true ∧
    canalS70OffenceBand.admits 1 50 = true ∧
    canalS70OffenceBand.admits 2 0 = false ∧
    canalS70OffenceBand.admits 0 51 = false := by
  decide +kernel

/-! ## 7. Forest Act, 1927 (Act No. XVI of 1927)

Verified against `administrator2f7f6b8cfdf87e1119c78768ad083e0c-f9f08dc5fd8f.pdf`.
**Territorial extent (s. 1(2)-(3), p. 6, substituted by Ord. XXVII of 1981, s. 5 & Sch. IV):**
Extends to Sindh, Punjab, and NWFP (except the District of Hazara), with Provincial Government
power to extend by notification. -/

/-! ### 7.1 Reserved-Forest Settlement, Claims (`≥ 3` Months), Appeals (`≤ 3` Months) & Forest Governance (ss. 4, 6, 17, 22, 30, 37, 38) -/

def forestSettlementAndClaimText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 4(3) & 6(c)"
    pdfFile := forestPdf
    pdfPage := 8
    verbatim := "(3) Nothing in this section shall prevent the Provincial Government from appointing any number of officers not exceeding three, not more than one of whom shall be a person holding any forest-office except as aforesaid, to perform the duties of a Forest Settlement-officer under this Act. | (c) fixing a period of not less than three months from the date of such proclamation, and requiring every person claiming any right mentioned in section 4 or section, 5 within such period either to present to the Forest Settlement officer a written notice specifying or to appear before him and state, the nature of such right and the amount and particulars of the compensation (if any) claimed in respect thereof." }

def forestAppealAndCourtText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 17 & 18(4)"
    pdfFile := forestPdf
    pdfPage := 11
    verbatim := "17. Appeal from order passed under section 11, section 12, section 15 or section 16.— Any person who has made a claim under this Act, or any Forest-officer or other person generally or specially empowered by the Provincial Government in this behalf, may, within three months from the date of the order passed on such claim by the Forest Settlement-officer under section 11, section 12, section 15 or section 16, present an appeal from such order to such officer of the Revenue Department, of rank not lower than that of a Collector, as the Provincial Government may, by notification in the official Gazette, appoint to hear appeals from such orders: Provided that the Provincial Government may establish a Court (hereinafter called the Forest Court) composed of three persons to be appointed by the Provincial Government, and, when the Forest Court has been so established, all such appeals shall be presented to it. | (4) The order passed on the appeal by such officer or Court, or by the majority of the members of such Court, as the case may be, shall, subject only to revision by the Provincial Government, be final." }

def forestRevisionWindowText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 22"
    pdfFile := forestPdf
    pdfPage := 12
    verbatim := "22. Power to revise arrangement made under section 15 or section 18.—The Provincial Government may, within five years from the publication of any notification under section 20, revise any arrangement made under section 15 or section 18," }

def forestProtectedClosureText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 30(b)"
    pdfFile := forestPdf
    pdfPage := 15
    verbatim := "(b) declare that any portion of such forest specified in the notification shall be closed for such term, not exceeding thirty years, as the Provincial Government thinks fit, and that the rights of private persons, if any, over such portion shall be suspended during such terms, provided that the remainder of such forest be sufficient, and in a locality reasonably convenient, for the due exercise of the rights suspended in the portion so closed;" }

def forestExpropriationAndOwnersText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 37(2) & 38(1)"
    pdfFile := forestPdf
    pdfPage := 18
    verbatim := "(2) The owner of any forest or land comprised in any notification under section 35 may, at any time not less than three or more than twelve years from the date thereof, require that such forest or land shall be acquired for public purposes, and the Provincial Government shall require such forest or land accordingly. 38. Protection of forests at request of owners.___(1) The owner of any land or, if there more than one owner thereof, the owners of shares therein amounting in the aggregate at least two-thirds thereof may, with a view to the formation or conservation of forests thereon, represent in writing to the Collector their desire:" }

/-- Exact reserved/protected/private forest settlement clocks and panel sizes. -/
def forestSettlementPanelMaxOfficers : Nat := 3
def forestSettlementPanelMaxForestOfficers : Nat := 1
def forestProclamationClaimMinMonths : Nat := 3
def forestSettlementAppealMaxMonths : Nat := 3
def forestCourtSize : Nat := 3
def forestRevisionMaxYears : Nat := 5
def forestProtectedClosureMaxYears : Nat := 30
def forestOwnerAcquisitionMinYears : Nat := 3
def forestOwnerAcquisitionMaxYears : Nat := 12

/-- s. 4(3): valid Forest Settlement-officer panel (`1 ≤ total ≤ 3`, `forestOfficers ≤ 1`,
and `forestOfficers ≤ total`). -/
def forestSettlementPanelValid (totalOfficers forestOfficers : Nat) : Bool :=
  inRange 1 forestSettlementPanelMaxOfficers totalOfficers &&
  decide (forestOfficers ≤ forestSettlementPanelMaxForestOfficers) &&
  decide (forestOfficers ≤ totalOfficers)

/-- s. 6(c): proclamation claim period fixed by Forest Settlement-officer must be `≥ 3` months. -/
def forestProclamationPeriodValid (fixedMonths : Nat) : Bool :=
  decide (forestProclamationClaimMinMonths ≤ fixedMonths)

/-- s. 17: appeal from Forest Settlement-officer order under ss. 11, 12, 15, or 16 must be
presented within `3` months (note: Limitation Act, 1908 ss. 4 & 12(2) overlays apply where
appeals lie to the Forest Court or revenue appellate authority). -/
def forestSettlementAppealTimely (orderMonth appealMonth : Nat) : Bool :=
  timelyAfter orderMonth appealMonth forestSettlementAppealMaxMonths

/-- s. 30(b): closing a portion of a protected forest is valid only if term `≤ 30` years AND
the remainder of the forest is sufficient and reasonably convenient for suspended rights. -/
def forestProtectedClosureValid
    (closureYears : Nat) (remainderSufficientAndConvenient : Bool) : Bool :=
  decide (closureYears ≤ forestProtectedClosureMaxYears) && remainderSufficientAndConvenient

/-- s. 37(2): owner of s. 35 notified forest may require compulsory acquisition only between
`3` and `12` years (inclusive) from the s. 35 notification (`3 ≤ elapsed ≤ 12`). -/
def forestOwnerAcquisitionWindowOpen (notifyYear requestYear : Nat) : Bool :=
  decide (notifyYear ≤ requestYear) &&
  inRange forestOwnerAcquisitionMinYears forestOwnerAcquisitionMaxYears (requestYear - notifyYear)

/-- s. 38(1): joint owners requesting Collector protection must hold at least `2/3` of shares. -/
def forestJointOwnerRequestValid (requestingShares totalShares : Nat) : Bool :=
  atLeastFraction 2 3 requestingShares totalShares

theorem forest_settlement_and_governance_boundaries :
    forestSettlementPanelValid 3 1 = true ∧
    forestSettlementPanelValid 3 2 = false ∧
    forestSettlementPanelValid 4 1 = false ∧
    forestProclamationPeriodValid 2 = false ∧
    forestProclamationPeriodValid 3 = true ∧
    forestSettlementAppealTimely 1 4 = true ∧
    forestSettlementAppealTimely 1 5 = false ∧
    forestProtectedClosureValid 30 true = true ∧
    forestProtectedClosureValid 31 true = false ∧
    forestProtectedClosureValid 10 false = false ∧
    forestOwnerAcquisitionWindowOpen 2020 2022 = false ∧
    forestOwnerAcquisitionWindowOpen 2020 2023 = true ∧
    forestOwnerAcquisitionWindowOpen 2020 2032 = true ∧
    forestOwnerAcquisitionWindowOpen 2020 2033 = false ∧
    forestJointOwnerRequestValid 1 3 = false ∧
    forestJointOwnerRequestValid 2 3 = true := by
  decide +kernel

/-! ### 7.2 Forest Offence Penalty Ceilings, Arrest, Summary Trial & Compounding (ss. 26, 33, 42, 51, 62–64, 67, 68, 77, 79) -/

def forestS26PenaltyText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 26(1) (penalty clause)"
    pdfFile := forestPdf
    pdfPage := 14
    verbatim := "shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both, in addition to such compensation for damage done to the forest as the convicting Court may direct to be paid." }

def forestS33PenaltyText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 33(1) (penalty clause)"
    pdfFile := forestPdf
    pdfPage := 17
    verbatim := "shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both." }

def forestS42TransitPenaltyText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 42(1)-(2)"
    pdfFile := forestPdf
    pdfPage := 21
    verbatim := "42. Penalty for breach of rules made under section 41.___(1) The Provincial Government may by such rules prescribe as penalties for the contravention thereof imprisonment for a term which may extend to six months, or fine which may extend to five hundred rupees, or both. (2) Such rules may provide that penalties which are double of those mentioned in sub-section (1) may be inflicted in cases where the offence is committed after sunset and before sunrise, or after preparation for resistance to lawful authority, or where the offender has been previously convicted of a like offence." }

def forestS51DriftPenaltyText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 51(2)"
    pdfFile := forestPdf
    pdfPage := 23
    verbatim := "(2) The Provincial Government may prescribe, as penalties for the contravention of any rules made under this section, imprisonment for a term which may extend to six months, or fine which may extend to five hundred rupees, or both." }

def forestS62WrongfulSeizureText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 62"
    pdfFile := forestPdf
    pdfPage := 24
    verbatim := "62. Punishment for wrongful seizure.—Any Forest-officer or Police-officer who vexatiously and unnecessarily seizes any property on pretence of seizing property liable to confiscation under this Act shall be punishable with imprisonment for a term which may extend to six months, or with fine which may extend to five hundred rupees, or with both." }

def forestS63S64S67S68P25Text : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 63, 64(1), (3), 67 & 68(1) (opening), (a)"
    pdfFile := forestPdf
    pdfPage := 25
    verbatim := "shall be punishable with imprisonment for a term which may extend to two years, or fine, or with both. 64. Power to arrest without warrant.___(1) Any Forest-officer or Police-officer may without orders from a Magistrate and without a warrant, arrest any person against whom a reasonable suspicion exists of his having been concerned in any forest-offence punishable with imprisonment for one month or upwards. | (3) Nothing in this section shall be deemed to authorise such arrest for any act which is an offence under Chapter IV unless such act has been prohibited under clause (c) of section 30. | 67. Power to try offences summarily.—The District Magistrate or any Magistrate of the first class specially empowered in this behalf by the Provincial Government may try summarily, under the Code of Criminal Procedure, 1898 (V of 1898), any forest-offence punishable with imprisonment for a term not exceeding six months, or fine not exceeding five hundred rupees, or both. | 68. Power to compound offences.___(1) The Provincial Government may, by notification in the official Gazette, empower a Forest officer____ | (a) to accept from any person against whom a reasonable suspicion exists that he has committed any forest-offence, other than an offence specified in section 62 or section 63 a sum of money by way of compensation for the offence which such person is suspected to have committed, and" }

def forestS68CompoundingCapText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 68(3)"
    pdfFile := forestPdf
    pdfPage := 26
    verbatim := "(3) A Forest-officer shall not be empowered under this section unless he is a Forest-officer of a rank not inferior to that of a Ranger and is in receipt of a monthly salary amounting to at least one hundred rupees, and the sum of money accepted as compensation under clause (a) of sub-section (1) shall in no case exceed the sum of fifty rupees." }

def forestS77ResidualPenaltyText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 77"
    pdfFile := forestPdf
    pdfPage := 27
    verbatim := "77. Penalties for breach of rules. Any person contravening any rule under this Act, for the contravention of which no special penalty is provided, shall be punishable with imprisonment for a term which may extend to one month, or fine which may extend to five hundred rupees, or both." }

def forestS79FailureToAssistText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 79(2) (penalty clause)"
    pdfFile := forestPdf
    pdfPage := 29
    verbatim := "shall be punishable with imprisonment for a term which may extend to one month, or with fine which may extend to two hundred rupees, or with both." }

/-- Exact Forest Act offence penalty bands. -/
def forestS26ReservedBand : OrBothBand := { maxMonths := 6, maxFineRs := 500 }
def forestS33ProtectedBand : OrBothBand := { maxMonths := 6, maxFineRs := 500 }
def forestS42TransitBaseBand : OrBothBand := { maxMonths := 6, maxFineRs := 500 }
def forestS42TransitDoubleBand : OrBothBand := { maxMonths := 12, maxFineRs := 1000 }
def forestS51DriftRuleBand : OrBothBand := { maxMonths := 6, maxFineRs := 500 }
def forestS62WrongfulSeizureBand : OrBothBand := { maxMonths := 6, maxFineRs := 500 }
def forestS63MarkOffenceMaxMonths : Nat := 24 -- 2 years; fine has no fixed statutory cap
def forestS77ResidualRuleBand : OrBothBand := { maxMonths := 1, maxFineRs := 500 }
def forestS79AssistFailureBand : OrBothBand := { maxMonths := 1, maxFineRs := 200 }

/-- s. 42(1)-(2): effective transit-rule penalty ceiling. Section 42(2) says the rules **may**
provide double penalties where the offence is committed between sunset and sunrise, after
preparation for resistance to lawful authority, or after a prior conviction of a like offence;
the doubling is not automatic. `rulesProvideDoubling` records whether the applicable s. 41 rules
actually provide doubling for the aggravating circumstance present; without it the base
`6` months / `Rs. 500` ceiling applies. -/
def forestS42EffectiveBand
    (rulesProvideDoubling : Bool)
    (afterSunsetBeforeSunrise preparedResistance priorLikeConviction : Bool) : OrBothBand :=
  if rulesProvideDoubling &&
     (afterSunsetBeforeSunrise || preparedResistance || priorLikeConviction) then
    forestS42TransitDoubleBand
  else
    forestS42TransitBaseBand

/-- s. 64(1), (3): warrantless arrest is permitted only (i) by a Forest-officer or
Police-officer, (ii) of a person against whom a **reasonable suspicion** exists of having been
concerned in a forest-offence, (iii) where that offence is punishable with imprisonment for
`≥ 1` month, and (iv) unless the act is a Chapter IV (protected forest) offence not prohibited
under s. 30(c). -/
def forestWarrantlessArrestAllowed
    (isForestOrPoliceOfficer reasonableSuspicion : Bool)
    (maxImprisonmentMonths : Nat) (isChapterIVOffence prohibitedUnderS30c : Bool) : Bool :=
  isForestOrPoliceOfficer && reasonableSuspicion &&
  decide (1 ≤ maxImprisonmentMonths) && ((!isChapterIVOffence) || prohibitedUnderS30c)

/-- s. 67: summary trial eligibility (`maxMonths ≤ 6` and `maxFineRs ≤ 500`). -/
def forestSummaryTrialEligible (b : OrBothBand) : Bool :=
  decide (b.maxMonths ≤ 6) && decide (b.maxFineRs ≤ 500)

/-- s. 68(1)(a), (3): compounding of forest-offences by accepting compensation.
* Excluded offences: s. 62 (wrongful seizure) and s. 63 (counterfeiting/defacing marks).
* The officer must be **empowered by Provincial Government notification** in the official
  Gazette (s. 68(1)), and s. 68(3) allows that only for an officer of rank at least Ranger with
  a monthly salary `≥ Rs. 100`.
* A **reasonable suspicion** must exist that the person committed the forest-offence.
* Compensation ceiling: in no case exceeding `Rs. 50`.
(Release of seized property on payment of its value under s. 68(1)(b) is not modeled.) -/
def forestCompoundingOfficerMinSalaryRs : Nat := 100
def forestCompoundingMaxCompensationRs : Nat := 50

def forestOffenceCompoundable
    (isS62OrS63 : Bool)
    (empoweredByNotification reasonableSuspicion : Bool)
    (officerAtLeastRanger : Bool)
    (officerMonthlySalaryRs : Nat)
    (compensationRs : Nat) : Bool :=
  (!isS62OrS63) &&
  empoweredByNotification && reasonableSuspicion &&
  officerAtLeastRanger &&
  decide (forestCompoundingOfficerMinSalaryRs ≤ officerMonthlySalaryRs) &&
  decide (compensationRs ≤ forestCompoundingMaxCompensationRs)

/-- **Doubling, summary-trial, arrest and compounding checks (ss. 42, 64, 67, 68):** the s. 42(2)
band doubles both s. 42(1) ceilings, but applies to a night offence only where the rules
provide doubling; base bands (`6` mos / `Rs. 500`) are summarily triable while the doubled band
is not; warrantless arrest needs a Forest/Police officer and reasonable suspicion as well as the
`1`-month threshold and the Chapter IV / s. 30(c) gate; compounding needs notification,
reasonable suspicion, Ranger rank and `Rs. 100` salary, is capped at `Rs. 50`, and is
unavailable for s. 62 / s. 63 offences. -/
theorem forest_offences_summary_trial_and_compounding :
    forestS42TransitDoubleBand.maxMonths = 2 * forestS42TransitBaseBand.maxMonths ∧
    forestS42TransitDoubleBand.maxFineRs = 2 * forestS42TransitBaseBand.maxFineRs ∧
    forestSummaryTrialEligible forestS26ReservedBand = true ∧
    forestSummaryTrialEligible forestS33ProtectedBand = true ∧
    forestSummaryTrialEligible forestS42TransitBaseBand = true ∧
    forestSummaryTrialEligible forestS42TransitDoubleBand = false ∧
    forestSummaryTrialEligible forestS77ResidualRuleBand = true ∧
    forestSummaryTrialEligible forestS79AssistFailureBand = true ∧
    forestS42EffectiveBand true true false false = forestS42TransitDoubleBand ∧
    forestS42EffectiveBand false true false false = forestS42TransitBaseBand ∧
    forestS42EffectiveBand true false false false = forestS42TransitBaseBand ∧
    forestWarrantlessArrestAllowed true true 6 false false = true ∧
    forestWarrantlessArrestAllowed true true 6 true false = false ∧
    forestWarrantlessArrestAllowed true true 6 true true = true ∧
    forestWarrantlessArrestAllowed true false 6 false false = false ∧
    forestWarrantlessArrestAllowed false true 6 false false = false ∧
    forestWarrantlessArrestAllowed true true 0 false false = false ∧
    forestOffenceCompoundable false true true true 100 50 = true ∧
    forestOffenceCompoundable false true true true 100 51 = false ∧
    forestOffenceCompoundable false true true true 99 50 = false ∧
    forestOffenceCompoundable false false true true 100 50 = false ∧
    forestOffenceCompoundable false true false true 100 50 = false ∧
    forestOffenceCompoundable true true true true 500 10 = false := by
  decide +kernel

/-! ### 7.3 Drift-Timber, Seizure/Confiscation, Lien Surplus & Cattle-Trespass Clocks/Fines (ss. 46, 47, 57, 59, 71, 83) -/

def forestDriftTimberClocksText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 46 & 47(3)"
    pdfFile := forestPdf
    pdfPage := 22
    verbatim := "46. Notice to claimants of drift timber.—Public notice shall from time to time be given by the Forest-officer of timber collected under section 45. Such notice shall contain a description of the timber, and shall require any person claiming the same to present to such officer, within a period not less than two months from the date of such notice, a written statement of such claim. | (3) Any person whose claim has been rejected under this section may, within three months from the date of such rejection, institute a suit to recover possession of the timber claimed by him;" }

def forestSeizureClocksText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Sections 57 (with proviso) & 59"
    pdfFile := forestPdf
    pdfPage := 24
    verbatim := "57. Procedure when offender not known, or cannot be found.—When the offender is not known or cannot be found, the Magistrate may, if he finds that an offence has been committed, order the property in respect of which the offence has been committed to be confiscated and taken charge of by the Forest-officer, or to be made over to the person whom the Magistrate deems to be entitled to the same: | Provided that no such order shall be made until the expiration of one month from the date of seizing such property, or without hearing the person, if any, claiming any rig thereto, and the evidence, if any, which he may produce in support of his claim. | 59. Appeal from orders under section 55, section 56 or section 57.—The officer made the seizure under section 52, or any of his official superiors, or any person, claiming to be interested in the property so seized, may, within one month from the date of any order passed under section 55, section 56 or section 57, appeal therefrom to the Court to which orders made by such Magistrate are ordinarily appealable, and the order passed on such appeal shall be final." }

def forestCattleTrespassFinesText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 71"
    pdfFile := forestPdf
    pdfPage := 26
    verbatim := "71. Power to alter fines fixed under that Act.—The Provincial Government may, notification in the official Gazette, direct that, in lieu of the fines fixed under section 12 of the Cattle-trespass Act, 1871 (I of 1871),, there shall be levied for each head of cattle impounded under section 70 of this Act such fines as it thinks fit, but not exceeding following, that is to say:___ For each elephant .. .. .. ten rupees. For each buffalo or camel .. .. two rupees. For each horse, mare, gelding, pony, colt, filly, mule, bull, bullock, cow, or heifer .. .. one rupee. For each calf, ass, pig, ram, ewe, sheep, lamb, goat or kid .. .. .. eight annas." }

def forestLienSurplusText : StatutoryText :=
  { act := "Forest Act, 1927 (Act No. XVI of 1927)"
    citation := "Section 83(3)"
    pdfFile := forestPdf
    pdfPage := 29
    verbatim := "(3) The surplus, if any, if not claimed within two months from the date of the sale by the person entitled thereto, shall be forfeited to Government." }

/-- Exact drift-timber, seizure, confiscation-appeal, and lien-surplus clocks (in months). -/
def forestDriftNoticeMinMonths : Nat := 2
def forestDriftSuitMaxMonths : Nat := 3
def forestUnknownOffenderConfiscationWaitMonths : Nat := 1
def forestConfiscationAppealMaxMonths : Nat := 1
def forestLienSurplusClaimMaxMonths : Nat := 2

/-- s. 57 with proviso: when the offender is unknown or cannot be found, the Magistrate may
order confiscation only if he finds that a forest offence has been committed, only after `1`
month from seizure, and only after hearing the claimant **if any**.
`anyClaimantHeardOrNoneAppeared` is `true` when every person claiming a right to the property
was heard with his evidence, or when no claimant came forward. -/
def forestUnknownOffenderConfiscationAllowed
    (magistrateFindsOffenceCommitted : Bool)
    (seizureMonth orderMonth : Nat) (anyClaimantHeardOrNoneAppeared : Bool) : Bool :=
  magistrateFindsOffenceCommitted && anyClaimantHeardOrNoneAppeared &&
  afterWait seizureMonth orderMonth forestUnknownOffenderConfiscationWaitMonths

/-- s. 59: appeal from s. 55, s. 56, or s. 57 confiscation/disposal order within `1` month. -/
def forestConfiscationAppealTimely (orderMonth appealMonth : Nat) : Bool :=
  timelyAfter orderMonth appealMonth forestConfiscationAppealMaxMonths

/-- s. 71: cattle-trespass animal tiers with exact ceilings in **annas** (`16 annas = 1 rupee`,
so `8 annas = half a rupee`). -/
inductive ForestCattleTier where
  | elephant
  | buffaloOrCamel
  | horseMuleBullCowHeifer
  | calfAssPigSheepGoatKid
  deriving DecidableEq, Repr

/-- Exact s. 71 maximum fine per head in annas (`16 annas = Rs. 1`):
`160` (`Rs. 10`), `32` (`Rs. 2`), `16` (`Rs. 1`), `8` (`8 annas = Rs. 0.50`). -/
def forestCattleMaxFineAnnas : ForestCattleTier → Nat
  | .elephant               => 160
  | .buffaloOrCamel         => 32
  | .horseMuleBullCowHeifer => 16
  | .calfAssPigSheepGoatKid => 8

/-- **Seizure, lien and cattle-fine checks (ss. 57, 59, 71, 83(3)):** a s. 57 confiscation is
premature in the month of seizure, permitted a month later where the offence is found and any
claimant was heard (or none appeared), and barred if a claimant was not heard or no offence is
found; the `1`-month s. 59 appeal and `2`-month s. 83(3) surplus clocks; and the s. 71 anna
ceilings. -/
theorem forest_seizure_drift_and_cattle_fines :
    forestUnknownOffenderConfiscationAllowed true 1 1 true = false ∧
    forestUnknownOffenderConfiscationAllowed true 1 2 true = true ∧
    forestUnknownOffenderConfiscationAllowed true 1 2 false = false ∧
    forestUnknownOffenderConfiscationAllowed false 1 2 true = false ∧
    forestConfiscationAppealTimely 2 3 = true ∧
    forestConfiscationAppealTimely 2 4 = false ∧
    timelyAfter 5 7 forestLienSurplusClaimMaxMonths = true ∧
    timelyAfter 5 8 forestLienSurplusClaimMaxMonths = false ∧
    forestCattleMaxFineAnnas .elephant = 10 * 16 ∧
    forestCattleMaxFineAnnas .buffaloOrCamel = 2 * 16 ∧
    forestCattleMaxFineAnnas .horseMuleBullCowHeifer = 16 ∧
    2 * forestCattleMaxFineAnnas .calfAssPigSheepGoatKid =
      forestCattleMaxFineAnnas .horseMuleBullCowHeifer := by
  decide +kernel

/-! ## 8. Cross-Statute Structural Harmonies & Contrasts

These theorems establish exact cross-statute invariants verified directly from the seven
primary-source PDFs without relying on any axioms. -/

/-- **19th-century `6%` statutory interest harmony:** Trusts Act, 1882 s. 23(b)-(d) and
Canal and Drainage Act, 1873 ss. 13 & 29 Sixth share the exact `6%` per annum rate, while
dwelling-house entry notices in Canal Act s. 14 proviso and Land-Revenue Act s. 30 proviso
share the exact `7`-day written-notice floor. -/
theorem cross_statute_interest_and_dwelling_notice_harmony :
    trustBreachAnnualInterestPct = canalInterestAnnualPct ∧
    trustBreachAnnualInterestPct = 6 ∧
    canalDwellingEntryNoticeDays = lraDwellingEntryNoticeDays ∧
    canalDwellingEntryNoticeDays = 7 := by
  decide +kernel

/-- **20-year Easement symmetry and 3× Government multiplier:** Easements Act, 1882 aligns
private prescriptive acquisition (`s. 15`), non-enjoyment extinction (`s. 47`), and license
non-use deemed revocation (`s. 62(h)`) at exactly `20` years, while Government prescription
(`60` years) is exactly `3×` that period. -/
theorem cross_section_easements_20_60_symmetry :
    easementPrivatePrescriptionYears = easementNonEnjoymentExtinctionYears ∧
    easementNonEnjoymentExtinctionYears = licenseNonUseRevocationYears ∧
    easementGovernmentPrescriptionYears = 3 * easementPrivatePrescriptionYears := by
  decide +kernel

/-- **Local-government governance contrast (Cantonments Act 1924 vs. ICT Local Government Act 2015):**
* Cantonments Boards serve a `4`-year term (`s. 19I(1)`), fill Vice-President vacancies within
  `60` days (`s. 19H(3)`), enforce a uniform `≥ 25`-year candidate floor (`s. 19F(1)(b)`), and
  carry an explicit statutory quorum (`s. 39`) and casting vote (`s. 43(2)`).
* ICT Local Governments serve a `5`-year term (`s. 29(1)`), fill Mayor/Chairman/reserved
  vacancies within `45` days (`s. 31(1)`), carve out youth candidates (`18 ≤ age < 25`), and
  leave numeric quorum and general municipal appeal clocks to subordinate rules/bye-laws. -/
theorem cross_statute_local_gov_contrast :
    cantonmentMemberTermYears < ictLgTermYears ∧
    ictLgOfficeVacancyDays < cantonmentVpVacancyDays ∧
    cantonmentCandidateMinAge = ictLgGeneralCandidateMinAge ∧
    ictLgCandidateAgeEligible true 20 = true ∧
    cantonmentNumericCandidateQualified 20 false false 0 false 0 0 = false ∧
    ictLgHasStatutoryNumericQuorum = false ∧
    ictLgHasStatutoryMunicipalAppealClock = false := by
  decide +kernel

/-- **Appeal-clock ladder and maximum-fine ladder:**
* Appeal clocks (days): Cantonments Sch. V s. 206 (`21`) < LRA s. 162(a) Collector (`30`), which
  equals the Cantonments s. 87 tax-appeal clock and the ICT LG s. 45 IHC appeal clock (`30`)
  < LRA s. 162(b) Commissioner (`60`) < LRA s. 162(c) Board of Revenue (`90`).
* Maximum fines only (imprisonment ceilings are not compared here): Canal s. 70 (`Rs. 50`) <
  Forest s. 79 (`Rs. 200`) < Forest s. 26 (`Rs. 500`) < Forest s. 42(2) doubled band
  (`Rs. 1,000`) < ICT LG Fifth Schedule Part-III (`Rs. 25,000`) < Part-II (`Rs. 100,000`) <
  Part-I (`Rs. 500,000`). -/
theorem cross_statute_appeal_and_penalty_ladders :
    cantonmentScheduleVAppealDays .s206SlaughterHouseRestriction < lraAppealLimitDays .collector ∧
    lraAppealLimitDays .collector = cantonmentTaxAppealDays ∧
    lraAppealLimitDays .collector = ictLgIhcAppealDays ∧
    lraAppealLimitDays .collector < lraAppealLimitDays .commissioner ∧
    lraAppealLimitDays .commissioner < lraAppealLimitDays .boardOfRevenue ∧
    canalS70OffenceBand.maxFineRs < forestS79AssistFailureBand.maxFineRs ∧
    forestS79AssistFailureBand.maxFineRs < forestS26ReservedBand.maxFineRs ∧
    forestS26ReservedBand.maxFineRs < forestS42TransitDoubleBand.maxFineRs ∧
    forestS42TransitDoubleBand.maxFineRs < ictLgFifthSchPartIIIBand.maxFineRs ∧
    ictLgFifthSchPartIIIBand.maxFineRs < ictLgFifthSchPartIIBand.maxFineRs ∧
    ictLgFifthSchPartIIBand.maxFineRs < ictLgFifthSchPartIBand.maxFineRs := by
  decide +kernel

/-- **Universal penalty containment (Canal s. 70 ⊂ Forest s. 26 ⊂ Forest s. 42(2) ⊂ ICT LG
Part-II ⊂ ICT LG Part-I):** four step-by-step implications: a sentence (months, fine)
admissible under each band is admissible under the next one in this chain, so by composition
one admissible under Canal s. 70 is admissible under every later band. -/
theorem cross_statute_penalty_band_nesting {m f : Nat} :
    (canalS70OffenceBand.admits m f = true → forestS26ReservedBand.admits m f = true) ∧
    (forestS26ReservedBand.admits m f = true → forestS42TransitDoubleBand.admits m f = true) ∧
    (forestS42TransitDoubleBand.admits m f = true → ictLgFifthSchPartIIBand.admits m f = true) ∧
    (ictLgFifthSchPartIIBand.admits m f = true → ictLgFifthSchPartIBand.admits m f = true) :=
  ⟨OrBothBand.widen (by decide +kernel : 1 ≤ 6) (by decide +kernel : 50 ≤ 500),
   OrBothBand.widen (by decide +kernel : 6 ≤ 12) (by decide +kernel : 500 ≤ 1000),
   OrBothBand.widen (by decide +kernel : 12 ≤ 36) (by decide +kernel : 1000 ≤ 100000),
   OrBothBand.widen (by decide +kernel : 36 ≤ 84) (by decide +kernel : 100000 ≤ 500000)⟩

end Statutes.LocalGovAndLand
