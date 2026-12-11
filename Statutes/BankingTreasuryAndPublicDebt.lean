import Statutes.Source

/-! # Banking, Treasury and Public Debt Statutes — Governance, Thresholds, Clocks, Coinage and Immunities

Formalization of exact statutory governance, shareholding and takeover thresholds, public-debt,
savings and provident-fund clocks and caps, coinage tolerances and legal-tender rules,
foreign-investment guarantees, and the Vienna-Convention diplomatic and consular immunity matrix
across ten federal statutes, each read directly from its official primary-source PDF in
`src-data/pdfs/`:

1. **Banks (Nationalization) Act, 1974 (Act No. XIX of 1974)** — ss. 5(6) / 5A(1) share-sale
   thresholds (up to 49% sold: Act suspended; not less than 51% sold: Act ceases to apply);
   s. 6(1) compensation bonds (15-year redemption window, bank rate + 1%, sub-Rs. 100 remainder in
   cash); s. 7 provisos (six-working-day average for State Bank shares, Rs. 100 per par-acquired
   share); s. 11(1)–(3) Board (President + 5 to 7 other members incl. ≥ 1 privately elected
   director; 3-year term, one "second and final" 3-year term; removal only for misconduct or
   incapacity); s. 11(12) eight ineligibility grounds and the State Bank panel requirement for
   Chairman and President; s. 12(3) Rs. 500,000 write-off disclosure; s. 17 dividend
   preconditions; s. 22 five-year imprisonment ceiling and sanction to prosecute.
2. **National Bank of Pakistan Ordinance, 1949 (Ordinance No. XIX of 1949)** — s. 4(1) Rs. 10
   shares; s. 9 Government's ≥ 25% subscription at par; ss. 13–15 two Local Boards, ten-Director
   Central Board (MD + 4 elected + 5 Government) and seven-member Local Boards; s. 16 Managing
   Director (≤ 5-year term, six months' notice, re-appointment without limit); s. 17 Rs. 10,000
   share qualification, absence rule ("whichever is longer"), six-year continuous-office cap with
   three-year break / cooling-off; s. 18(1) removal by holders of more than half the paid-up
   capital; s. 20(1) retirement of the number nearest one third; s. 22(1) general meeting not
   before the first week of March on accounts to 31 December; s. 24(1) three-month registration,
   one vote per ten shares capped at ten votes; s. 26A(1a) SME loans over one and up to five years
   within 5% of deposits; s. 27(1) at most two elected auditors.
3. **Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002
   (Ordinance No. CIII of 2002)** — s. 4 disclosure above 10% within two working days and the 25%
   creeping allowance; s. 5(1) mandatory public offer above 25% or on acquisition of control;
   s. 6 consolidation band (above 25%, below 51%) with twelve-month proviso; s. 9 newspaper and
   two-working-day Commission filing; s. 13 two-working-day offer letter, sixtieth-day acceptance,
   10% insider exclusion, 30-day completion (+ ≤ 30 days' extension), twelve-month offer bars and
   two-year disposal bar; s. 14 seven-day list, 30% board-representation threshold, 10-day /
   30-day / 7-day board clocks; s. 15(2)(c) 45-day report; s. 16 competitive bids (21 days, higher
   price, not fewer shares, 10-day response); ss. 16(6) / 17 seven-working-day revision windows;
   s. 20 21-day escrow at 100% less 90% of security, six-month refund; ss. 21–22 one-tenth
   complaint threshold and seven days' notice; s. 26 three-year / two-year debarments and the
   Rs. 50 million + Rs. 200,000 per day penalty; s. 29A fifteen-day consultation and Rs. 30
   million + Rs. 100,000 per day regulation fines.
4. **Public Debt Act, 1944 (Act No. XVIII of 1944)** — s. 9 summary vesting after six months for
   holdings up to Rs. 5,000 (Rs. 25,000 for Post Office Savings Certificates); s. 10 Rs. 5,000
   minor / insane-holder ceiling; s. 12(4) six-month standstill; s. 16(1) security capped at twice
   the value; s. 22 no interest after the earliest demand date; s. 24 six-year limitation on
   interest; s. 27 six-month imprisonment ceiling, cognizance on the Bank's complaint only.
5. **Provident Funds Act, 1925 (Act No. XIX of 1925)** — s. 2(c) closed list of dependants;
   s. 3(1) absolute immunity of compulsory deposits from assignment, charge and attachment;
   s. 4(1) order of payment and the Rs. 5,000 probate line; s. 5(1) exclusive right of the
   nominee, lapse on predecease, substitute nominee; s. 6 deductions capped at the employer's
   contributions and the five-year resignation window.
6. **Government Savings Banks Act, 1873 (Act No. V of 1873)** — s. 4(2)–(3) nominee's exclusive
   right and its lapse; s. 4(5) summary payment up to Rs. 25,000 after three months; s. 8
   Rs. 3,000 court-fee exclusion; s. 10 payment to the minor or his guardian; s. 12 payments for
   an incapable depositor.
7. **Post Office National Savings Certificates Ordinance, 1944 (Ordinance No. XLII of 1944)** —
   s. 3 consent-only inter vivos transfers; s. 4(1) death of holder (limits borrowed from s. 4(5)
   of the 1873 Act; court-fee exclusion pegged to the maximum holding); s. 5(3) order of payees
   for a minor's certificate; s. 6(2)(a) no interest on excess holdings.
8. **Pakistan Coinage Act, 1906 (Act No. III of 1906)** — s. 6 one-rupee denomination floor;
   s. 13(1) unlimited legal tender of undefaced full-weight coins; s. 13(2) nine commemorative
   gold and silver coins with their specified weights and the one-fortieth loss tolerance;
   s. 15A calling in; s. 15AA demonetisation of 1, 2, 5, 10, 25 and 50 paisa coins; ss. 16–19
   cutting of diminished or defaced silver coin; s. 21(2)(c) 2% / 5% reasonable-wear floors.
9. **Foreign Private Investment (Promotion and Protection) Act, 1976 (Act No. XLII of 1976)** —
   s. 1(3) 1 September 1954 cut-off; s. 2(1)(b)–(c) foreign private investor and the dual-national
   banking / insurance exclusion; s. 4 full foreign-exchange deposit; s. 5(2) acquisition only by
   due process with adequate compensation in the currency of origin; s. 6(a) uncapped
   repatriation; s. 8(2) tax parity; s. 10 one-year sunset.
10. **Diplomatic and Consular Privileges Act, 1972 (Act No. IX of 1972)** — s. 2(1) scheduled
    Articles only ("subject to the other provisions of this Act"); s. 2(2)–(3) deemed State
    waivers; s. 3 reciprocity-based Federal Government withdrawal power by Gazette notification;
    First Schedule (Vienna Convention 1961) Arts. 22, 29, 31, 32, 37, 38, 39: premises, arrest, the
    criminal / civil / administrative immunity matrix for diplomatic agents, families,
    administrative and technical staff, service staff and private servants, the three civil
    exceptions, express waiver, separate waiver of execution, residual functional immunity; Second
    Schedule (Vienna Convention 1963) Arts. 1, 31, 41, 43, 44, 45, 53, 57, 58, 71: fire exception,
    grave-crime exception, purely functional consular immunity and its two civil carve-outs,
    evidence compellability across career/honorary/local/gainfully-occupied categories, written
    express waiver, perpetual functional immunity.

## Key primary-source findings verified directly in the official PDFs
* **Takeovers Ordinance, 2002:** the mandatory public-offer trigger is **more than 25%** (s. 5(1))
  — not 30%. Thirty per cent appears only in s. 14(8) as the *board-representation* threshold.
  The **Securities Act, 2015** (Schedule: "The whole Ordinance") repeals the Ordinance and its
  s. 111 moves the trigger to **more than 30%**; both are quoted here from the Securities Act PDF
  as a supersession note. On one literal reading of s. 16(6) ("within seven working days prior to"
  closure) against s. 17 ("up to seven working days prior to" closure), the two revision windows
  point in opposite directions and meet on a single working day (though s. 16(6) can alternatively
  be read in context as meaning "up to seven working days prior to" closure, aligning it with
  s. 17).
* **Banks (Nationalization) Act, 1974:** ss. 5(6)(a) and 5A(1)(a) read "upto forty-nine of the
  shares" — the words "per cent" are missing after the 2007 substitution — and a sale of more than
  49% but less than 51% falls under neither clause. The Act fixes no age limit (beyond the bar on
  minors), no quorum and no rupee fine ceiling.
* **National Bank of Pakistan Ordinance, 1949:** every shareholder, the Government included, is
  capped at **ten votes** on a poll (s. 24(1)); Board quorum is left to bye-laws (s. 32(2)(xxi)).
* **Public Debt Act, 1944:** the six-year period of s. 24 limits liability for **interest** only,
  and yields to any shorter period under another law; the Rs. 25,000 figure for Post Office
  Savings Certificates sits in s. 9 but not in s. 10.
* **Government Savings Banks Act, 1873 / Savings Certificates Ordinance, 1944:** the summary-payment
  ceiling is **Rs. 25,000** after **three months** (s. 4(5)); the 1944 Ordinance states no figure
  of its own and borrows both by reference, so savings certificates have two summary routes with
  the same ceiling but different clocks (three months here, six under the Public Debt Act).
* **Pakistan Coinage Act, 1906:** as substituted by Act X of 2013, s. 13 no longer contains any
  legal-tender ceiling for small coin — every s. 6 coin is legal tender "for any sum" — while
  s. 15AA demonetises the paisa denominations and s. 6 bars new denominations below one rupee. The
  Act contains no offence or penalty provision.
* **Foreign Private Investment Act, 1976:** repatriation under s. 6 is uncapped and "at any time",
  subject only to the Foreign Exchange Regulation Act, 1947. (The PDF prints the assent date as
  "4th June, 1996" under the heading of this 1976 Act.)
* **Diplomatic and Consular Privileges Act, 1972:** only selected Articles are scheduled (First
  Schedule: 1, 22–24, 27–40; Second Schedule: 1, 5, 15, 17, 31–33, 35, 39, 41, 43–45, 48–55, 57,
  58, 60–62, 66, 67, 70, 71), and under s. 2(1) they operate "subject to the other provisions of
  this Act" — including s. 3, which empowers the Federal Government by official Gazette
  notification to withdraw privileges and immunities on reciprocity grounds. Article 37(1) tests a
  diplomatic agent's family by *nationality* alone, whereas Articles 37(2)–(3) and 38 also
  disqualify permanent residents. Consular waivers must be in writing (Art. 45(2)); diplomatic
  waivers need only be express (Art. 32(2)). (On p. 10 of the official PDF, Second Schedule
  Art. 1(2) contains a printer typo: "the provisions of Chapter II govern consular posts headed by
  honorary consular officer" where the Convention text reads "Chapter III".)

Every formalized rule sits immediately beneath its verbatim `StatutoryText`, and every public
`theorem` is kernel-checked with **zero axioms**. -/

namespace Statutes.BankingTreasuryAndPublicDebt

private def bnaPdf : String :=
  "pdfs/administratorc561babe62ce911c0ba3f2f7a259a939-95f7076562c1.pdf"

private def nbpPdf : String :=
  "pdfs/administratorb3773d0bd821991632eb6c517251e76c-72693327a4ec.pdf"

private def toPdf : String :=
  "pdfs/administratorf4d73b392baf9dc3c1e757160c8d16c4-ea697fe2a9f3.pdf"

private def pdaPdf : String :=
  "pdfs/administrator2bf46ebacdc8899d104188e8d1bd16f9-5bd8fac32bd7.pdf"

private def pfaPdf : String :=
  "pdfs/administratord058f1585ed54ef81974349bcf705d53-d6b08d3935e5.pdf"

private def gsbPdf : String :=
  "pdfs/administrator36d7ffda1c10e012ab6ea61e117bae09-9b6f11245cab.pdf"

private def nscPdf : String :=
  "pdfs/administrator76b5c9be46678c0ee94bbb9336e58d52-54328934aae0.pdf"

private def coinPdf : String :=
  "pdfs/administrator7185aead954fdba01af9221ce6d9e3f8-f39c8a7e65f8.pdf"

private def fpiPdf : String :=
  "pdfs/administratoree5b868df2638762a408c9a3535684a6-bedcd6537907.pdf"

private def dcpPdf : String :=
  "pdfs/administrator7cee6780c21d6e69d03a695be5d1a869-c0d5c7f9b0e1.pdf"

private def saPdf : String :=
  "pdfs/administratorbefe371f44334c699795e0346e82aa98-3556642f271f.pdf"

/-! ### Constructive zero-axiom arithmetic and boolean helpers -/

private theorem z_bool_absurd {b : Bool} (ht : b = true) (hf : b = false) : False := by
  cases ht
  cases hf

private theorem z_lt_of_add_lt_add_right {a b k : Nat} (h : a + k < b + k) : a < b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have h1 : Nat.succ (a + k) < Nat.succ (b + k) := h
    exact ih (Nat.lt_of_succ_lt_succ h1)

private theorem z_mul_lt_mul_left {a b : Nat} (k : Nat) (hk : 0 < k) (h : a < b) :
    k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

private theorem z_sub_lt_of_lt_add {a b c : Nat} (hb : b ≤ a) (h : a < b + c) : a - b < c := by
  have h1 : a - b + b < c + b := by
    rw [z_sub_add_cancel hb, Nat.add_comm c b]
    exact h
  exact z_lt_of_add_lt_add_right h1

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_le_min {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  rw [Nat.min_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

private theorem z_sub_lt_of_pos_le {a k f : Nat} (hk : 0 < k) (hka : k ≤ a) (ha : a < f + 1) :
    a - k < f := by
  have hle : a ≤ f := Nat.le_of_succ_le_succ ha
  have h1 : a - k + 1 ≤ a - k + k := Nat.add_le_add_left hk (a - k)
  rw [z_sub_add_cancel hka] at h1
  exact Nat.le_trans h1 hle

private theorem z_div_go_mul_le (k : Nat) (hk : 0 < k) :
    ∀ f a (ha : a < f), k * Nat.div.go k hk f a ha ≤ a := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    change k * (if h : k ≤ a then Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk h ha) + 1 else 0) ≤ a
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 : k * Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) ≤ a - k :=
        ih (a - k) (z_sub_lt_of_pos_le hk hka ha)
      have h2 : k * Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + k ≤ a - k + k :=
        Nat.add_le_add_right h1 k
      rw [z_sub_add_cancel hka] at h2
      exact h2
    · rw [dif_neg hka, Nat.mul_zero]
      exact Nat.zero_le a

/-- Floor division never overshoots: `k * (a / k) ≤ a`. -/
private theorem z_mul_div_le (k a : Nat) : k * (a / k) ≤ a := by
  change k * a.div k ≤ a
  rw [Nat.div.eq_def a k]
  by_cases hk : 0 < k
  · rw [dif_pos hk]
    exact z_div_go_mul_le k hk (a + 1) a (Nat.lt_succ_self a)
  · rw [dif_neg hk, Nat.mul_zero]
    exact Nat.zero_le a

private theorem z_div_go_lt_mul_succ (k : Nat) (hk : 0 < k) :
    ∀ f a (ha : a < f), a < k * (Nat.div.go k hk f a ha + 1) := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    change a < k * ((if h : k ≤ a then Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk h ha) + 1 else 0) + 1)
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 : a - k < k * (Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + 1) :=
        ih (a - k) (z_sub_lt_of_pos_le hk hka ha)
      have h2 : a - k + k < k * (Nat.div.go k hk f (a - k) (z_sub_lt_of_pos_le hk hka ha) + 1) + k :=
        Nat.add_lt_add_right h1 k
      rw [z_sub_add_cancel hka] at h2
      exact h2
    · rw [dif_neg hka, Nat.zero_add, Nat.mul_one]
      exact Nat.lt_of_not_ge hka

/-- Floor division is the largest such multiple: `a < k * (a / k + 1)` for `k > 0`. -/
private theorem z_lt_mul_div_succ {k : Nat} (hk : 0 < k) (a : Nat) : a < k * (a / k + 1) := by
  change a < k * (a.div k + 1)
  rw [Nat.div.eq_def a k, dif_pos hk]
  exact z_div_go_lt_mul_succ k hk (a + 1) a (Nat.lt_succ_self a)

/-! ### Shared modelling helpers

`Within limit trigger action` is the house reading of "within `limit` units of `trigger`": the
action may not precede its trigger (`trigger ≤ action`) and may fall on any unit up to and
including `trigger + limit`. Time arguments are abstract integer indices (days, working days,
months or years, as each rule states); where a rule uses coarse month or year indices, `action -
trigger` counts completed whole months or years from the trigger and abstracts away intra-month or
intra-year calendar dates. -/

def Within (limit trigger action : Nat) : Prop :=
  trigger ≤ action ∧ action ≤ trigger + limit

/-- The last unit of the window is inside it. -/
theorem within_last (limit trigger : Nat) : Within limit trigger (trigger + limit) :=
  ⟨Nat.le_add_right trigger limit, Nat.le_refl _⟩

/-- The first unit after the window is outside it. -/
theorem within_first_late (limit trigger : Nat) : ¬ Within limit trigger (trigger + limit + 1) :=
  fun h => Nat.lt_irrefl (trigger + limit) h.2

/-- Nothing done before the trigger is "within" the window. -/
theorem within_not_before {limit trigger action : Nat} (h : action < trigger) :
    ¬ Within limit trigger action :=
  fun hw => Nat.lt_irrefl action (Nat.lt_of_lt_of_le h hw.1)

/-- A longer limit admits everything a shorter one does. -/
theorem within_mono {l l' t a : Nat} (hl : l ≤ l') (h : Within l t a) : Within l' t a :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hl t)⟩

/-- `ProducedWithin limit trigger produced`: a document (probate, letters of administration,
succession certificate, proof of proceedings) was produced within `limit` units of `trigger`;
`none` means it was never produced. -/
def ProducedWithin (limit trigger : Nat) : Option Nat → Prop
  | none => False
  | some day => Within limit trigger day

/-- Sum of a list of amounts. -/
def totalOf : List Nat → Nat
  | [] => 0
  | x :: xs => x + totalOf xs

/-- `part` is strictly more than `percent` per cent of a positive `whole`. -/
def ExceedsPercent (percent part whole : Nat) : Prop :=
  0 < whole ∧ percent * whole < 100 * part

/-- `part` is at least `percent` per cent of a positive `whole`. -/
def AtLeastPercent (percent part whole : Nat) : Prop :=
  0 < whole ∧ percent * whole ≤ 100 * part

/-- A term of imprisonment (in months) together with a fine (in rupees). -/
structure Sentence where
  imprisonmentMonths : Nat
  fineRupees : Nat
  deriving Repr

/-! ## 1. Banks (Nationalization) Act, 1974 (Act No. XIX of 1974) -/

def bnaSaleThresholdText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 5(6)(a)-(b)"
    pdfFile := bnaPdf
    pdfPage := 5
    verbatim := "where upto forty-nine of the shares in the capital of a bank are so sold, the application of the provisions of this Act, other than this sub-section, to such bank shall stand suspended for such period, and on such terms, as the Federal Government may, by notification in the official Gazette, specify; and (b) where not less than fifty-one per cent of the shares are so sold, the provisions of this Act shall cease to apply to such bank." }

def bnaSection5ASaleText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 5A(1)(a)"
    pdfFile := bnaPdf
    pdfPage := 5
    verbatim := "Notwithstanding anything contained in this Act or any other law for the time being in force, the Federal Government or a corporation owned or controlled by the Federal Government may, from time to time sell all or any of its shares in the capital of a bank and transfer management and control of a bank other than the State Bank, to such persons, and on such terms and conditions, as the Federal Government may determine; and (a) where upto forty-nine of the shares in the capital of a bank are so sold, the application of the provisions of this Act, other than this sub-section, including provisions relating to ownership of shares and management and control of banks, to such bank shall stand suspended for such period, and on such terms, including terms guaranteeing the security of deposits and terms relating to sound management of the bank, as the Federal Government may, by notification in the official Gazette, specify; and" }

def bnaSection5ACessationText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 5A(1)(b)"
    pdfFile := bnaPdf
    pdfPage := 6
    verbatim := "(b) where not less than fifty-one percent of the shares are so sold, the provisions of this Act shall cease to apply to such bank." }

/-- s. 5(6)(a) / s. 5A(1)(a): where "upto forty-nine" of the shares are sold the application of
the Act stands suspended. The PDF text (as substituted by Act IV of 2007) omits the words
"per cent"; the figure is read as forty-nine per cent of the shares in the bank's capital, in line
with the "fifty-one per cent" of clause (b). A sale presupposes at least one share sold. -/
def bnaSaleSuspendsAct (sharesSold totalShares : Nat) : Prop :=
  0 < sharesSold ∧ 100 * sharesSold ≤ 49 * totalShares

/-- s. 5(6)(b) / s. 5A(1)(b): where not less than fifty-one per cent of the shares are sold the
Act ceases to apply to the bank. -/
def bnaSaleEndsAct (sharesSold totalShares : Nat) : Prop :=
  0 < totalShares ∧ sharesSold ≤ totalShares ∧ 51 * totalShares ≤ 100 * sharesSold

/-- Exactly 49% suspends the Act; exactly 51% ends its application. -/
theorem bna_sale_thresholds_exact : bnaSaleSuspendsAct 49 100 ∧ bnaSaleEndsAct 51 100 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- The two limbs can never apply to the same sale. -/
theorem bna_sale_limbs_exclusive (sharesSold totalShares : Nat) :
    ¬ (bnaSaleSuspendsAct sharesSold totalShares ∧ bnaSaleEndsAct sharesSold totalShares) := by
  intro h
  have h1 : 51 * totalShares ≤ 49 * totalShares := Nat.le_trans h.2.2.2 h.1.2
  have h2 : 49 * totalShares < 51 * totalShares := by
    rw [Nat.mul_comm 49, Nat.mul_comm 51]
    exact z_mul_lt_mul_left totalShares h.2.1 (by decide)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1)

/-- Statutory gap: a sale of more than 49% but less than 51% (for instance exactly half the
shares) is addressed by neither clause (a) nor clause (b). -/
theorem bna_sale_gap_between_49_and_51 :
    ¬ bnaSaleSuspendsAct 50 100 ∧ ¬ bnaSaleEndsAct 50 100 :=
  ⟨fun h => absurd h.2 (by decide), fun h => absurd h.2.2 (by decide)⟩

def bnaCompensationBondText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 6(1)"
    pdfFile := bnaPdf
    pdfPage := 6
    verbatim := "shall be entitled to receive from the Federal Government by way of compensation per share an amount determined in accordance with the provisions of section 7 in the form of bonds of the Federal Government, repayable at par at any time within a period of fifteen years in accordance with a redemption programme formulated by the Federal Government and bearing interest at the rate of one per cent above the bank rate notified by the State Bank from time to time | Provided further that, where the amount so determined is not an exact multiple of one hundred rupees, the amount in excess of the nearest lower multiple of one hundred rupees shall be paid in cash." }

/-- s. 6(1): the compensation bonds are repayable at par "at any time within a period of fifteen
years". `issueYear` and `redemptionYear` are coarse whole-year indices (counting completed years
from issue and abstracting away intra-year calendar dates; redemption cannot precede issue, and
year offset `15` marks the fifteen-year redemption boundary). -/
def bnaBondRedeemedInTime (issueYear redemptionYear : Nat) : Prop :=
  Within 15 issueYear redemptionYear

/-- s. 6(1): the bonds bear interest at one per cent above the bank rate notified by the State
Bank (rates in basis points: 1% = 100 bp). -/
def bnaBondInterestBasisPoints (bankRateBasisPoints : Nat) : Nat :=
  bankRateBasisPoints + 100

/-- s. 6(1), second proviso: the part of the determined amount paid in bonds is the nearest lower
multiple of one hundred rupees. -/
def bnaCompensationInBonds (amountRupees : Nat) : Nat :=
  100 * (amountRupees / 100)

/-- s. 6(1), second proviso: the excess over that multiple is paid in cash. -/
def bnaCompensationInCash (amountRupees : Nat) : Nat :=
  amountRupees - bnaCompensationInBonds amountRupees

/-- Under the coarse whole-year index convention, redemption at year offset 15 (15 completed years
from issue) is in time, while year offset 16 is out of time. -/
theorem bna_bond_redemption_window (issueYear : Nat) :
    bnaBondRedeemedInTime issueYear (issueYear + 15) ∧
      ¬ bnaBondRedeemedInTime issueYear (issueYear + 15 + 1) :=
  ⟨within_last 15 issueYear, within_first_late 15 issueYear⟩

/-- The bond rate always sits strictly above the bank rate. -/
theorem bna_bond_interest_above_bank_rate (bankRateBasisPoints : Nat) :
    bankRateBasisPoints < bnaBondInterestBasisPoints bankRateBasisPoints :=
  Nat.lt_add_of_pos_right (by decide)

/-- Bonds plus cash always equal the determined compensation. -/
theorem bna_compensation_split (amount : Nat) :
    bnaCompensationInBonds amount + bnaCompensationInCash amount = amount := by
  show bnaCompensationInBonds amount + (amount - bnaCompensationInBonds amount) = amount
  rw [Nat.add_comm]
  exact z_sub_add_cancel (z_mul_div_le 100 amount)

/-- The cash component is always less than one hundred rupees. -/
theorem bna_compensation_cash_below_hundred (amount : Nat) :
    bnaCompensationInCash amount < 100 := by
  have h1 : amount < 100 * (amount / 100 + 1) := z_lt_mul_div_succ (by decide) amount
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact z_sub_lt_of_lt_add (z_mul_div_le 100 amount) h1

/-- Worked split: Rs. 12,345 is paid as Rs. 12,300 in bonds and Rs. 45 in cash; an exact multiple
of Rs. 100 carries no cash. -/
theorem bna_compensation_example :
    bnaCompensationInBonds 12345 = 12300 ∧ bnaCompensationInCash 12345 = 45 ∧
      bnaCompensationInCash 12300 = 0 :=
  ⟨by decide, by decide, by decide⟩

def bnaStateBankShareText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 7, provisos"
    pdfFile := bnaPdf
    pdfPage := 7
    verbatim := "Provided that in case of a share of the State Bank the amount of the compensation shall be the average of the closing quotations during six working days immediately preceding the commencing day on the Karachi Stock Exchange | the amount of compensation shall be calculated at the rate of one hundred rupees per share." }

/-- s. 7, first proviso: for a State Bank share the compensation is the average of the closing
quotations on the six working days immediately preceding the commencing day, stated exactly as
`6 * compensation = sum of the six quotations` (both in the same money unit). -/
def bnaStateBankShareCompensation (closingQuotations : List Nat) (compensation : Nat) : Prop :=
  closingQuotations.length = 6 ∧ 6 * compensation = totalOf closingQuotations

/-- s. 7, second proviso: shares obtained at par by State Bank directors or Local Board members
under s. 13(3) of the State Bank of Pakistan Act, 1956 are compensated at Rs. 100 per share. -/
def bnaParAcquiredShareCompensation (shares : Nat) : Nat :=
  100 * shares

/-- Six quotations averaging 105 give compensation of 105. -/
theorem bna_state_bank_average_example :
    bnaStateBankShareCompensation [100, 102, 104, 106, 108, 110] 105 :=
  ⟨by decide, by decide⟩

/-- Five quotations do not make the statutory six-working-day window. -/
theorem bna_state_bank_five_quotations_insufficient (compensation : Nat) :
    ¬ bnaStateBankShareCompensation [100, 102, 104, 106, 108] compensation :=
  fun h => absurd h.1 (by decide)

def bnaBoardText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 11(1)-(2)"
    pdfFile := bnaPdf
    pdfPage := 8
    verbatim := "a bank shall have a Board consisting of- (a) a President, who shall be its Chief Executive; and (b) not less than five and not more than seven other members including one or more directors whose election by the private shareholders, removal and other matters shall be governed by the Companies Ordinance, 1984 (XLVII of 1984). | (2) The Federal Government may, if it deems necessary, appoint a Chairman of the Board in respect of a bank." }

/-- The s. 11(1) Board apart from the President (and apart from any Chairman whom the Federal
Government may appoint under s. 11(2); the Act does not say whether that Chairman is counted
among the "other members"). -/
structure BnaBoard where
  otherMembers : Nat
  privatelyElectedDirectors : Nat
  deriving Repr

/-- s. 11(1)(b): not less than five and not more than seven other members, including one or more
directors elected by the private shareholders. -/
def bnaBoardValid (b : BnaBoard) : Prop :=
  5 ≤ b.otherMembers ∧ b.otherMembers ≤ 7 ∧ 1 ≤ b.privatelyElectedDirectors ∧
    b.privatelyElectedDirectors ≤ b.otherMembers

/-- s. 11(1): the President together with the other members. -/
def bnaBoardSize (b : BnaBoard) : Nat :=
  1 + b.otherMembers

/-- President plus other members number between six and eight. -/
theorem bna_board_size_bounds (b : BnaBoard) (h : bnaBoardValid b) :
    6 ≤ bnaBoardSize b ∧ bnaBoardSize b ≤ 8 :=
  ⟨Nat.add_le_add_left h.1 1, Nat.add_le_add_left h.2.1 1⟩

/-- Four or eight other members, or a board without any privately elected director, are all
outside s. 11(1)(b). -/
theorem bna_board_edges :
    bnaBoardValid ⟨5, 1⟩ ∧ bnaBoardValid ⟨7, 7⟩ ∧ ¬ bnaBoardValid ⟨4, 1⟩ ∧ ¬ bnaBoardValid ⟨8, 1⟩ ∧
      ¬ bnaBoardValid ⟨6, 0⟩ :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by decide), fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.2.1 (by decide)⟩

def bnaTenureText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 11(3)(a)-(d)"
    pdfFile := bnaPdf
    pdfPage := 9
    verbatim := "The Chairman, the President, and other members of the Board representing the Federal Government’s direct and indirect shareholding | shall be appointed by the Federal Government, in consultation with the State Bank, for a term of three years, on such terms and conditions as may be fixed by the General Meeting of the bank: provided that the Chairman and the President shall be appointed from amongst professional bankers whose names are included in a panel of bankers qualified to be the Chairman or the President, which panel shall be determined, maintained and varied, from time to time, by the State Bank | may be removed for misconduct or physical and mental incapacity before the expiry of the three years term by the Federal Government in consultation with the State Bank; | shall stand removed if he becomes ineligible on any of the grounds specified in sub-section (12) | may be re-appointed for second and final term by the Federal Government, in consultation with the State Bank of Pakistan, for a further period of three years." }

/-- s. 11(3)(a): the term of the Chairman, the President, or a Board member representing the Federal
Government's direct and indirect shareholding (not a director elected by private shareholders under
s. 11(1)(b)). -/
def bnaTermYears : Nat := 3

/-- s. 11(3)(a), (d): for the Chairman, the President, or a member representing the Federal
Government's shareholding, a first term and at most one re-appointment "for second and final term". -/
def bnaTermsPermitted (terms : Nat) : Prop :=
  terms ≤ 2

/-- Aggregate tenure after `terms` full three-year terms. -/
def bnaTenureYears (terms : Nat) : Nat :=
  bnaTermYears * terms

/-- s. 11(3)(b): early removal of the Chairman, the President, or a member representing the Federal
Government's shareholding before expiry of the three-year term requires misconduct or "physical and
mental incapacity" (and consultation with the State Bank). -/
def bnaEarlyRemovalPermitted (misconduct physicalAndMentalIncapacity consultedStateBank : Bool) :
    Prop :=
  (misconduct = true ∨ physicalAndMentalIncapacity = true) ∧ consultedStateBank = true

/-- Aggregate tenure can never exceed six years. -/
theorem bna_tenure_cap (terms : Nat) (h : bnaTermsPermitted terms) : bnaTenureYears terms ≤ 6 :=
  Nat.mul_le_mul_left 3 h

/-- The second term is "final": a third term is not permitted. -/
theorem bna_no_third_term : bnaTermsPermitted 2 ∧ ¬ bnaTermsPermitted 3 :=
  ⟨Nat.le_refl 2, by show ¬ (3 ≤ 2); decide⟩

/-- No ground, no early removal — and consultation alone is not a ground. -/
theorem bna_no_removal_without_ground (consulted : Bool) :
    ¬ bnaEarlyRemovalPermitted false false consulted :=
  fun h => h.1.elim (fun h1 => Bool.noConfusion h1) (fun h2 => Bool.noConfusion h2)

def bnaIneligibilityText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 11(12)"
    pdfFile := bnaPdf
    pdfPage := 10
    verbatim := "No person shall be eligible for appointment as the Chairman, the President, or a member of the Board if- (a) he is or has at any time been adjudged insolvent or has suspended payment or has compounded with his creditors; or (b) he is a minor or is found a lunatic or of unsound mind; or (c) he is not citizen of Pakistan; or (d) he was at any time in the service of the Federal Government or a corporation controlled by any such Government or in the service of a bank and was dismissed; or (e) he is a person against whom any action has been taken or any proceedings are pending under section 412 of the Companies Ordinance, 1984, (XLVII of 1984) or section 83 of the Banking Companies Ordinance, 1962 (LVII of 1962); or (f) he is, or has been, convicted for tax evasion under any law for the time being in force; or (g) he is a member of the Senate, National Assembly, any Provincial Assembly or an elected Member of a local council constituted under any law relating to local councils; or (h) he is holding an office in a political party." }

/-- Facts about a candidate relevant to s. 11(12)(a)–(h) and the s. 11(3)(a) proviso. -/
structure BnaCandidate where
  insolventSuspendedOrCompounded : Bool
  minorLunaticOrUnsound : Bool
  citizenOfPakistan : Bool
  dismissedFromGovernmentCorporationOrBankService : Bool
  section412OrSection83ActionOrProceedings : Bool
  convictedForTaxEvasion : Bool
  legislatorOrElectedLocalCouncillor : Bool
  politicalPartyOfficeHolder : Bool
  onStateBankPanelOfProfessionalBankers : Bool
  deriving Repr

/-- s. 11(12): eligibility for appointment as Chairman, President or member of the Board. The Act
fixes no minimum or maximum age beyond the bar on minors, and no shareholding qualification. -/
def bnaEligibleForBoard (c : BnaCandidate) : Prop :=
  c.insolventSuspendedOrCompounded = false ∧ c.minorLunaticOrUnsound = false ∧
    c.citizenOfPakistan = true ∧ c.dismissedFromGovernmentCorporationOrBankService = false ∧
    c.section412OrSection83ActionOrProceedings = false ∧ c.convictedForTaxEvasion = false ∧
    c.legislatorOrElectedLocalCouncillor = false ∧ c.politicalPartyOfficeHolder = false

/-- s. 11(3)(a) proviso (quoted in `bnaTenureText`): the Chairman and the President must in
addition be professional bankers on the State Bank's panel. -/
def bnaEligibleForChairmanOrPresident (c : BnaCandidate) : Prop :=
  bnaEligibleForBoard c ∧ c.onStateBankPanelOfProfessionalBankers = true

/-- s. 11(3)(c) (read with the s. 11(3) chapeau, quoted in `bnaTenureText`): the Chairman, the
President, or a Board member representing the Federal Government's direct and indirect shareholding
(`chairmanPresidentOrFedGovMember = true`) "shall stand removed" on becoming ineligible on any
s. 11(12) ground — automatically, without any order under s. 11(3)(b). Directors elected by private
shareholders (`chairmanPresidentOrFedGovMember = false`) are outside s. 11(3); their election,
removal and other matters are governed by the Companies Ordinance, 1984 under s. 11(1)(b). -/
def bnaStandsRemoved (chairmanPresidentOrFedGovMember : Bool) (c : BnaCandidate) : Prop :=
  chairmanPresidentOrFedGovMember = true ∧ ¬ bnaEligibleForBoard c

/-- A sitting legislator or elected local councillor cannot be appointed. -/
theorem bna_legislator_ineligible (c : BnaCandidate)
    (h : c.legislatorOrElectedLocalCouncillor = true) : ¬ bnaEligibleForBoard c :=
  fun he => z_bool_absurd h he.2.2.2.2.2.2.1

/-- A political-party office holder cannot be appointed. -/
theorem bna_party_office_holder_ineligible (c : BnaCandidate)
    (h : c.politicalPartyOfficeHolder = true) : ¬ bnaEligibleForBoard c :=
  fun he => z_bool_absurd h he.2.2.2.2.2.2.2

/-- A non-citizen cannot be appointed. -/
theorem bna_non_citizen_ineligible (c : BnaCandidate) (h : c.citizenOfPakistan = false) :
    ¬ bnaEligibleForBoard c :=
  fun he => z_bool_absurd he.2.2.1 h

/-- A Chairman, President, or Board member representing the Federal Government's shareholding who
takes office in a political party, or is convicted for tax evasion, stands removed mid-term under
s. 11(3)(c); s. 11(3)(c) does not apply to a private-shareholder-elected director. -/
theorem bna_supervening_ineligibility_removes (c : BnaCandidate)
    (h : c.politicalPartyOfficeHolder = true ∨ c.convictedForTaxEvasion = true) :
    bnaStandsRemoved true c ∧ ¬ bnaStandsRemoved false c :=
  ⟨⟨rfl, fun he => h.elim (fun h1 => z_bool_absurd h1 he.2.2.2.2.2.2.2)
      (fun h2 => z_bool_absurd h2 he.2.2.2.2.2.1)⟩,
    fun hr => Bool.noConfusion hr.1⟩

/-- The panel requirement binds only the Chairman and the President: a person outside the panel
can be an ordinary Board member but not Chairman or President. -/
theorem bna_panel_only_for_chairman_and_president :
    bnaEligibleForBoard ⟨false, false, true, false, false, false, false, false, false⟩ ∧
      ¬ bnaEligibleForChairmanOrPresident
        ⟨false, false, true, false, false, false, false, false, false⟩ :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h.2⟩

def bnaWriteOffDisclosureText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 12(3)"
    pdfFile := bnaPdf
    pdfPage := 11
    verbatim := "every balance sheet and profit and loss account prepared by a bank under any law for the time being in force shall include a statement in the form and manner specified by the State Bank of written off loans or any other financial relief of five hundred thousand rupees or above allowed to a person." }

/-- s. 12(3): a written-off loan or other financial relief of Rs. 500,000 "or above" allowed to a
person must appear in the statement annexed to the balance sheet and profit and loss account. -/
def bnaWriteOffMustBeDisclosed (reliefRupees : Nat) : Prop :=
  500000 ≤ reliefRupees

/-- The threshold is inclusive: Rs. 500,000 is disclosed, Rs. 499,999 is not. -/
theorem bna_write_off_threshold :
    bnaWriteOffMustBeDisclosed 500000 ∧ ¬ bnaWriteOffMustBeDisclosed 499999 :=
  ⟨Nat.le_refl 500000, by show ¬ (500000 ≤ 499999); decide⟩

def bnaDividendText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 17"
    pdfFile := bnaPdf
    pdfPage := 13
    verbatim := "a bank shall not declare any dividend on its share capital unless- (a) it has drawn up its annual balance sheet and profit and loss account and has its accounts audited by an auditor qualified to act as such under the Banking Companies Ordinance, 1962 (LVII of 1962); (b) it has made adequate provision for bad and doubtful debts, depreciation in assets, contributions to staff and superannuation funds and all other contingencies for which provision is necessary under any law or which are usually provided for by bankers; and (c) a copy of the balance sheet and profit and loss account along with the audit report has been supplied to the State Bank and the Federal Government and the latter has approved the declaration of such dividend" }

/-- The s. 17 preconditions for a dividend declaration. -/
structure BnaDividendFile where
  accountsDrawnUpAndAudited : Bool
  adequateProvisionsMade : Bool
  copySuppliedToStateBankAndFederalGovernment : Bool
  federalGovernmentApprovedDeclaration : Bool
  deriving Repr

/-- s. 17(a)–(c): a bank may declare a dividend only when all preconditions are met. -/
def bnaMayDeclareDividend (f : BnaDividendFile) : Prop :=
  f.accountsDrawnUpAndAudited = true ∧ f.adequateProvisionsMade = true ∧
    f.copySuppliedToStateBankAndFederalGovernment = true ∧
    f.federalGovernmentApprovedDeclaration = true

/-- Without the Federal Government's approval no dividend may be declared, however complete the
audited accounts. -/
theorem bna_no_dividend_without_federal_approval (f : BnaDividendFile)
    (h : f.federalGovernmentApprovedDeclaration = false) : ¬ bnaMayDeclareDividend f :=
  fun hd => z_bool_absurd hd.2.2.2 h

/-- Unaudited accounts bar a dividend even with approval. -/
theorem bna_no_dividend_without_audit (f : BnaDividendFile)
    (h : f.accountsDrawnUpAndAudited = false) : ¬ bnaMayDeclareDividend f :=
  fun hd => z_bool_absurd hd.1 h

def bnaPenaltyText : StatutoryText :=
  { act := "Banks (Nationalization) Act, 1974 (XIX of 1974)"
    citation := "Section 22"
    pdfFile := bnaPdf
    pdfPage := 14
    verbatim := "(1) Whoever contravenes any of the provisions of this Act or the rules made thereunder shall be punishable with imprisonment for a term which may extend to five years, or with fine or with both. (2) No person shall be prosecuted under this Act except with the sanction of the Federal Government or an officer authorised by it in this behalf." }

/-- s. 22(1): imprisonment may extend to five years (60 months); the fine carries no statutory
ceiling. -/
def bnaSentenceLawful (s : Sentence) : Prop :=
  s.imprisonmentMonths ≤ 60

/-- s. 22(2): prosecution requires the sanction of the Federal Government or an officer authorised
by it. -/
def bnaProsecutionCompetent (sanctioned : Bool) : Prop :=
  sanctioned = true

/-- Five years is the ceiling; any fine may accompany it. -/
theorem bna_imprisonment_cap (fine : Nat) :
    bnaSentenceLawful ⟨60, fine⟩ ∧ ¬ bnaSentenceLawful ⟨61, fine⟩ :=
  ⟨Nat.le_refl 60, by show ¬ (61 ≤ 60); decide⟩

/-- No sanction, no prosecution. -/
theorem bna_no_prosecution_without_sanction : ¬ bnaProsecutionCompetent false :=
  fun h => Bool.noConfusion h

/-! ## 2. National Bank of Pakistan Ordinance, 1949 (Ordinance No. XIX of 1949) -/

def nbpShareCapitalText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 4(1)"
    pdfFile := nbpPdf
    pdfPage := 4
    verbatim := "Capital of the Bank shall be such as the Federal Government, may by notification in the official Gazette, specify and the amount so specified shall be divided into Ordinary shares of ten rupees each." }

/-- s. 4(1): the notified authorised capital is divided into ordinary shares of ten rupees each. -/
def nbpCapitalDivisionValid (authorisedCapitalRupees shares : Nat) : Prop :=
  authorisedCapitalRupees = 10 * shares

/-- Nominal value of `shares` ordinary shares. -/
def nbpNominalValueRupees (shares : Nat) : Nat :=
  10 * shares

def nbpGovernmentShareText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 9"
    pdfFile := nbpPdf
    pdfPage := 5
    verbatim := "the Central Government shall be a shareholder of the Bank and shall purchase at par not less than twenty-five percent of the shares issued by the Bank from time to time." }

/-- s. 9: the Government must purchase, at par, not less than twenty-five per cent of the shares
issued from time to time. -/
def nbpGovernmentSubscriptionSufficient (governmentShares issuedShares : Nat) : Prop :=
  25 * issuedShares ≤ 100 * governmentShares

/-- s. 9: the price the Government pays is par, i.e. ten rupees a share. -/
def nbpGovernmentPurchasePriceRupees (governmentShares : Nat) : Nat :=
  nbpNominalValueRupees governmentShares

/-- A quarter of the issue is enough; one share fewer is not. -/
theorem nbp_government_quarter_floor :
    nbpGovernmentSubscriptionSufficient 250 1000 ∧ ¬ nbpGovernmentSubscriptionSufficient 249 1000 :=
  ⟨by show 25 * 1000 ≤ 100 * 250; decide, by show ¬ (25 * 1000 ≤ 100 * 249); decide⟩

def nbpLocalBoardsText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 13"
    pdfFile := nbpPdf
    pdfPage := 5
    verbatim := "Two Local Boards shall be established for the areas mentioned in sub-section (5) of section 8, one each at Karachi and Lahore" }

/-- s. 13: the number of Local Boards (Karachi and Lahore). -/
def nbpLocalBoardCount : Nat := 2

def nbpCentralBoardText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 14"
    pdfFile := nbpPdf
    pdfPage := 6
    verbatim := "The Central Board shall consist of the following Directors, namely:___ (a) the Managing Director appointed by the Federal Government under section 16; (b) four Directors elected in local or special local meetings by the shareholders | (c) Five Directors appointed by the Federal Government: (2) The Chairman of the Central Board shall be appointed by the Federal Government from amongst the Directors." }

/-- Composition of the Central Board by category. -/
structure NbpCentralBoard where
  managingDirector : Nat
  electedDirectors : Nat
  governmentAppointedDirectors : Nat
  deriving Repr

/-- s. 14(1): the Managing Director, four elected Directors and five Directors appointed by the
Federal Government. -/
def nbpCentralBoardValid (b : NbpCentralBoard) : Prop :=
  b.managingDirector = 1 ∧ b.electedDirectors = 4 ∧ b.governmentAppointedDirectors = 5

/-- Total number of Directors. -/
def nbpCentralBoardSize (b : NbpCentralBoard) : Nat :=
  b.managingDirector + b.electedDirectors + b.governmentAppointedDirectors

/-- The Central Board has exactly ten Directors. -/
theorem nbp_central_board_has_ten_directors (b : NbpCentralBoard) (h : nbpCentralBoardValid b) :
    nbpCentralBoardSize b = 10 := by
  show b.managingDirector + b.electedDirectors + b.governmentAppointedDirectors = 10
  rw [h.1, h.2.1, h.2.2]

/-- Government-chosen Directors (the Managing Director and the five appointees) outnumber the four
elected Directors. -/
theorem nbp_central_board_government_majority (b : NbpCentralBoard) (h : nbpCentralBoardValid b) :
    b.electedDirectors < b.managingDirector + b.governmentAppointedDirectors := by
  rw [h.1, h.2.1, h.2.2]
  decide

def nbpLocalBoardText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 15"
    pdfFile := nbpPdf
    pdfPage := 6
    verbatim := "A Local Board shall consist of the following members, namely:___ (a) the Managing Director | (b) one Member appointed by the Central Board from amongst the Directors elected by the shareholders registered in the branch register of that area; (c) two Members appointed by the Federal Government from the area in which the Local Board is established; (d) three Members elected in a local or special local meeting from amongst themselves by the shareholders registered in the branch register of that area." }

/-- s. 15: a Local Board consists of the Managing Director, one Member appointed by the Central
Board, two appointed by the Federal Government and three elected Members. -/
def nbpLocalBoardSize : Nat := 1 + 1 + 2 + 3

/-- A Local Board has seven members, of whom the three elected are a minority. -/
theorem nbp_local_board_has_seven_members : nbpLocalBoardSize = 7 ∧ 2 * 3 < nbpLocalBoardSize :=
  ⟨by decide, by decide⟩

def nbpManagingDirectorTermText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 16(1)"
    pdfFile := nbpPdf
    pdfPage := 6
    verbatim := "The Managing Director shall be appointed by the Federal Government for a period not exceeding five years and on such salary and terms and conditions of service as the Federal Government may determine: Provided that neither the salary nor the terms and conditions of service shall be varied to his disadvantage during his tenure of office" }

/-- s. 16(1): each appointment of the Managing Director is for a period not exceeding five years. -/
def nbpManagingDirectorTermValid (termYears : Nat) : Prop :=
  termYears ≤ 5

def nbpManagingDirectorNoticeText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 16(1) second proviso, 16(3)"
    pdfFile := nbpPdf
    pdfPage := 7
    verbatim := "Provided further that the appointment may be terminated by six months’ notice in writing given by the Federal Government to him or by him to the Federal Government. | shall on the expiry of his term of office be eligible for re-appointment" }

/-- s. 16(1), second proviso: termination (by either side) takes six months' written notice. -/
def nbpManagingDirectorTerminationEffective (noticeMonth terminationMonth : Nat) : Prop :=
  noticeMonth + 6 ≤ terminationMonth

/-- s. 16(3): the Managing Director is eligible for re-appointment on expiry of his term, so
`appointments` successive appointments can run for at most `5 * appointments` years in all. -/
def nbpManagingDirectorMaxTenureYears (appointments : Nat) : Nat :=
  5 * appointments

/-- Five years is a valid term, six is not. -/
theorem nbp_managing_director_term_cap :
    nbpManagingDirectorTermValid 5 ∧ ¬ nbpManagingDirectorTermValid 6 :=
  ⟨Nat.le_refl 5, by show ¬ (6 ≤ 5); decide⟩

/-- Notice given in month `m` cannot end the appointment before month `m + 6`. -/
theorem nbp_managing_director_notice (m : Nat) :
    nbpManagingDirectorTerminationEffective m (m + 6) ∧
      ¬ nbpManagingDirectorTerminationEffective m (m + 5) :=
  ⟨Nat.le_refl (m + 6), Nat.not_succ_le_self (m + 5)⟩

/-- Because re-appointment is allowed without limit, the Ordinance sets no aggregate tenure cap:
the ceiling grows with every appointment. -/
theorem nbp_managing_director_no_aggregate_cap (appointments : Nat) :
    nbpManagingDirectorMaxTenureYears appointments <
      nbpManagingDirectorMaxTenureYears (appointments + 1) :=
  z_mul_lt_mul_left 5 (by decide) (Nat.lt_succ_self appointments)

def nbpQualificationSharesText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 17(1)"
    pdfFile := nbpPdf
    pdfPage := 7
    verbatim := "No person not appointed by the Federal Government to serve as a Director or Member shall be qualified to serve as a Director or Member unless he is a holder in his own right of unencumbered shares of the Bank to the nominal amount of ten thousand rupees at the least." }

/-- s. 17(1): a Director or Member not appointed by the Federal Government must hold in his own
right unencumbered shares of a nominal amount of at least Rs. 10,000 (1,000 ten-rupee shares). -/
def nbpQualificationSharesMet (appointedByFederalGovernment : Bool) (unencumberedShares : Nat) :
    Prop :=
  appointedByFederalGovernment = true ∨ 10000 ≤ nbpNominalValueRupees unencumberedShares

/-- One thousand shares qualify an elected Director; 999 do not. Government appointees need none. -/
theorem nbp_qualification_shares_threshold :
    nbpQualificationSharesMet false 1000 ∧ ¬ nbpQualificationSharesMet false 999 ∧
      nbpQualificationSharesMet true 0 :=
  ⟨Or.inr (by show 10000 ≤ 10 * 1000; decide),
    fun h => h.elim (fun h1 => Bool.noConfusion h1)
      (fun h2 => absurd (show 10000 ≤ 10 * 999 from h2) (by decide)),
    Or.inl rfl⟩

def nbpAbsenceVacancyText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 17(3)(e)"
    pdfFile := nbpPdf
    pdfPage := 8
    verbatim := "(e) if he has absented himself from three consecutive meetings of the Central or a Local Board, as the case may be, or from all such meetings for a continuous period of six months, whichever is longer, without leave of absence from the Board concerned;" }

/-- s. 17(3)(e): the office is vacated by unexcused absence from three consecutive Board meetings
or from all meetings for a continuous six months, "whichever is longer" — so the longer of the two
measures must have run: at least three consecutive meetings missed *and* at least six months of
continuous absence. -/
def nbpVacatedByAbsence (consecutiveMeetingsMissed continuousMonthsAbsent : Nat)
    (leaveOfAbsence : Bool) : Prop :=
  leaveOfAbsence = false ∧ 3 ≤ consecutiveMeetingsMissed ∧ 6 ≤ continuousMonthsAbsent

/-- Three meetings missed inside two months do not yet vacate the office, nor do six months in
which only two meetings were held; both together do. -/
theorem nbp_absence_whichever_is_longer :
    ¬ nbpVacatedByAbsence 3 2 false ∧ ¬ nbpVacatedByAbsence 2 6 false ∧
      nbpVacatedByAbsence 3 6 false :=
  ⟨fun h => absurd h.2.2 (by decide), fun h => absurd h.2.1 (by decide),
    ⟨rfl, by decide, by decide⟩⟩

/-- Leave of absence from the Board concerned always saves the office. -/
theorem nbp_leave_of_absence_saves_office (missed months : Nat) :
    ¬ nbpVacatedByAbsence missed months true :=
  fun h => Bool.noConfusion h.1

def nbpSixYearText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 17(3)(i) and Explanation"
    pdfFile := nbpPdf
    pdfPage := 8
    verbatim := "(i) if he has been a Director or Member for a continuous period of six years from the date when he was first elected as such Director or Member or, as the case may be, was appointed by name and otherwise than by designation of office, as such Director or Member. | In computing the period of six years for the purpose of this clause any break of less than three years in the continuity of office shall be disregarded." }

/-- s. 17(3)(i): a Director or Member elected, or appointed by name (not by designation of
office), vacates office after a continuous period of six years from first election or
appointment. (s. 17(5) excludes the Managing Director.) -/
def nbpVacatedBySixYearRule (appointedByDesignationOfOffice : Bool) (continuousYears : Nat) :
    Prop :=
  appointedByDesignationOfOffice = false ∧ 6 ≤ continuousYears

/-- Explanation to s. 17(3)(i): only a break of three years or more interrupts continuity; any
shorter break is disregarded. -/
def nbpBreakInterruptsContinuity (breakYears : Nat) : Prop :=
  3 ≤ breakYears

def nbpCoolingOffText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 17(2)(i)"
    pdfFile := nbpPdf
    pdfPage := 8
    verbatim := "(i) If he has vacated his office as Director or, as the case may be, Member under clause (i) of sub-section (3) unless a period of three years has elapsed since the date he so vacated his office." }

/-- s. 17(2)(i): a person who vacated office under the six-year rule is disqualified until three
years have elapsed since he so vacated. -/
def nbpRequalifiedAfterSixYearVacation (yearsSinceVacation : Nat) : Prop :=
  3 ≤ yearsSinceVacation

/-- Six years vacate the office of a named appointee; an appointee by designation is untouched. -/
theorem nbp_six_year_rule_edges (years : Nat) :
    nbpVacatedBySixYearRule false 6 ∧ ¬ nbpVacatedBySixYearRule false 5 ∧
      ¬ nbpVacatedBySixYearRule true years :=
  ⟨⟨rfl, Nat.le_refl 6⟩, fun h => absurd h.2 (by decide), fun h => Bool.noConfusion h.1⟩

/-- The two three-year figures cohere: the absence that re-qualifies a person under s. 17(2)(i)
is exactly an absence long enough to restart the six-year count under the Explanation. -/
theorem nbp_cooling_off_matches_continuity_break (years : Nat) :
    nbpRequalifiedAfterSixYearVacation years ↔ nbpBreakInterruptsContinuity years :=
  ⟨fun h => h, fun h => h⟩

def nbpRemovalText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 18(1)"
    pdfFile := nbpPdf
    pdfPage := 9
    verbatim := "The shareholders may, by a special resolution passed by the votes of shareholders holding in the aggregate more than one half of the paid-up capital for the time being, removed any Director, other than a Director appointed by the Federal Government, before the expiration of his period of office" }

/-- s. 18(1): a Director other than a Federal Government appointee may be removed by a special
resolution carried by shareholders holding in the aggregate *more than one half* of the paid-up
capital. -/
def nbpRemovalResolutionCarried (appointedByFederalGovernment : Bool)
    (supportingPaidUpCapital totalPaidUpCapital : Nat) : Prop :=
  appointedByFederalGovernment = false ∧ supportingPaidUpCapital ≤ totalPaidUpCapital ∧
    totalPaidUpCapital < 2 * supportingPaidUpCapital

/-- Exactly one half of the paid-up capital is not enough; one rupee more is. -/
theorem nbp_removal_needs_more_than_half :
    ¬ nbpRemovalResolutionCarried false 500 1000 ∧ nbpRemovalResolutionCarried false 501 1000 :=
  ⟨fun h => absurd h.2.2 (by decide), ⟨rfl, by decide, by decide⟩⟩

/-- Shareholders cannot remove a Federal Government appointee, whatever capital they command. -/
theorem nbp_government_appointee_not_removable_by_shareholders (supporting total : Nat) :
    ¬ nbpRemovalResolutionCarried true supporting total :=
  fun h => Bool.noConfusion h.1

def nbpRetirementText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 20(1)"
    pdfFile := nbpPdf
    pdfPage := 9
    verbatim := "At every general meeting one third of the elected Directors and Members for the time being, or if their number is not three or a multiple of three then the number nearest to one third, shall retire from office" }

/-- s. 20(1): at every general meeting one third of the elected Directors and Members retire, or
the number nearest to one third if their number is not three or a multiple of three. The nearest
integer to `n / 3` is `(n + 1) / 3`. -/
def nbpRetiringCount (electedInOffice : Nat) : Nat :=
  (electedInOffice + 1) / 3

/-- `nbpRetiringCount n` really is the integer nearest to `n / 3`: three times it differs from `n`
by at most one. -/
theorem nbp_retiring_count_nearest_third (n : Nat) :
    3 * nbpRetiringCount n ≤ n + 1 ∧ n ≤ 3 * nbpRetiringCount n + 1 := by
  refine ⟨z_mul_div_le 3 (n + 1), ?_⟩
  have h : n + 1 < 3 * ((n + 1) / 3 + 1) := z_lt_mul_div_succ (by decide) (n + 1)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h1 : Nat.succ n < Nat.succ (3 * ((n + 1) / 3) + 2) := h
  have h2 : n < Nat.succ (3 * ((n + 1) / 3) + 1) := Nat.lt_of_succ_lt_succ h1
  exact Nat.le_of_lt_succ h2

/-- Worked retirement counts under s. 20(1): of 4 elected Directors, 1 retires; of 3 elected Members
(one Local Board), 1; of 5, 2; of 6 (both Local Boards together), 2. Note that s. 20(1)'s phrase
"one third of the elected Directors and Members" could be read either as separate pools (elected
Directors and elected Members computed separately) or as a single combined pool; at the standard
statutory complement of 4 elected Directors + 6 elected Members (= 10), both readings agree on 3
retiring in total (`1 + 2 = 3 = nbpRetiringCount 10`). -/
theorem nbp_retiring_count_examples :
    nbpRetiringCount 4 = 1 ∧ nbpRetiringCount 3 = 1 ∧ nbpRetiringCount 5 = 2 ∧
      nbpRetiringCount 6 = 2 ∧ nbpRetiringCount (4 + 6) = nbpRetiringCount 4 + nbpRetiringCount 6 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

def nbpGeneralMeetingText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 22(1)"
    pdfFile := nbpPdf
    pdfPage := 10
    verbatim := "In the first week of March in every year, or as soon thereafter as is convenient, a general meeting shall be held annually in rotation at the towns where the Local Boards are established, at such time as may be determined by the Central Board | made up to the preceding thirty-first day of December" }

/-- Calendar length of each month from March (`3`) to December (`12`), and `0` outside that range;
none of months 3–12 depends on leap years. -/
def nbpDaysInMonthFromMarch : Nat → Nat
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

/-- s. 22(1): the annual general meeting is held "in the first week of March in every year, or as
soon thereafter as is convenient" — so on any valid calendar date from 1 March through 31 December
(rejecting dates before 1 March and impossible calendar dates such as 31 April); the Ordinance fixes
no outer limit within the year. -/
def nbpGeneralMeetingDateAdmissible (month day : Nat) : Prop :=
  3 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ nbpDaysInMonthFromMarch month

/-- s. 22(1): the accounts laid before the meeting are made up to the preceding thirty-first day
of December (month, day). -/
def nbpAccountsClosingDate : Nat × Nat := (12, 31)

/-- 1 March is admissible; the last day of February is too early. -/
theorem nbp_general_meeting_not_before_march :
    nbpGeneralMeetingDateAdmissible 3 1 ∧ ¬ nbpGeneralMeetingDateAdmissible 2 28 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, fun h => absurd h.1 (by decide)⟩

/-- Valid calendar dates such as 30 April are admissible, while impossible calendar dates (31 April,
31 June, 31 September, 31 November) are rejected. -/
theorem nbp_general_meeting_valid_calendar_dates :
    nbpGeneralMeetingDateAdmissible 4 30 ∧ ¬ nbpGeneralMeetingDateAdmissible 4 31 ∧
      ¬ nbpGeneralMeetingDateAdmissible 6 31 ∧ ¬ nbpGeneralMeetingDateAdmissible 9 31 ∧
      ¬ nbpGeneralMeetingDateAdmissible 11 31 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, fun h => absurd h.2.2.2 (by decide),
    fun h => absurd h.2.2.2 (by decide), fun h => absurd h.2.2.2 (by decide),
    fun h => absurd h.2.2.2 (by decide)⟩

def nbpVotingText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 24(1)"
    pdfFile := nbpPdf
    pdfPage := 10
    verbatim := "Every shareholder shall be entitled to attend any meeting and each shareholder who has been registered as such for a period of not less than three months prior to the date of such meeting shall when present in person and on a show of hands, have one vote; and on a poll each shareholder so registered for a like period shall have one vote for every ten shares, subject to a maximum of ten votes | Provided that no shareholder shale be entitled to vote at any meeting unless all calls or other sums presently payable by him in respect of shares of the Bank have been paid." }

/-- s. 24(1): to vote, a shareholder must have been registered for not less than three months
before the meeting and (proviso) have paid all calls and sums presently payable. -/
def nbpEntitledToVote (monthsRegisteredBeforeMeeting : Nat) (callsPaid : Bool) : Prop :=
  3 ≤ monthsRegisteredBeforeMeeting ∧ callsPaid = true

/-- s. 24(1): on a show of hands every qualified shareholder present has one vote. -/
def nbpShowOfHandsVotes : Nat := 1

/-- s. 24(1): on a poll, one vote for every ten shares, subject to a maximum of ten votes. -/
def nbpPollVotes (shares : Nat) : Nat :=
  min (shares / 10) 10

/-- No shareholder — the Federal Government included — can cast more than ten votes on a poll. -/
theorem nbp_poll_votes_capped (shares : Nat) : nbpPollVotes shares ≤ 10 :=
  z_min_le_right (shares / 10) 10

/-- The cap is reached at one hundred shares and never moves again. -/
theorem nbp_poll_votes_cap_reached (shares : Nat) (h : 100 ≤ shares) : nbpPollVotes shares = 10 := by
  have h1 : 10 ≤ shares / 10 := z_div_le_div_right 10 h
  show min (shares / 10) 10 = 10
  rw [Nat.min_def]
  by_cases hle : shares / 10 ≤ 10
  · rw [if_pos hle]
    exact Nat.le_antisymm hle h1
  · rw [if_neg hle]

/-- More shares never mean fewer poll votes. -/
theorem nbp_poll_votes_monotone (a b : Nat) (h : a ≤ b) : nbpPollVotes a ≤ nbpPollVotes b :=
  z_le_min (Nat.le_trans (z_min_le_left (a / 10) 10) (z_div_le_div_right 10 h))
    (z_min_le_right (a / 10) 10)

/-- Worked values: nine shares carry no poll vote (though one vote on a show of hands); 99 shares
carry nine; 100 shares and 2,500,000 shares both carry ten. -/
theorem nbp_poll_votes_examples :
    nbpPollVotes 9 = 0 ∧ nbpPollVotes 10 = 1 ∧ nbpPollVotes 99 = 9 ∧ nbpPollVotes 100 = 10 ∧
      nbpPollVotes 2500000 = 10 ∧ nbpShowOfHandsVotes = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Three months' registration is required; unpaid calls silence even a long-registered holder. -/
theorem nbp_voting_entitlement_edges (months : Nat) :
    nbpEntitledToVote 3 true ∧ ¬ nbpEntitledToVote 2 true ∧ ¬ nbpEntitledToVote months false :=
  ⟨⟨Nat.le_refl 3, rfl⟩, fun h => absurd h.1 (by decide), fun h => Bool.noConfusion h.2⟩

def nbpSmeLoanText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 26A(1a)"
    pdfFile := nbpPdf
    pdfPage := 14
    verbatim := "grant advances or loans, or any period exceeding one year but not exceeding five years, to such small and medium industries | Provided that the amount of advances and loans outstanding at any time under this clause shall not exceed five percent of the total amount of bank deposits at such time;" }

/-- s. 26A(1a): advances to specified small and medium industries are for a period "exceeding one
year but not exceeding five years" (in months). -/
def nbpSmeLoanTermValid (months : Nat) : Prop :=
  12 < months ∧ months ≤ 60

/-- s. 26A(1a), proviso: the amount outstanding under the clause may not at any time exceed five
per cent of total bank deposits. -/
def nbpSmeExposureWithinCap (outstandingRupees totalDepositsRupees : Nat) : Prop :=
  100 * outstandingRupees ≤ 5 * totalDepositsRupees

/-- A twelve-month loan is too short, thirteen months to sixty months qualify, sixty-one do not. -/
theorem nbp_sme_loan_term_edges :
    ¬ nbpSmeLoanTermValid 12 ∧ nbpSmeLoanTermValid 13 ∧ nbpSmeLoanTermValid 60 ∧
      ¬ nbpSmeLoanTermValid 61 :=
  ⟨fun h => absurd h.1 (by decide), ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- Exposure of exactly five per cent of deposits is allowed; anything more is not. -/
theorem nbp_sme_exposure_cap :
    nbpSmeExposureWithinCap 50 1000 ∧ ¬ nbpSmeExposureWithinCap 51 1000 :=
  ⟨by show 100 * 50 ≤ 5 * 1000; decide, by show ¬ (100 * 51 ≤ 5 * 1000); decide⟩

def nbpAuditorsText : StatutoryText :=
  { act := "National Bank of Pakistan Ordinance, 1949 (XIX of 1949)"
    citation := "Section 27(1)"
    pdfFile := nbpPdf
    pdfPage := 14
    verbatim := "Not more than two auditors who shall be Registered Accountants shall be elected and their remuneration fixed at the general meeting. The auditors may be shareholders, but no Director or Member or other officer of the Bank shall be eligible during his continuance in office." }

/-- s. 27(1): not more than two auditors are elected at the general meeting; a Director, Member or
other officer of the Bank is ineligible while in office. -/
def nbpElectedAuditorsValid (auditors : Nat) (anyAuditorIsDirectorMemberOrOfficer : Bool) : Prop :=
  auditors ≤ 2 ∧ anyAuditorIsDirectorMemberOrOfficer = false

/-- Two elected auditors are the maximum. -/
theorem nbp_auditor_cap :
    nbpElectedAuditorsValid 2 false ∧ ¬ nbpElectedAuditorsValid 3 false ∧
      ¬ nbpElectedAuditorsValid 1 true :=
  ⟨⟨Nat.le_refl 2, rfl⟩, fun h => absurd h.1 (by decide), fun h => Bool.noConfusion h.2⟩

/-! ## 3. Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002
(Ordinance No. CIII of 2002)

The rules below follow the Ordinance exactly as printed in its own PDF (as amended by the Finance
Act, 2008). Supersession note: the Schedule to the Securities Act, 2015 repeals "the whole
Ordinance", and s. 111 of that Act raises the mandatory-offer trigger from twenty-five to thirty per
cent; both points are quoted from the Securities Act PDF at the end of this section. -/

def toDisclosureText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 4(1)-(2)"
    pdfFile := toPdf
    pdfPage := 6
    verbatim := "Any acquirer who acquires voting shares, which (taken together with voting shares, if any, held by the acquirer) would entitle the acquirer to more than ten per cent voting shares in a listed company, shall disclose the aggregate of his shareholding in that company to the said company and to the stock exchange on which the voting shares of the said company are listed as provided in sub-section (2). | shall be made within two working days of,⸻ (a) the receipt of intimation of allotment of voting shares; or (b) the acquisition of voting shares, as the case may be." }

/-- s. 4(1): an acquisition which, taken together with the voting shares already held, would
entitle the acquirer to *more than* ten per cent of the voting shares of a listed company triggers
disclosure to the company and the stock exchange. -/
def toDisclosureTriggered (heldBefore acquired totalVotingShares : Nat) : Prop :=
  0 < acquired ∧ ExceedsPercent 10 (heldBefore + acquired) totalVotingShares

/-- s. 4(2): the disclosure is due within two working days of the receipt of intimation of
allotment or of the acquisition (working-day indices). -/
def toDisclosureTimely (triggerWorkingDay disclosedWorkingDay : Nat) : Prop :=
  Within 2 triggerWorkingDay disclosedWorkingDay

/-- Reaching exactly ten per cent does not trigger disclosure; one share more does. -/
theorem to_disclosure_strictly_above_ten_percent :
    ¬ toDisclosureTriggered 0 100 1000 ∧ toDisclosureTriggered 0 101 1000 ∧
      toDisclosureTriggered 100 1 1000 :=
  ⟨fun h => absurd h.2.2 (by decide), ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩

/-- The second working day is in time; the third is late. -/
theorem to_disclosure_deadline (d : Nat) :
    toDisclosureTimely d (d + 2) ∧ ¬ toDisclosureTimely d (d + 2 + 1) :=
  ⟨within_last 2 d, within_first_late 2 d⟩

def toCreepingText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 4(3)"
    pdfFile := toPdf
    pdfPage := 6
    verbatim := "Any acquirer may acquire additional voting shares in any period of twelve months after acquisition of voting shares pursuant to sub-section (1) without making disclosure as required by sub-section (1) in case the total acquisition does not exceed an aggregate of twenty-five per cent." }

/-- s. 4(3): within any twelve months after a s. 4(1) acquisition, additional voting shares may be
acquired without fresh disclosure "in case the total acquisition does not exceed an aggregate of
twenty-five per cent". The "total acquisition" is read as the acquirer's aggregate holding after
the additional purchase. -/
def toCreepingAcquisitionExcused (aggregateHoldingAfter totalVotingShares : Nat) : Prop :=
  0 < totalVotingShares ∧ 100 * aggregateHoldingAfter ≤ 25 * totalVotingShares

def toMandatoryOfferText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 5(1)"
    pdfFile := toPdf
    pdfPage := 6
    verbatim := "No person shall, directly or indirectly, acquire⸻ (a) voting shares, which (taken together with voting-hares, if any, held by such person) would entitle such person to more than twenty-five per cent voting shares in listed company; or (b) control of a listed company, unless such person makes a public announcement of offer to acquire voting shares or control of such company in accordance with this Ordinance." }

/-- s. 5(1)(a): the share limb of the mandatory public-offer trigger — an acquisition which, taken
together with shares already held, would entitle the person to *more than twenty-five per cent* of
the voting shares. -/
def toOfferTriggeredByShares (heldBefore acquired totalVotingShares : Nat) : Prop :=
  0 < acquired ∧ ExceedsPercent 25 (heldBefore + acquired) totalVotingShares

/-- s. 5(1): no such acquisition of shares, and no acquisition of control (whatever the
percentage), may be made without a public announcement of offer. -/
def toPublicOfferRequired (heldBefore acquired totalVotingShares : Nat) (acquiresControl : Bool) :
    Prop :=
  toOfferTriggeredByShares heldBefore acquired totalVotingShares ∨ acquiresControl = true

/-- The trigger is strictly above twenty-five per cent: exactly 25% needs no offer, 25% plus one
share does. -/
theorem to_offer_trigger_strictly_above_25_percent :
    ¬ toPublicOfferRequired 0 250 1000 false ∧ toPublicOfferRequired 0 251 1000 false :=
  ⟨fun h => h.elim (fun h1 => absurd h1.2.2 (by decide)) (fun h2 => Bool.noConfusion h2),
    Or.inl ⟨by decide, by decide, by decide⟩⟩

/-- Control is a free-standing trigger: acquiring control with a five per cent stake still
requires a public offer. -/
theorem to_control_triggers_offer_at_any_percentage (heldBefore acquired total : Nat) :
    toPublicOfferRequired heldBefore acquired total true :=
  Or.inr rfl

/-- Every share acquisition that triggers the public offer also triggers s. 4 disclosure — as
s. 5(2) assumes when it requires that disclosure before the announcement. -/
theorem to_offer_trigger_implies_disclosure_trigger (heldBefore acquired total : Nat)
    (h : toOfferTriggeredByShares heldBefore acquired total) :
    toDisclosureTriggered heldBefore acquired total := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : 10 * total ≤ 25 * total := Nat.mul_le_mul_right total (by decide)
  exact Nat.lt_of_le_of_lt h1 h.2.2

/-- The s. 4(3) disclosure-free band ends exactly where the s. 5 offer trigger begins: any
aggregate holding in a company is either within the 25% creeping allowance or above the offer
threshold, never both. -/
theorem to_creeping_band_meets_offer_trigger (aggregate total : Nat) (ht : 0 < total) :
    (toCreepingAcquisitionExcused aggregate total ∨ ExceedsPercent 25 aggregate total) ∧
      ¬ (toCreepingAcquisitionExcused aggregate total ∧ ExceedsPercent 25 aggregate total) := by
  refine ⟨?_, fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.2.2 h.1.2)⟩
  cases Nat.lt_or_ge (25 * total) (100 * aggregate) with
  | inl hlt => exact Or.inr ⟨ht, hlt⟩
  | inr hge => exact Or.inl ⟨ht, hge⟩

def toConsolidationText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 6(1), (3)"
    pdfFile := toPdf
    pdfPage := 7
    verbatim := "No acquirer, who has acquired more than twenty-five per cent but less than fifty-one per cent of the voting shares or control of a listed company, shall acquire additional voting shares or control unless such acquirer makes a public announcement of offer to acquire voting shares or control in accordance with this Ordinance: Provided that such acquirer shall not be required to make a fresh public announcement of offer within a period of twelve months from the date of the previous announcement. | Noting in this section shall apply to a person who has already acquired fifty-one per cent or more of the voting share or control in consequence of making a public announcement of the offer." }

/-- s. 6(1): the consolidation band — an acquirer who has acquired more than twenty-five per cent
but less than fifty-one per cent of the voting shares. (The alternative "or control" limb of
s. 6(1) is not modelled.) -/
def toConsolidationBand (held totalVotingShares : Nat) : Prop :=
  0 < totalVotingShares ∧ 25 * totalVotingShares < 100 * held ∧
    100 * held < 51 * totalVotingShares

/-- s. 6(1) with its proviso: an acquirer in the band needs a public announcement of offer for any
additional acquisition, but need not make a *fresh* announcement within twelve months of the
previous one (`none`: no previous announcement). -/
def toFreshAnnouncementRequired (held totalVotingShares : Nat)
    (monthsSincePreviousAnnouncement : Option Nat) : Prop :=
  toConsolidationBand held totalVotingShares ∧
    match monthsSincePreviousAnnouncement with
    | none => True
    | some months => 12 < months

/-- s. 6(3): s. 6 does not apply to a person who has already acquired fifty-one per cent or more
in consequence of making a public announcement of offer. -/
def toSection6Disapplied (held totalVotingShares : Nat) (acquiredThroughPublicOffer : Bool) : Prop :=
  AtLeastPercent 51 held totalVotingShares ∧ acquiredThroughPublicOffer = true

/-- The band is open at both ends: 25% and 51% are outside it, 26% and 50% inside. -/
theorem to_consolidation_band_edges :
    ¬ toConsolidationBand 25 100 ∧ toConsolidationBand 26 100 ∧ toConsolidationBand 50 100 ∧
      ¬ toConsolidationBand 51 100 :=
  ⟨fun h => absurd h.2.1 (by decide), ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- The s. 6(1) band and the s. 6(3) exemption never overlap. -/
theorem to_band_and_majority_exemption_disjoint (held total : Nat) (viaOffer : Bool) :
    ¬ (toConsolidationBand held total ∧ toSection6Disapplied held total viaOffer) :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.1.2.2 h.2.1.2)

/-- Drafting feature: a holder of fifty-one per cent or more is already outside the s. 6(1) band
by its own terms, whether or not the stake came through a public offer — so the s. 6(3) condition
"in consequence of making a public announcement" adds nothing to the share limb. -/
theorem to_majority_holder_outside_band (held total : Nat) (h : AtLeastPercent 51 held total) :
    ¬ toConsolidationBand held total :=
  fun hb => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb.2.2 h.2)

/-- The proviso's twelve months: an announcement eleven or twelve months old still covers the
acquirer; after thirteen months, or with no previous announcement, a fresh one is needed. -/
theorem to_fresh_announcement_examples :
    ¬ toFreshAnnouncementRequired 30 100 (some 12) ∧ toFreshAnnouncementRequired 30 100 (some 13) ∧
      toFreshAnnouncementRequired 30 100 none :=
  ⟨fun h => absurd (show 12 < 12 from h.2) (by decide),
    ⟨⟨by decide, by decide, by decide⟩, (by decide : 12 < 13)⟩,
    ⟨⟨by decide, by decide, by decide⟩, True.intro⟩⟩

def toNewspaperText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 9(1), (3)"
    pdfFile := toPdf
    pdfPage := 7
    verbatim := "The public announcement shall be published at least in one issue each of a daily newspaper in English language and a daily newspaper in Urdu language having circulation in the Province or Provinces in which the stock exchange, on which the target company is listed, is situated. | A copy of the public announcement shall be submitted to the Commission through the manager to the offer at least two working days before its issuance." }

/-- s. 9(1): the announcement is published in at least one issue each of an English-language daily
and an Urdu-language daily circulating in the Province(s) of the relevant stock exchange. -/
def toPublicationValid (englishDailyIssues urduDailyIssues : Nat) : Prop :=
  1 ≤ englishDailyIssues ∧ 1 ≤ urduDailyIssues

/-- s. 9(3): a copy reaches the Commission, through the manager to the offer, at least two working
days before the announcement is issued. -/
def toCommissionCopyTimely (submittedWorkingDay issuanceWorkingDay : Nat) : Prop :=
  submittedWorkingDay + 2 ≤ issuanceWorkingDay

/-- Two English dailies do not make up for a missing Urdu daily. -/
theorem to_publication_needs_both_languages :
    toPublicationValid 1 1 ∧ ¬ toPublicationValid 2 0 ∧ ¬ toPublicationValid 0 2 :=
  ⟨⟨by decide, by decide⟩, fun h => absurd h.2 (by decide), fun h => absurd h.1 (by decide)⟩

/-- A copy filed only one working day ahead is too late. -/
theorem to_commission_copy_lead_time (d : Nat) :
    toCommissionCopyTimely d (d + 2) ∧ ¬ toCommissionCopyTimely d (d + 1) :=
  ⟨Nat.le_refl (d + 2), Nat.not_succ_le_self (d + 1)⟩

def toOfferLetterText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(1)"
    pdfFile := toPdf
    pdfPage := 8
    verbatim := "Within two working days of the public announcement, the acquirer shall send a copy of the proposed offer letter to the target company at its registered office address and all the stock exchanges, where the voting shares of the company are listed, and the Commission." }

/-- s. 13(1): the proposed offer letter goes to the target company, the stock exchanges and the
Commission within two working days of the public announcement. -/
def toOfferLetterTimely (announcementWorkingDay sentWorkingDay : Nat) : Prop :=
  Within 2 announcementWorkingDay sentWorkingDay

def toAcceptanceText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(4)"
    pdfFile := toPdf
    pdfPage := 9
    verbatim := "The date of acceptance of a public offer shall be not later than the sixtieth day from the date of public announcement." }

/-- s. 13(4): the date of acceptance may not be later than the sixtieth day from the date of the
public announcement (calendar-day indices). -/
def toAcceptanceDateValid (announcementDay acceptanceDay : Nat) : Prop :=
  Within 60 announcementDay acceptanceDay

/-- The sixtieth day is the last permissible acceptance date. -/
theorem to_acceptance_sixtieth_day (d : Nat) :
    toAcceptanceDateValid d (d + 60) ∧ ¬ toAcceptanceDateValid d (d + 60 + 1) :=
  ⟨within_last 60 d, within_first_late 60 d⟩

def toExcludedInsiderText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(7)"
    pdfFile := toPdf
    pdfPage := 9
    verbatim := "Persons, other than the acquirer, representing or having interest in the target company or an insider or a beneficial owner of more than ten per cent of the voting shares during the last twelve months, shall stand excluded and shall not participate in any matters concerning or relating to a public offer including any preparatory steps leading to the offer." }

/-- s. 13(7): persons other than the acquirer who represent or have an interest in the target, or
are insiders, or were beneficial owners of *more than ten per cent* of the voting shares during
the last twelve months, stand excluded from all matters relating to the public offer. -/
def toExcludedFromOfferMatters (isAcquirer representsOrInterestedInTarget insider : Bool)
    (beneficialHolding totalVotingShares : Nat) : Prop :=
  isAcquirer = false ∧
    (representsOrInterestedInTarget = true ∨ insider = true ∨
      ExceedsPercent 10 beneficialHolding totalVotingShares)

/-- A bare ten per cent beneficial owner is not excluded on the shareholding limb; the acquirer is
never excluded. -/
theorem to_exclusion_edges (r i : Bool) (held total : Nat) :
    ¬ toExcludedFromOfferMatters false false false 100 1000 ∧
      toExcludedFromOfferMatters false false false 101 1000 ∧
      ¬ toExcludedFromOfferMatters true r i held total :=
  ⟨fun h => h.2.elim (fun h1 => Bool.noConfusion h1)
      (fun h2 => h2.elim (fun h3 => Bool.noConfusion h3) (fun h4 => absurd h4.2 (by decide))),
    ⟨rfl, Or.inr (Or.inr ⟨by decide, by decide⟩)⟩, fun h => Bool.noConfusion h.1⟩

def toCompletionText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(10)"
    pdfFile := toPdf
    pdfPage := 9
    verbatim := "The acquirer shall, within a period of thirty days from the date of the closure of public offer, complete all procedures relating to the public offer including payment of consideration to the shareholders who have accepted the public offer | grant extension of time for a period not exceeding thirty days in aggregate." }

/-- s. 13(10): all procedures, including payment of consideration, are completed within thirty
days of closure of the public offer; the proviso lets the Commission extend time, for want of
statutory approvals, by not more than thirty days in aggregate. -/
def toCompletionTimely (closureDay completionDay extensionDaysGranted : Nat) : Prop :=
  extensionDaysGranted ≤ 30 ∧ Within (30 + extensionDaysGranted) closureDay completionDay

/-- Without an extension the thirtieth day is the last. -/
theorem to_completion_unextended_deadline (d : Nat) :
    toCompletionTimely d (d + 30) 0 ∧ ¬ toCompletionTimely d (d + 31) 0 :=
  ⟨⟨by decide, within_last 30 d⟩, fun h => within_first_late 30 d h.2⟩

/-- Whatever the Commission grants, payment can never lawfully fall later than sixty days after
closure. -/
theorem to_completion_outer_bound (closureDay completionDay extension : Nat)
    (h : toCompletionTimely closureDay completionDay extension) :
    completionDay ≤ closureDay + 60 :=
  (within_mono (Nat.add_le_add_left h.1 30) h.2).2

def toWithdrawalBarText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(11)"
    pdfFile := toPdf
    pdfPage := 9
    verbatim := "In the event of withdrawal of public offer, a person shall not make any offer for acquisition of voting shares of the target company for a period of twelve months from the date of public announcement of withdrawal of public offer." }

/-- s. 13(11): after a withdrawal, no offer for the same target for twelve months from the public
announcement of withdrawal (month indices). -/
def toOfferBarredAfterWithdrawal (withdrawalAnnouncementMonth offerMonth : Nat) : Prop :=
  withdrawalAnnouncementMonth ≤ offerMonth ∧ offerMonth < withdrawalAnnouncementMonth + 12

def toDisposalBarText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 13(12)-(13)"
    pdfFile := toPdf
    pdfPage := 10
    verbatim := "In the event of non-fulfilment of obligations under Chapter III or Chapter IV of this Ordinance, a person shall not make any offer for acquisition of voting shares of any listed company for a period of twelve months from the date of closure of public offer. | shall be debarred from disposing of the undertaking or a sizeable part thereof, of the target company for a period of two years from the date of acquisition of the control." }

/-- s. 13(12): on non-fulfilment of obligations under Chapter III or IV, no offer for *any* listed
company for twelve months from closure of the public offer. -/
def toOfferBarredAfterDefault (closureMonth offerMonth : Nat) : Prop :=
  closureMonth ≤ offerMonth ∧ offerMonth < closureMonth + 12

/-- s. 13(13): an acquirer of control who did not state an intention to dispose of the undertaking
(or a sizeable part) in the announcement or offer letter is debarred from doing so for two years
from acquisition of control (year indices; ordinary-course disposals are outside the bar). -/
def toDisposalBarred (intentionDisclosed : Bool) (controlAcquiredYear disposalYear : Nat) : Prop :=
  intentionDisclosed = false ∧ controlAcquiredYear ≤ disposalYear ∧
    disposalYear < controlAcquiredYear + 2

/-- Both twelve-month bars lift in the twelfth month after their trigger. -/
theorem to_offer_bars_lift_after_twelve_months (m : Nat) :
    toOfferBarredAfterWithdrawal m (m + 11) ∧ ¬ toOfferBarredAfterWithdrawal m (m + 12) ∧
      toOfferBarredAfterDefault m (m + 11) ∧ ¬ toOfferBarredAfterDefault m (m + 12) :=
  ⟨⟨Nat.le_add_right m 11, Nat.lt_succ_self (m + 11)⟩, fun h => Nat.lt_irrefl _ h.2,
    ⟨Nat.le_add_right m 11, Nat.lt_succ_self (m + 11)⟩, fun h => Nat.lt_irrefl _ h.2⟩

/-- A disclosed intention removes the two-year disposal bar altogether. -/
theorem to_disclosed_intention_lifts_disposal_bar (acquired disposal : Nat) :
    ¬ toDisposalBarred true acquired disposal :=
  fun h => Bool.noConfusion h.1

def toTargetListText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 14(2)"
    pdfFile := toPdf
    pdfPage := 10
    verbatim := "The target company shall furnish to the acquirer, within seven days of the request of the acquirer or within seven days from the specified date mentioned in the public announcement, whichever is later" }

/-- s. 14(2): the target furnishes the list of eligible convertible-security holders within seven
days of the acquirer's request or of the specified date in the announcement, whichever is later. -/
def toSecurityHolderListDeadline (requestDay specifiedDay : Nat) : Nat :=
  max requestDay specifiedDay + 7

/-- "Whichever is later": the deadline is never earlier than seven days after either date. -/
theorem to_list_deadline_whichever_later (requestDay specifiedDay : Nat) :
    requestDay + 7 ≤ toSecurityHolderListDeadline requestDay specifiedDay ∧
      specifiedDay + 7 ≤ toSecurityHolderListDeadline requestDay specifiedDay :=
  ⟨Nat.add_le_add_right (z_le_max_left requestDay specifiedDay) 7,
    Nat.add_le_add_right (z_le_max_right requestDay specifiedDay) 7⟩

def toBoardSeatText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 14(8)"
    pdfFile := toPdf
    pdfPage := 11
    verbatim := "Where an acquirer, in compliance with the provisions of this Ordinance, has acquired at least thirty per cent of the voting shares of the target company, he shall be entitled to a proportionate representation on the board of directors of the target company as hereinafter provided." }

/-- s. 14(8): an acquirer who, in compliance with the Ordinance, has acquired *at least thirty per
cent* of the voting shares is entitled to proportionate representation on the target's board. In
this Ordinance thirty per cent is the board-representation threshold, not the offer trigger. -/
def toBoardRepresentationEntitled (compliantAcquisition : Bool) (held totalVotingShares : Nat) :
    Prop :=
  compliantAcquisition = true ∧ AtLeastPercent 30 held totalVotingShares

/-- Exactly thirty per cent suffices ("at least"); a non-compliant acquirer gets nothing. -/
theorem to_board_representation_edges (held total : Nat) :
    toBoardRepresentationEntitled true 300 1000 ∧ ¬ toBoardRepresentationEntitled true 299 1000 ∧
      ¬ toBoardRepresentationEntitled false held total :=
  ⟨⟨rfl, by decide, by decide⟩, fun h => absurd h.2.2 (by decide), fun h => Bool.noConfusion h.1⟩

/-- There is a real gap between the two thresholds: a compliant acquirer at 27% has crossed the
offer trigger but has no statutory claim to board seats. -/
theorem to_offer_trigger_below_board_threshold :
    toOfferTriggeredByShares 0 270 1000 ∧ ¬ toBoardRepresentationEntitled true 270 1000 :=
  ⟨⟨by decide, by decide, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

def toBoardClocksText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 14(10), (13), (16)"
    pdfFile := toPdf
    pdfPage := 11
    verbatim := "shall cause a meeting of the board to be held within ten days from the receipt of the notice under sub-section (9). | shall cause the election of directors to be held within thirty days from the receipt of the notice under sub-section (12). | Any irregularity in the election of directors so held may be brought to the notice of the Commission either by the management of the target company or by the acquirer within seven days of the date of such election." }

/-- s. 14(10): the target's board meets within ten days of receiving the acquirer's notice. -/
def toBoardMeetingTimely (noticeReceivedDay meetingDay : Nat) : Prop :=
  Within 10 noticeReceivedDay meetingDay

/-- s. 14(13): fresh elections are held within thirty days of receiving the s. 14(12) notice. -/
def toElectionTimely (noticeReceivedDay electionDay : Nat) : Prop :=
  Within 30 noticeReceivedDay electionDay

/-- s. 14(16): an irregularity in the election may be brought before the Commission within seven
days of the election. -/
def toElectionComplaintTimely (electionDay complaintDay : Nat) : Prop :=
  Within 7 electionDay complaintDay

/-- An election held on the last permitted day can still be challenged up to thirty-seven days
after the s. 14(12) notice, and no later. -/
theorem to_election_challenge_outer_bound (noticeDay electionDay complaintDay : Nat)
    (he : toElectionTimely noticeDay electionDay)
    (hc : toElectionComplaintTimely electionDay complaintDay) :
    complaintDay ≤ noticeDay + 37 :=
  Nat.le_trans hc.2 (Nat.add_le_add_right he.2 7)

def toManagerReportText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 15(2)(c)"
    pdfFile := toPdf
    pdfPage := 12
    verbatim := "send a report to the Commission within forty five days from the date of closure of public offer or earlier with drawal thereof." }

/-- s. 15(2)(c): the manager to the offer reports to the Commission within forty-five days from
closure of the public offer or its earlier withdrawal. -/
def toManagerReportTimely (closureOrWithdrawalDay reportDay : Nat) : Prop :=
  Within 45 closureOrWithdrawalDay reportDay

def toCompetitiveBidText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 16(1)-(3)"
    pdfFile := toPdf
    pdfPage := 13
    verbatim := "Any person, other than the acquirer who has made the first public announcement, who is desirous of making a competitive bid, shall, within twenty-one days of the public announcement of the first offer, make a public announcement of his offer for acquisition of the same voting shares of the target company. (2) No public announcement of a competitive bid shall be made after twenty-one days from the date of public announcement of the first offer. Explanation.⸻For the purpose of this section a bid shall be deemed to be competitive only if it offers a higher purchase price. (3) A competitive bid shall not be for less than the number of voting shares for which the earlier public offer has been made." }

/-- The first public offer against which a competitive bid is measured. -/
structure ToOffer where
  announcementDay : Nat
  price : Nat
  votingShares : Nat
  deriving Repr

/-- s. 16(1)–(3): a competitive bid is announced within twenty-one days of the first offer's
public announcement, offers a higher purchase price (Explanation) and is for not less than the
number of voting shares of the earlier offer. -/
def toCompetitiveBidValid (first bid : ToOffer) : Prop :=
  Within 21 first.announcementDay bid.announcementDay ∧ first.price < bid.price ∧
    first.votingShares ≤ bid.votingShares

/-- A bid on day 22, a bid matching the price, and a bid for fewer shares all fail. -/
theorem to_competitive_bid_edges :
    toCompetitiveBidValid ⟨0, 100, 500⟩ ⟨21, 101, 500⟩ ∧
      ¬ toCompetitiveBidValid ⟨0, 100, 500⟩ ⟨22, 101, 500⟩ ∧
      ¬ toCompetitiveBidValid ⟨0, 100, 500⟩ ⟨10, 100, 500⟩ ∧
      ¬ toCompetitiveBidValid ⟨0, 100, 500⟩ ⟨10, 150, 499⟩ :=
  ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, fun h => absurd h.1.2 (by decide),
    fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2 (by decide)⟩

def toBidResponseText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 16(4) proviso"
    pdfFile := toPdf
    pdfPage := 13
    verbatim := "Provided that if no such announcement is made within ten days of the public announcement of the competitive bid, the earlier offer on the original terms shall continue to be valid and binding on the acquirer who has made the earlier public offer" }

/-- s. 16(4), proviso: the first acquirer has ten days from the competitive bid's announcement to
revise or (with the Commission's approval) withdraw; otherwise the earlier offer stays binding on
its original terms. -/
def toBidResponseTimely (competitiveBidDay responseDay : Nat) : Prop :=
  Within 10 competitiveBidDay responseDay

def toUpwardRevisionText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 17"
    pdfFile := toPdf
    pdfPage := 14
    verbatim := "Irrespective of whether or not there is a competitive bid the acquirer, who has made the public announcement, may make upward revision in his offer in respect to the price and the number of voting shares to be acquired at any time up to seven working days prior to the date of the closure of public offer" }

/-- s. 17: an upward revision of price or number of shares may be made "at any time up to seven
working days prior to" closure — i.e. it must leave at least seven working days before closure. -/
def toRevisionTimelySection17 (revisionWorkingDay closureWorkingDay : Nat) : Prop :=
  revisionWorkingDay + 7 ≤ closureWorkingDay

def toCompetitiveRevisionText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 16(6)"
    pdfFile := toPdf
    pdfPage := 13
    verbatim := "shall have the option to make an upward revision of his offer in respect of the price and the number of voting shares to be acquired at any time within seven working days prior to the date of closure of the last subsisting public offer" }

/-- s. 16(6), on one literal reading of "within seven working days prior to": where there is a
competitive bid the acquirer may revise upward inside the last seven working days before closure of
the last subsisting offer. (Alternatively, read in context alongside s. 17, "within seven working
days prior to" may be read as meaning "up to seven working days prior to" — i.e. leaving at least
seven working days before closure, aligning s. 16(6) with s. 17.) -/
def toRevisionTimelySection16 (revisionWorkingDay closureWorkingDay : Nat) : Prop :=
  revisionWorkingDay < closureWorkingDay ∧ closureWorkingDay ≤ revisionWorkingDay + 7

/-- Under this literal reading of s. 16(6) as the last seven working days before closure, the
s. 16(6) and s. 17 revision windows point in opposite directions and meet on a single working day —
the seventh before closure (whereas the alternative "up to seven working days prior to" reading
aligns s. 16(6) with s. 17). -/
theorem to_revision_windows_meet_on_one_day (revision closure : Nat) :
    (toRevisionTimelySection17 revision closure ∧ toRevisionTimelySection16 revision closure) ↔
      revision + 7 = closure :=
  ⟨fun h => Nat.le_antisymm h.1 h.2.2,
    fun h => ⟨Nat.le_of_eq h, by rw [← h]; exact Nat.lt_add_of_pos_right (by decide),
      Nat.le_of_eq h.symm⟩⟩

/-- Concretely, under that literal reading with closure on working day 20: a revision on day 10
satisfies s. 17 only, while one on day 16 satisfies s. 16(6) only. -/
theorem to_revision_windows_diverge :
    toRevisionTimelySection17 10 20 ∧ ¬ toRevisionTimelySection16 10 20 ∧
      toRevisionTimelySection16 16 20 ∧ ¬ toRevisionTimelySection17 16 20 :=
  ⟨by show 10 + 7 ≤ 20; decide, fun h => absurd h.2 (by decide), ⟨by decide, by decide⟩,
    by show ¬ (16 + 7 ≤ 20); decide⟩

def toEscrowText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 20(1)-(2)"
    pdfFile := toPdf
    pdfPage := 15
    verbatim := "For the amount of consideration payable in cash, the acquirer shall, within a period of twenty-one days from the date of closure of the public offer open a special account with a scheduled bank and deposit therein such sum as would, together with ninety per cent of the security furnished under section 19, make up the entire um due and payable to the shareholders as consideration for acceptances received and accepted in terms of the public offer. (2) The unclaimed balance in the account referred to in sub-section (1) shall, at the end of six months from the date of deposit thereof, be refunded to the acquirer" }

/-- s. 20(1): the special account with a scheduled bank is opened and funded within twenty-one
days from closure of the public offer. -/
def toEscrowAccountTimely (closureDay depositDay : Nat) : Prop :=
  Within 21 closureDay depositDay

/-- s. 20(1): the deposit, together with ninety per cent of the s. 19 security, must make up the
entire cash consideration due for accepted acceptances (amounts in rupees; the comparison is
scaled by 100 to avoid fractions). -/
def toEscrowDepositCovers (depositRupees securityRupees considerationDueRupees : Nat) : Prop :=
  100 * considerationDueRupees ≤ 100 * depositRupees + 90 * securityRupees

/-- s. 20(2): the unclaimed balance is refunded to the acquirer at the end of six months from the
date of deposit (month indices). -/
def toUnclaimedBalanceRefundable (depositMonth month : Nat) : Prop :=
  depositMonth + 6 ≤ month

/-- The twenty-one-day escrow clock always expires before the unextended thirty-day completion
clock of s. 13(10). -/
theorem to_escrow_precedes_completion (closureDay depositDay : Nat)
    (h : toEscrowAccountTimely closureDay depositDay) : toCompletionTimely closureDay depositDay 0 :=
  ⟨Nat.zero_le 30, within_mono (by decide) h⟩

/-- Only ninety per cent of the security counts: with security of Rs. 500,000 against Rs. 1,000,000
due, the deposit must be Rs. 550,000, not Rs. 500,000. -/
theorem to_escrow_ninety_percent_credit :
    toEscrowDepositCovers 550000 500000 1000000 ∧ ¬ toEscrowDepositCovers 549999 500000 1000000 ∧
      ¬ toEscrowDepositCovers 500000 500000 1000000 :=
  ⟨by show 100 * 1000000 ≤ 100 * 550000 + 90 * 500000; decide,
    by show ¬ (100 * 1000000 ≤ 100 * 549999 + 90 * 500000); decide,
    by show ¬ (100 * 1000000 ≤ 100 * 500000 + 90 * 500000); decide⟩

/-- With no security furnished the whole consideration must be deposited. -/
theorem to_escrow_without_security (deposit due : Nat) (h : toEscrowDepositCovers deposit 0 due) :
    due ≤ deposit := by
  have h1 : 100 * due ≤ 100 * deposit := h
  cases Nat.lt_or_ge deposit due with
  | inl hlt => exact absurd h1 (Nat.not_le_of_gt (z_mul_lt_mul_left 100 (by decide) hlt))
  | inr hge => exact hge

def toEnquiryText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Sections 21(a), 22(1)"
    pdfFile := toPdf
    pdfPage := 15
    verbatim := "to enquire into the complaints received from the investors holding not less than one-tenth of the total voting powers in a target company | the Commission shall give not less than seven days’ notice to the acquirer, the seller, the target company, the manager to the offer as the case may be." }

/-- s. 21(a): the Commission may enquire into complaints from investors holding not less than
one-tenth of the total voting powers in the target. -/
def toComplaintThresholdMet (complainantVotes totalVotes : Nat) : Prop :=
  0 < totalVotes ∧ totalVotes ≤ 10 * complainantVotes

/-- s. 22(1): before ordering an enquiry the Commission gives not less than seven days' notice. -/
def toEnquiryNoticeSufficient (noticeDay enquiryOrderDay : Nat) : Prop :=
  noticeDay + 7 ≤ enquiryOrderDay

/-- One-tenth exactly is enough for a complaint; six days' notice is not enough for an enquiry. -/
theorem to_enquiry_edges (d : Nat) :
    toComplaintThresholdMet 100 1000 ∧ ¬ toComplaintThresholdMet 99 1000 ∧
      toEnquiryNoticeSufficient d (d + 7) ∧ ¬ toEnquiryNoticeSufficient d (d + 6) :=
  ⟨⟨by decide, by decide⟩, fun h => absurd h.2 (by decide), Nat.le_refl (d + 7),
    Nat.not_succ_le_self (d + 6)⟩

def toAcquirerDebarmentText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 26(1)"
    pdfFile := toPdf
    pdfPage := 16
    verbatim := "In the event of withdrawal of public offer, except as provided in section 18, or contravention of any provision of this Ordinance, the acquirer and any person acting in concert shall stand debarred as acquirers for the next three years." }

/-- s. 26(1): an acquirer (and any person acting in concert) who withdraws otherwise than under
s. 18, or contravenes the Ordinance, stands debarred as an acquirer for the next three years. -/
def toAcquirerDebarred (contraventionYear year : Nat) : Prop :=
  contraventionYear ≤ year ∧ year < contraventionYear + 3

def toDirectorDisqualificationText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 26(2)"
    pdfFile := toPdf
    pdfPage := 17
    verbatim := "In case the board of directors or management of the target company contravenes any provision of this Ordinance, the directors, the chief executive and the company and secretary, on a finding by the Commission, shall stand disqualified to hold any such office in a listed company for the next two years." }

/-- s. 26(2): on a finding by the Commission, the directors, chief executive and company secretary
of a contravening target stand disqualified from such office in a listed company for the next two
years. -/
def toTargetOfficerDisqualified (commissionFinding : Bool) (contraventionYear year : Nat) : Prop :=
  commissionFinding = true ∧ contraventionYear ≤ year ∧ year < contraventionYear + 2

/-- The acquirer's debarment outlasts the target officers' disqualification by a year. -/
theorem to_debarment_outlasts_disqualification (y : Nat) :
    toAcquirerDebarred y (y + 2) ∧ ¬ toTargetOfficerDisqualified true y (y + 2) ∧
      ¬ toAcquirerDebarred y (y + 3) :=
  ⟨⟨Nat.le_add_right y 2, Nat.lt_succ_self (y + 2)⟩, fun h => Nat.lt_irrefl _ h.2.2,
    fun h => Nat.lt_irrefl _ h.2⟩

def toPenaltyText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 26(3)"
    pdfFile := toPdf
    pdfPage := 17
    verbatim := "impose penalty which may extend to fifty million rupees as may be specified in the order and, in the case of a continuing default, a further sum calculated at the rate of two hundred thousand rupees for every day after the issue of such order during which the refusal, failure or contravention continues." }

/-- s. 26(3): the Commission may penalise only a wilful refusal, failure or contravention, and
only after giving the person an opportunity of being heard. -/
def toPenaltyImposable (heard wilful : Bool) : Prop :=
  heard = true ∧ wilful = true

/-- s. 26(3): the penalty may extend to fifty million rupees, plus — for a continuing default —
a further sum at the rate of two hundred thousand rupees for every day after the issue of the
order during which the default continues (figures as substituted by Act I of 2008). -/
def toPenaltyCeilingRupees (daysOfDefaultAfterOrder : Nat) : Nat :=
  50000000 + 200000 * daysOfDefaultAfterOrder

def toRegulationFineText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 29A(3)"
    pdfFile := toPdf
    pdfPage := 18
    verbatim := "Any regulation made under this section may provide that a contravention thereof shall be punishable with a fine which may extend to thirty million rupees and, where the contravention is a continuing one, with a further fine which may extend to one hundred thousand rupees for every day after the first during which such contravention continues." }

/-- s. 29A(3): regulations may prescribe a fine of up to thirty million rupees and, for a
continuing contravention, up to one hundred thousand rupees for every day *after the first*. -/
def toRegulationFineCeilingRupees (daysOfContravention : Nat) : Nat :=
  30000000 + 100000 * (daysOfContravention - 1)

/-- Ten days of continuing default after the order lift the s. 26(3) ceiling to Rs. 52 million;
ten days of contravention lift the s. 29A(3) ceiling to Rs. 30.9 million. -/
theorem to_penalty_ceiling_examples :
    toPenaltyCeilingRupees 0 = 50000000 ∧ toPenaltyCeilingRupees 10 = 52000000 ∧
      toRegulationFineCeilingRupees 1 = 30000000 ∧ toRegulationFineCeilingRupees 10 = 30900000 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Formal ceiling comparison at equal numeric day counts `days`: the s. 29A(3) regulation fine
ceiling is strictly below the s. 26(3) statutory penalty ceiling for every `days`. Note that the
two provisions measure continuing days on different bases — "every day after the first" of
contravention under s. 29A(3) versus "every day after the issue of such order" under s. 26(3) — so
in a concrete enforcement proceeding the two day counts need not be equal. -/
theorem to_regulation_fine_below_statutory_penalty (days : Nat) :
    toRegulationFineCeilingRupees days < toPenaltyCeilingRupees days := by
  have h1 : 100000 * (days - 1) ≤ 200000 * days :=
    Nat.mul_le_mul (by decide) (Nat.sub_le days 1)
  have h2 : 30000000 + 100000 * (days - 1) < 50000000 + 100000 * (days - 1) :=
    Nat.add_lt_add_right (by decide) _
  exact Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left h1 50000000)

/-- No hearing, or no wilfulness, no penalty. -/
theorem to_penalty_needs_hearing_and_wilfulness (b : Bool) :
    ¬ toPenaltyImposable false b ∧ ¬ toPenaltyImposable b false :=
  ⟨fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.2⟩

def toRegulationConsultText : StatutoryText :=
  { act := "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002 (CIII of 2002)"
    citation := "Section 29A(1) proviso"
    pdfFile := toPdf
    pdfPage := 17
    verbatim := "Provided that the power to make regulations conferred by this section shall be subject to the condition of previous publication and before making any regulations the draft thereof may be published in the manner considered most appropriate by the Commission for eliciting public opinion thereon within a period of not less than fifteen days from the date of publication." }

/-- s. 29A(1), proviso: draft regulations are published for eliciting public opinion within a
period of not less than fifteen days from publication. -/
def toRegulationConsultationValid (consultationDays : Nat) : Prop :=
  15 ≤ consultationDays

/-- Fourteen days of consultation fall short. -/
theorem to_regulation_consultation_floor :
    toRegulationConsultationValid 15 ∧ ¬ toRegulationConsultationValid 14 :=
  ⟨Nat.le_refl 15, by show ¬ (15 ≤ 14); decide⟩

/-! ### Supersession by the Securities Act, 2015 (Act No. III of 2015) -/

def saRepealText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Section 178(1)"
    pdfFile := saPdf
    pdfPage := 107
    verbatim := "The enactments specified in the Schedule to this Act are hereby repealed to the extent mentioned in the fourth column thereof." }

def saRepealScheduleText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "The Schedule"
    pdfFile := saPdf
    pdfPage := 108
    verbatim := "The Listed Companies (Substantial Acquisition of Voting Shares and Take-Overs) Ordinance 2002 (CIII of 2002). The whole Ordinance." }

/-- Securities Act, 2015, s. 178(1) read with the Schedule: once s. 178 is in operation the 2002
Ordinance stands repealed in whole (the Schedule's extent-of-repeal entry is "The whole
Ordinance"), subject to the savings in ss. 177-178 of that Act. -/
def toOrdinanceRepealed (securitiesActSection178InOperation : Bool) : Prop :=
  securitiesActSection178InOperation = true

def saSuccessorThresholdText : StatutoryText :=
  { act := "Securities Act, 2015 (III of 2015)"
    citation := "Sections 110(3), 111(a)"
    pdfFile := saPdf
    pdfPage := 74
    verbatim := "An acquirer may acquire additional voting shares within a period of twelve months after acquisition of voting shares pursuant to sub-section (1) without making disclosure as required by sub-section (1) in case the total acquisition does not exceed an aggregate of thirty per cent. | No person shall, directly or indirectly,- (a) acquire voting shares, which (taken together with voting shares, if any, held by such person) would entitle such person to more than thirty per cent voting shares in a listed company" }

/-- Securities Act, 2015, s. 111(a): the successor share trigger — *more than thirty per cent*. -/
def saOfferTriggeredByShares (heldBefore acquired totalVotingShares : Nat) : Prop :=
  0 < acquired ∧ ExceedsPercent 30 (heldBefore + acquired) totalVotingShares

/-- Securities Act, 2015, s. 110(3): the successor disclosure-free creeping allowance — an
aggregate of thirty per cent. -/
def saCreepingAcquisitionExcused (aggregateHoldingAfter totalVotingShares : Nat) : Prop :=
  0 < totalVotingShares ∧ 100 * aggregateHoldingAfter ≤ 30 * totalVotingShares

/-- Everything that triggers an offer under the 2015 Act would also have triggered one under the
2002 Ordinance, but not conversely: an acquisition taking a holder to 28% required a public offer
under the Ordinance and requires none under the Act. -/
theorem to_successor_trigger_is_higher (heldBefore acquired total : Nat)
    (h : saOfferTriggeredByShares heldBefore acquired total) :
    toOfferTriggeredByShares heldBefore acquired total ∧
      (toOfferTriggeredByShares 0 280 1000 ∧ ¬ saOfferTriggeredByShares 0 280 1000) := by
  refine ⟨⟨h.1, h.2.1, ?_⟩, ⟨by decide, by decide, by decide⟩, fun h2 => absurd h2.2.2 (by decide)⟩
  have h1 : 25 * total ≤ 30 * total := Nat.mul_le_mul_right total (by decide)
  exact Nat.lt_of_le_of_lt h1 h.2.2

/-! ## 4. Public Debt Act, 1944 (Act No. XVIII of 1944) -/

def pdaSummaryText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 9"
    pdfFile := pdaPdf
    pdfPage := 6
    verbatim := "if within six months of the death of a person who was the holder of a Government security or securities the face value of which does not in the aggregate exceed five thousand rupees or, in the case of Post Office Savings Certificates, twenty-five thousand rupees, probate of his will or letters of administration of his estate or a succession certificate issued under Part X of the Succession Act, X 1925 (XXXIX of 1925), is not produced to the Bank, or proof to the satisfaction of the Bank that proceedings have been instituted to obtain one of these is not furnished, the Bank may determine who is the person entitled to the security or securities, or to administer the estate of the deceased and may make an order vesting the security or securities in the person so determined." }

/-- The two classes of Government security distinguished by s. 9. -/
inductive PdaSecurityClass where
  | general
  | postOfficeSavingsCertificate
  deriving DecidableEq, Repr

/-- s. 9: the aggregate face-value ceiling for the summary procedure — five thousand rupees, or
twenty-five thousand rupees in the case of Post Office Savings Certificates (inserted by Act XLII
of 1958). -/
def pdaSummaryCeilingRupees : PdaSecurityClass → Nat
  | PdaSecurityClass.general => 5000
  | PdaSecurityClass.postOfficeSavingsCertificate => 25000

/-- s. 9: the State Bank may determine the person entitled and make a vesting order when the
aggregate face value is within the ceiling and, within six months of the holder's death, neither
probate, letters of administration or a succession certificate has been produced nor proof
furnished that proceedings to obtain one have been instituted (the section's "is not produced ...
or proof ... is not furnished" is read as "neither ... nor": a grant actually produced cannot be
overridden merely because no separate proof of pending proceedings was filed). The six months must
therefore have run (`monthsSinceDeath` counts completed months). -/
def pdaSummaryVestingAvailable (cls : PdaSecurityClass) (aggregateFaceValueRupees : Nat)
    (monthsSinceDeath : Nat) (representationProducedInTime proceedingsProofFurnishedInTime : Bool) :
    Prop :=
  aggregateFaceValueRupees ≤ pdaSummaryCeilingRupees cls ∧ 6 ≤ monthsSinceDeath ∧
    representationProducedInTime = false ∧ proceedingsProofFurnishedInTime = false

/-- The ceilings are inclusive: Rs. 5,000 (Rs. 25,000 for savings certificates) qualifies, one
rupee more does not. -/
theorem pda_summary_ceiling_edges :
    pdaSummaryVestingAvailable PdaSecurityClass.general 5000 6 false false ∧
      ¬ pdaSummaryVestingAvailable PdaSecurityClass.general 5001 6 false false ∧
      pdaSummaryVestingAvailable PdaSecurityClass.postOfficeSavingsCertificate 25000 6 false false ∧
      ¬ pdaSummaryVestingAvailable PdaSecurityClass.postOfficeSavingsCertificate 25001 6 false
        false :=
  ⟨⟨by decide, by decide, rfl, rfl⟩, fun h => absurd h.1 (by decide),
    ⟨by decide, by decide, rfl, rfl⟩, fun h => absurd h.1 (by decide)⟩

/-- The Bank cannot act before the six months have run, and either a timely grant or timely proof
of pending proceedings takes the case out of the summary procedure. -/
theorem pda_summary_blocked (cls : PdaSecurityClass) (value months : Nat) (a b : Bool) :
    ¬ pdaSummaryVestingAvailable cls value 5 a b ∧
      ¬ pdaSummaryVestingAvailable cls value months true b ∧
      ¬ pdaSummaryVestingAvailable cls value months a true :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => Bool.noConfusion h.2.2.1,
    fun h => Bool.noConfusion h.2.2.2⟩

/-- The savings-certificate ceiling is five times the general ceiling. -/
theorem pda_savings_certificate_ceiling_fivefold :
    pdaSummaryCeilingRupees PdaSecurityClass.postOfficeSavingsCertificate =
      5 * pdaSummaryCeilingRupees PdaSecurityClass.general := by
  decide

def pdaMinorText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 10"
    pdfFile := pdaPdf
    pdfPage := 6
    verbatim := "When a Government security or securities belong to a minor or a person who is insane and incapable of managing his affairs and the face value of the security or securities does not in the aggregate exceed five thousand rupees, the Bank may make such order as it thinks fit for the vesting of such security or securities in such person as it considers represents the minor or insane person." }

/-- s. 10: where securities belong to a minor or to a person who is insane and incapable of
managing his affairs, and their aggregate face value does not exceed five thousand rupees, the
Bank may vest them in a representative. Section 10 carries no higher figure for savings
certificates. -/
def pdaMinorOrInsaneVestingAvailable (holderMinorOrInsane : Bool) (aggregateFaceValueRupees : Nat) :
    Prop :=
  holderMinorOrInsane = true ∧ aggregateFaceValueRupees ≤ 5000

/-- Rs. 25,000 of Post Office Savings Certificates can pass summarily on death under s. 9, yet the
same holding belonging to a minor is outside s. 10. -/
theorem pda_minor_ceiling_has_no_savings_certificate_uplift :
    pdaSummaryVestingAvailable PdaSecurityClass.postOfficeSavingsCertificate 25000 6 false false ∧
      ¬ pdaMinorOrInsaneVestingAvailable true 25000 ∧ pdaMinorOrInsaneVestingAvailable true 5000 :=
  ⟨⟨by decide, by decide, rfl, rfl⟩, fun h => absurd h.2 (by decide), ⟨rfl, by decide⟩⟩

def pdaDisputeText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 12(4)"
    pdfFile := pdaPdf
    pdfPage := 7
    verbatim := "On the expiry of six months from the issue of the notices referred to in sub-section (3), the Bank may make an order vesting in the person, found by the Bank to be entitled to the security, the security and any unpaid interest thereon." }

/-- s. 12(4): after a summary determination of disputed title, the vesting order may be made only
on the expiry of six months from the issue of the notices of the result (month indices). -/
def pdaDisputeVestingOrderPermitted (resultNoticeMonth orderMonth : Nat) : Prop :=
  resultNoticeMonth + 6 ≤ orderMonth

/-- An order in the fifth month after the notices is premature. -/
theorem pda_dispute_six_month_standstill (m : Nat) :
    pdaDisputeVestingOrderPermitted m (m + 6) ∧ ¬ pdaDisputeVestingOrderPermitted m (m + 5) :=
  ⟨Nat.le_refl (m + 6), Nat.not_succ_le_self (m + 5)⟩

def pdaBondText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 16(1)"
    pdfFile := pdaPdf
    pdfPage := 8
    verbatim := "the Bank may require the person in whose favour the order is to be made to execute a bond with one or more sureties in such form as may be prescribed or to furnish security not exceeding twice the value of the subject-matter of the order, to be held at the disposal of the Bank" }

/-- s. 16(1): security demanded before an order may not exceed twice the value of the
subject-matter of the order. -/
def pdaSecurityDemandValid (securityRupees subjectMatterRupees : Nat) : Prop :=
  securityRupees ≤ 2 * subjectMatterRupees

/-- For a Rs. 5,000 holding the Bank may ask for up to Rs. 10,000 and no more. -/
theorem pda_security_twice_value_cap :
    pdaSecurityDemandValid 10000 5000 ∧ ¬ pdaSecurityDemandValid 10001 5000 :=
  ⟨by show 10000 ≤ 2 * 5000; decide, by show ¬ (10001 ≤ 2 * 5000); decide⟩

def pdaInterestStopText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 22"
    pdfFile := pdaPdf
    pdfPage := 9
    verbatim := "Save as otherwise expressly provided in the terms of a Government security, no person shall be entitled to claim interest on such security in respect of any period which has elapsed after the earliest date on which demand could have been made for the payment of the amount due on such security." }

/-- s. 22: unless the terms of the security expressly provide otherwise, no interest can be
claimed for any period after the earliest date on which payment of the amount due could have been
demanded (date indices). -/
def pdaInterestClaimableForPeriodEnding (termsExpresslyProvideOtherwise : Bool)
    (earliestDemandDate periodEndDate : Nat) : Prop :=
  termsExpresslyProvideOtherwise = true ∨ periodEndDate ≤ earliestDemandDate

/-- Holding a matured security earns nothing: interest stops at the earliest demand date. -/
theorem pda_no_interest_after_maturity (maturity later : Nat) (h : maturity < later) :
    ¬ pdaInterestClaimableForPeriodEnding false maturity later :=
  fun hc => hc.elim (fun h1 => Bool.noConfusion h1)
    (fun h2 => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h h2))

def pdaLimitationText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 24"
    pdfFile := pdaPdf
    pdfPage := 9
    verbatim := "Where no shorter period of limitation is fixed by any law for the time being in force, the liability of Government in respect of any interest payment due on a Government security shall terminate on the expiry of six years from the date on which the amount due by way of interest became payable." }

/-- s. 24: where no shorter period of limitation is fixed by any other law, the Government's
liability for an *interest* payment terminates on the expiry of six years from the date it became
payable. `shorterPeriodYears` is the period (if any) fixed by another law. -/
def pdaInterestLimitationYears (shorterPeriodYears : Option Nat) : Nat :=
  match shorterPeriodYears with
  | none => 6
  | some years => min years 6

/-- Whether the liability for an interest payment still subsists at `claimYear`. `payableYear` and
`claimYear` are coarse whole-year indices (counting completed years from the payable date and
abstracting away intra-year calendar dates; `claimYear ≤ payableYear + limit` models claims up to
the expiry boundary, and larger year indices are extinguished). -/
def pdaInterestLiabilitySubsists (shorterPeriodYears : Option Nat) (payableYear claimYear : Nat) :
    Prop :=
  Within (pdaInterestLimitationYears shorterPeriodYears) payableYear claimYear

/-- The default period is six years and no other law can lengthen it under s. 24. -/
theorem pda_interest_limitation_at_most_six_years (shorter : Option Nat) :
    pdaInterestLimitationYears none = 6 ∧ pdaInterestLimitationYears shorter ≤ 6 := by
  refine ⟨rfl, ?_⟩
  cases shorter with
  | none => exact Nat.le_refl 6
  | some years => exact z_min_le_right years 6

/-- Under the coarse whole-year index convention, liability still subsists at year offset 6 (the
six-year expiry boundary) and is extinguished at year offset 7. -/
theorem pda_interest_liability_window (y : Nat) :
    pdaInterestLiabilitySubsists none y (y + 6) ∧ ¬ pdaInterestLiabilitySubsists none y (y + 6 + 1) :=
  ⟨within_last 6 y, within_first_late 6 y⟩

/-- A three-year period under another law displaces the six years. -/
theorem pda_shorter_limitation_prevails (y : Nat) :
    pdaInterestLimitationYears (some 3) = 3 ∧ ¬ pdaInterestLiabilitySubsists (some 3) y (y + 3 + 1) :=
  ⟨by decide, within_first_late 3 y⟩

def pdaPenaltyText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 27(1)"
    pdfFile := pdaPdf
    pdfPage := 9
    verbatim := "If any person, for the purpose of obtaining for himself or for any other person any title to a Government security, makes to any authority under this Act in any application made under this Act or in the course of any inquiry undertaken in pursuance of this Act any statement which is false and which he either knows to be false or does not believe to be true he shall be punishable with imprisonment for a term which may extend to six months, or with fine or with both." }

/-- s. 27(1): a knowingly false statement made to obtain title to a Government security is
punishable with imprisonment up to six months, or with fine (no statutory ceiling), or both. -/
def pdaSentenceLawful (s : Sentence) : Prop :=
  s.imprisonmentMonths ≤ 6

def pdaCognizanceText : StatutoryText :=
  { act := "Public Debt Act, 1944 (XVIII of 1944)"
    citation := "Section 27(2)"
    pdfFile := pdaPdf
    pdfPage := 10
    verbatim := "No Court shall take cognizance of any offence under sub-section (1) except on the complaint of the Bank." }

/-- s. 27(2): no Court may take cognizance except on the complaint of the Bank. -/
def pdaCognizanceCompetent (complaintByStateBank : Bool) : Prop :=
  complaintByStateBank = true

/-- Six months is the ceiling, and a private complaint cannot start the prosecution. -/
theorem pda_penalty_edges (fine : Nat) :
    pdaSentenceLawful ⟨6, fine⟩ ∧ ¬ pdaSentenceLawful ⟨7, fine⟩ ∧ ¬ pdaCognizanceCompetent false :=
  ⟨Nat.le_refl 6, by show ¬ (7 ≤ 6); decide, fun h => Bool.noConfusion h⟩

/-! ## 5. Provident Funds Act, 1925 (Act No. XIX of 1925) -/

def pfaDependantText : StatutoryText :=
  { act := "Provident Funds Act, 1925 (XIX of 1925)"
    citation := "Section 2(c)"
    pdfFile := pfaPdf
    pdfPage := 3
    verbatim := "means any of the following relatives of a deceased subscriber to, or a depositor in,a Provident Fund, namely, a wife, husband, parent, child, minor brother, unmarried sister and a deceased son's widow and child, and, where no parent of the subscriber or depositor is alive, a paternal grand-parent;" }

/-- Relatives of a deceased subscriber or depositor, as far as s. 2(c) distinguishes them. -/
inductive PfaRelative where
  | wife
  | husband
  | parent
  | child
  | minorBrother
  | adultBrother
  | unmarriedSister
  | marriedSister
  | deceasedSonsWidow
  | deceasedSonsChild
  | paternalGrandParent
  | maternalGrandParent
  | otherRelative
  deriving DecidableEq, Repr

/-- s. 2(c): the closed list of dependants. A paternal grand-parent qualifies only where no parent
of the subscriber or depositor is alive. -/
def pfaIsDependant (r : PfaRelative) (anyParentAlive : Bool) : Bool :=
  match r with
  | PfaRelative.wife => true
  | PfaRelative.husband => true
  | PfaRelative.parent => true
  | PfaRelative.child => true
  | PfaRelative.minorBrother => true
  | PfaRelative.unmarriedSister => true
  | PfaRelative.deceasedSonsWidow => true
  | PfaRelative.deceasedSonsChild => true
  | PfaRelative.paternalGrandParent => !anyParentAlive
  | PfaRelative.adultBrother => false
  | PfaRelative.marriedSister => false
  | PfaRelative.maternalGrandParent => false
  | PfaRelative.otherRelative => false

/-- A paternal grand-parent is a dependant exactly when no parent survives. -/
theorem pfa_paternal_grandparent_only_without_parents (anyParentAlive : Bool) :
    pfaIsDependant PfaRelative.paternalGrandParent anyParentAlive = true ↔ anyParentAlive = false := by
  cases anyParentAlive with
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | true => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- An adult brother, a married sister and a maternal grand-parent are never dependants, whatever
the state of the family. -/
theorem pfa_non_dependants (anyParentAlive : Bool) :
    pfaIsDependant PfaRelative.adultBrother anyParentAlive = false ∧
      pfaIsDependant PfaRelative.marriedSister anyParentAlive = false ∧
      pfaIsDependant PfaRelative.maternalGrandParent anyParentAlive = false :=
  ⟨rfl, rfl, rfl⟩

def pfaProtectionText : StatutoryText :=
  { act := "Provident Funds Act, 1925 (XIX of 1925)"
    citation := "Section 3(1)"
    pdfFile := pfaPdf
    pdfPage := 3
    verbatim := "A compulsory deposit in any Government or Railway Provident Fund shall not in any way be capable of being assigned or charged and shall not be liable to attachment under any decree or order of any Civil, Revenue or Criminal Court in respect of any debt or liability incurred by the subscriber or depositor, and neither the Official Assignee nor any receiver appointed under the Provincial Insolvency Act, 1920 (V of 1920), shall be entitled to, or have any claim on, any such compulsory deposit." }

/-- s. 3(1): a compulsory deposit in a Government or Railway Provident Fund cannot be assigned or
charged, is not liable to attachment under any decree or order of any Civil, Revenue or Criminal
Court for the subscriber's debts, and is beyond the reach of the Official Assignee or a receiver.
The immunity is absolute: the subsection sets no rupee ceiling and makes no exception for any class
of decree. -/
def pfaImmuneFromAttachment (governmentOrRailwayFund compulsoryDeposit : Bool) : Prop :=
  governmentOrRailwayFund = true ∧ compulsoryDeposit = true

/-- Section 3(1) protects compulsory deposits only, and only in Government or Railway funds (or
funds to which the Act is applied under s. 8 as if they were Government funds). -/
theorem pfa_attachment_immunity_scope (b : Bool) :
    pfaImmuneFromAttachment true true ∧ ¬ pfaImmuneFromAttachment b false ∧
      ¬ pfaImmuneFromAttachment false b :=
  ⟨⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.1⟩

def pfaRepaymentText : StatutoryText :=
  { act := "Provident Funds Act, 1925 (XIX of 1925)"
    citation := "Section 4(1)(a)-(c)"
    pdfFile := pfaPdf
    pdfPage := 4
    verbatim := "(a) if the sum or balance, or any part thereof, vests in a dependant under the provisions of section 3, pay the same to the dependant or to such person as may be authorised by law to receive payment on his behalf; or (b) if the whole sum or balance, as the case may be, does not exceed five thousand rupees, pay the same, or any part thereof, which is not payable under clause (a), to any person nominated to receive it under the rules of the Fund, or, if no person is so nominated, to any person appearing to him to be otherwise entitled to receive it; or (c) in the case of any sum or balance, or any part thereof, which is not payable to any person under clause (a) or clause (b) pay the same,___ (i) to any person nominated to receive it under the rules of the Fund, on production by such person of probate or letters of administration | (ii) where no person is so nominated, to any person who produces such probate, letters or certificate;" }

/-- The persons to whom the paying officer must pay on the death of a subscriber (s. 4(1)). -/
inductive PfaPayee where
  | dependant
  | nomineeWithoutProbate
  | personAppearingEntitled
  | nomineeOnProbateOrCertificate
  | holderOfProbateOrCertificate
  deriving DecidableEq, Repr

/-- s. 4(1)(a)–(c): the statutory order of payment. A part vesting in a dependant under s. 3 goes
to the dependant (clause (a)). For any other part, if the *whole* sum or balance does not exceed
five thousand rupees it goes to the nominee or, failing one, to any person appearing entitled
(clause (b)); otherwise only against probate, letters of administration or a succession
certificate (clause (c)). -/
def pfaPayee (partVestsInDependant : Bool) (wholeSumRupees : Nat) (nomineeExists : Bool) :
    PfaPayee :=
  if partVestsInDependant = true then PfaPayee.dependant
  else if wholeSumRupees ≤ 5000 then
    (if nomineeExists = true then PfaPayee.nomineeWithoutProbate
      else PfaPayee.personAppearingEntitled)
  else
    (if nomineeExists = true then PfaPayee.nomineeOnProbateOrCertificate
      else PfaPayee.holderOfProbateOrCertificate)

/-- Whether the payee must produce probate, letters of administration or a certificate. -/
def pfaProbateOrCertificateRequired : PfaPayee → Bool
  | PfaPayee.nomineeOnProbateOrCertificate => true
  | PfaPayee.holderOfProbateOrCertificate => true
  | _ => false

/-- A dependant is paid without probate whatever the amount. -/
theorem pfa_dependant_paid_without_probate (wholeSum : Nat) (nominee : Bool) :
    pfaPayee true wholeSum nominee = PfaPayee.dependant ∧
      pfaProbateOrCertificateRequired (pfaPayee true wholeSum nominee) = false :=
  ⟨rfl, rfl⟩

/-- The Rs. 5,000 line is inclusive: at Rs. 5,000 a nominee (or apparent claimant) is paid without
probate; at Rs. 5,001 probate or a certificate is required. -/
theorem pfa_five_thousand_rupee_line :
    pfaPayee false 5000 true = PfaPayee.nomineeWithoutProbate ∧
      pfaPayee false 5000 false = PfaPayee.personAppearingEntitled ∧
      pfaPayee false 5001 true = PfaPayee.nomineeOnProbateOrCertificate ∧
      pfaPayee false 5001 false = PfaPayee.holderOfProbateOrCertificate :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Above the line no one but a dependant is paid without probate or a certificate. -/
theorem pfa_probate_required_above_line (wholeSum : Nat) (nominee : Bool) (h : 5000 < wholeSum) :
    pfaProbateOrCertificateRequired (pfaPayee false wholeSum nominee) = true := by
  unfold pfaPayee
  rw [if_neg (fun hf => Bool.noConfusion hf : ¬ (false = true)), if_neg (Nat.not_le_of_gt h)]
  cases nominee with
  | false => rfl
  | true => rfl

def pfaNomineeText : StatutoryText :=
  { act := "Provident Funds Act, 1925 (XIX of 1925)"
    citation := "Section 5(1)"
    pdfFile := pfaPdf
    pdfPage := 5
    verbatim := "the said person shall, on the death as aforesaid of the subscriber or depositor, become entitled, to the exclusion of all other persons, to receive such sum or part thereof, as the case may be, unless | and if the said person predeceases the subscriber or depositor, the nomination shall, so far as it relates to the right conferred upon the said person, become void and of no effect" }

/-- What a nomination under the rules of the Fund achieves on the subscriber's death (s. 5(1)). -/
inductive PfaNominationOutcome where
  | nomineeEntitledExclusively
  | substituteNomineeEntitled
  | nominationOfNoEffect
  deriving DecidableEq, Repr

/-- s. 5(1): the nominee takes to the exclusion of all other persons unless the nomination has
been varied or cancelled, or has become invalid on a specified contingency; if the nominee
predeceases the subscriber the nomination is void, save that a duly nominated substitute takes in
his stead (proviso). -/
def pfaNominationOutcome (variedOrCancelled invalidatedByContingency nomineePredeceased
    substituteDulyNominated : Bool) : PfaNominationOutcome :=
  match variedOrCancelled, invalidatedByContingency, nomineePredeceased, substituteDulyNominated with
  | true, _, _, _ => PfaNominationOutcome.nominationOfNoEffect
  | false, true, _, _ => PfaNominationOutcome.nominationOfNoEffect
  | false, false, true, true => PfaNominationOutcome.substituteNomineeEntitled
  | false, false, true, false => PfaNominationOutcome.nominationOfNoEffect
  | false, false, false, _ => PfaNominationOutcome.nomineeEntitledExclusively

/-- A subsisting nomination in favour of a surviving nominee gives an exclusive right; a nominee
who predeceases takes nothing, and only a duly nominated substitute steps in. -/
theorem pfa_nomination_outcomes (s : Bool) :
    pfaNominationOutcome false false false s = PfaNominationOutcome.nomineeEntitledExclusively ∧
      pfaNominationOutcome false false true false = PfaNominationOutcome.nominationOfNoEffect ∧
      pfaNominationOutcome false false true true =
        PfaNominationOutcome.substituteNomineeEntitled :=
  ⟨rfl, rfl, rfl⟩

def pfaDeductionText : StatutoryText :=
  { act := "Provident Funds Act, 1925 (XIX of 1925)"
    citation := "Section 6"
    pdfFile := pfaPdf
    pdfPage := 6
    verbatim := "(a) any amount due under a liability incurred by the subscriber or depositor to Government or the Railway Administration, but not exceeding in any case the total amount of any contributions credited to the account of the subscriber or depositor and of any interest or increment which has accrued on such contributions; or (b) where the subscriber or depositor has been dismissed from his employment for any reasons specified in this behalf in the rules of the Fund, or where he has resigned such employment within five years of the commencement thereof, the whole or any part of the amount of any such contributions, interest and increment." }

/-- s. 6(a): from a contributory fund, if the authority specified in the rules so directs, an
amount due under a liability incurred by the subscriber to the Government or Railway Administration
may be deducted, "but not exceeding in any case" the contributions credited to his account with the
interest or increment accrued on them. -/
def pfaLiabilityDeduction (liabilityDueRupees contributionsWithInterestRupees : Nat) : Nat :=
  min liabilityDueRupees contributionsWithInterestRupees

/-- s. 6(b): the whole or any part of those contributions (with interest and increment) may be
withheld where the subscriber was dismissed for a reason specified in the rules of the Fund, or
resigned within five years of the commencement of his employment. `employmentCommencedYear` and
`resignationYear` are coarse whole-year indices (counting completed years of service and
abstracting away intra-year calendar dates; year offset `5` marks the five-year boundary). -/
def pfaForfeitureOfContributionsAvailable (dismissedForSpecifiedReason resigned : Bool)
    (employmentCommencedYear resignationYear : Nat) : Prop :=
  dismissedForSpecifiedReason = true ∨
    (resigned = true ∧ Within 5 employmentCommencedYear resignationYear)

/-- What the subscriber receives after a s. 6(a) deduction: his own subscriptions (with their
interest) plus whatever is left of the contributions. -/
def pfaPayableAfterLiabilityDeduction (ownSubscriptionsWithInterestRupees
    contributionsWithInterestRupees liabilityDueRupees : Nat) : Nat :=
  ownSubscriptionsWithInterestRupees +
    (contributionsWithInterestRupees -
      pfaLiabilityDeduction liabilityDueRupees contributionsWithInterestRupees)

/-- The deduction can never exceed either the liability or the contributions. -/
theorem pfa_liability_deduction_capped (liability contributions : Nat) :
    pfaLiabilityDeduction liability contributions ≤ liability ∧
      pfaLiabilityDeduction liability contributions ≤ contributions :=
  ⟨z_min_le_left liability contributions, z_min_le_right liability contributions⟩

/-- However large the liability, the subscriber's own subscriptions are never touched by s. 6(a). -/
theorem pfa_own_subscriptions_never_deducted (own contributions liability : Nat) :
    own ≤ pfaPayableAfterLiabilityDeduction own contributions liability :=
  Nat.le_add_right own _

/-- A liability larger than the contributions exhausts them and leaves exactly the subscriber's
own money. -/
theorem pfa_large_liability_exhausts_contributions (own contributions liability : Nat)
    (h : contributions ≤ liability) :
    pfaPayableAfterLiabilityDeduction own contributions liability = own := by
  have hmin : min liability contributions = contributions := by
    rw [Nat.min_def]
    by_cases hle : liability ≤ contributions
    · rw [if_pos hle]
      exact Nat.le_antisymm hle h
    · rw [if_neg hle]
  show own + (contributions - min liability contributions) = own
  rw [hmin, Nat.sub_self, Nat.add_zero]

/-- Under the coarse whole-year index convention, resignation at year offset 5 (up to the five-year
mark) still exposes employer contributions to withholding, whereas year offset 6 does not (absent
dismissal). -/
theorem pfa_resignation_five_year_window (y : Nat) :
    pfaForfeitureOfContributionsAvailable false true y (y + 5) ∧
      ¬ pfaForfeitureOfContributionsAvailable false true y (y + 5 + 1) :=
  ⟨Or.inr ⟨rfl, within_last 5 y⟩,
    fun h => h.elim (fun h1 => Bool.noConfusion h1) (fun h2 => within_first_late 5 y h2.2)⟩

/-! ## 6. Government Savings Banks Act, 1873 (Act No. V of 1873) -/

def gsbNominationText : StatutoryText :=
  { act := "Government Savings Banks Act, 1873 (V of 1873)"
    citation := "Section 4(2)-(3)"
    pdfFile := gsbPdf
    pdfPage := 4
    verbatim := "(2) The person or persons nominated under sub-section (1) shall, notwithstanding anything contained in any other law for the time being in force or in any disposition, whether testamentary or otherwise, by a depositor of the deposit or any part thereof, be entitled, to the exclusion of all other persons, to receive the deposit or part to which the nomination relates. (3) Where any person nominated under sub-section (1) dies before the death of the depositor or before he has received any sum thereunder, the nomination shall cease to have any effect." }

/-- s. 4(2)–(3): a nominee is entitled to the nominated deposit to the exclusion of all other
persons, but the nomination ceases to have any effect if the nominee dies before the depositor
"or before he has received any sum thereunder". -/
def gsbNomineeEntitledExclusively (nominationSubsisting nomineeDiedBeforeDepositor
    nomineeDiedBeforeReceipt : Bool) : Prop :=
  nominationSubsisting = true ∧ nomineeDiedBeforeDepositor = false ∧
    nomineeDiedBeforeReceipt = false

/-- A nominee who survives the depositor but dies before being paid takes nothing: the nomination
lapses and the nominee's own estate has no claim under it. -/
theorem gsb_nominee_must_survive_until_receipt (subsisting predeceased : Bool) :
    ¬ gsbNomineeEntitledExclusively subsisting predeceased true ∧
      gsbNomineeEntitledExclusively true false false :=
  ⟨fun h => Bool.noConfusion h.2.2, ⟨rfl, rfl, rfl⟩⟩

def gsbSummaryText : StatutoryText :=
  { act := "Government Savings Banks Act, 1873 (V of 1873)"
    citation := "Section 4(5)"
    pdfFile := gsbPdf
    pdfPage := 4
    verbatim := "(5) In any case where⸻ (a) a depositor dies without making any nomination under sub-section (1) in respect of the whole of the deposit standing to his credit, or after any such nomination if made, has ceased to have effect under sub-section (3); (b) the deposit, or the part of the deposit in respect of which no nomination has been made, does not exceed twenty-five thousand rupees; and (c) the probate of the will of the depositor, or the letters of administration of his estate, or a succession certificate under the Succession Act, 1925 (XXXIX of 1925) is not, within three months of the death of the depositor, produced to the Secretary of the Government Savings Bank concerned, payment of the deposit, or the part as aforesaid, may be made to the person appearing to be entitled to receive it or to administer the estate of the deceased" }

/-- s. 4(5)(b): the ceiling for summary payment of an un-nominated deposit — twenty-five thousand
rupees (as substituted by Act XXIV of 1965). -/
def gsbSummaryCeilingRupees : Nat := 25000

/-- s. 4(5): the deposit (or the part not covered by an effective nomination) may be paid to the
person appearing entitled when it does not exceed Rs. 25,000 and no probate, letters of
administration or succession certificate has been produced to the Secretary within three months of
the depositor's death. The three months must therefore have run (`monthsSinceDeath` counts
completed months). -/
def gsbSummaryPaymentAvailable (unnominatedDepositRupees monthsSinceDeath : Nat)
    (representationProducedWithinThreeMonths : Bool) : Prop :=
  0 < unnominatedDepositRupees ∧ unnominatedDepositRupees ≤ gsbSummaryCeilingRupees ∧
    3 ≤ monthsSinceDeath ∧ representationProducedWithinThreeMonths = false

/-- Rs. 25,000 is inside the summary route and Rs. 25,001 outside it; nothing can be paid in the
second month; and a grant produced in time closes the route. -/
theorem gsb_summary_payment_edges (amount months : Nat) :
    gsbSummaryPaymentAvailable 25000 3 false ∧ ¬ gsbSummaryPaymentAvailable 25001 3 false ∧
      ¬ gsbSummaryPaymentAvailable 25000 2 false ∧
      ¬ gsbSummaryPaymentAvailable amount months true :=
  ⟨⟨by decide, by decide, by decide, rfl⟩, fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.2.1 (by decide), fun h => Bool.noConfusion h.2.2.2⟩

/-- A fully nominated deposit leaves nothing for s. 4(5): the nominee takes under s. 4(2). -/
theorem gsb_no_summary_payment_when_fully_nominated (months : Nat) (produced : Bool) :
    ¬ gsbSummaryPaymentAvailable 0 months produced :=
  fun h => Nat.lt_irrefl 0 h.1

/-- The savings-bank clock is half the Public Debt Act clock: an estate of Rs. 5,000 can be paid
out by a savings bank after three months, while the State Bank must wait six months before vesting
Government securities of the same value. -/
theorem gsb_clock_shorter_than_public_debt_clock :
    gsbSummaryPaymentAvailable 5000 3 false ∧
      ¬ pdaSummaryVestingAvailable PdaSecurityClass.general 5000 3 false false ∧
      pdaSummaryVestingAvailable PdaSecurityClass.general 5000 6 false false :=
  ⟨⟨by decide, by decide, by decide, rfl⟩, fun h => absurd h.2.1 (by decide),
    ⟨by decide, by decide, rfl, rfl⟩⟩

def gsbCourtFeeText : StatutoryText :=
  { act := "Government Savings Banks Act, 1873 (V of 1873)"
    citation := "Section 8"
    pdfFile := gsbPdf
    pdfPage := 5
    verbatim := "Where the amount of the deposit belonging to the estate of a deceased depositor does not exceed three thousand rupees, such amount shall be excluded in computing the fee chargeable, under the Court-fees Act, 1870 (VII of 1870), on the probate, or letters of administration, or certificate (if any), granted in respect of his property" }

/-- s. 8: where the deposit belonging to the estate does not exceed three thousand rupees (and the
Secretary's certificate of its amount is exhibited — proviso), the deposit is excluded in
computing the court-fee on probate, letters of administration or a certificate. -/
def gsbCourtFeeBaseRupees (estateValueRupees depositRupees : Nat) (certificateExhibited : Bool) :
    Nat :=
  if depositRupees ≤ 3000 ∧ certificateExhibited = true then estateValueRupees - depositRupees
  else estateValueRupees

/-- The exclusion is all-or-nothing: a Rs. 3,000 deposit drops out of the fee base entirely, while
a Rs. 3,001 deposit is charged in full (not merely on the excess). -/
theorem gsb_court_fee_cliff :
    gsbCourtFeeBaseRupees 10000 3000 true = 7000 ∧ gsbCourtFeeBaseRupees 10001 3001 true = 10001 ∧
      gsbCourtFeeBaseRupees 10000 3000 false = 10000 :=
  ⟨by decide, by decide, by decide⟩

/-- The fee base never exceeds the value of the estate. -/
theorem gsb_court_fee_base_le_estate (estate deposit : Nat) (certificate : Bool) :
    gsbCourtFeeBaseRupees estate deposit certificate ≤ estate := by
  unfold gsbCourtFeeBaseRupees
  by_cases h : deposit ≤ 3000 ∧ certificate = true
  · rw [if_pos h]
    exact Nat.sub_le estate deposit
  · rw [if_neg h]
    exact Nat.le_refl estate

def gsbMinorText : StatutoryText :=
  { act := "Government Savings Banks Act, 1873 (V of 1873)"
    citation := "Section 10"
    pdfFile := gsbPdf
    pdfPage := 6
    verbatim := "Any deposit made by, or on behalf of, any minor may be paid to him personally if he made the deposit, or to his guardian for his use if the deposit was made by any person other than the minor, together with the interest accrued thereon." }

/-- To whom a minor's deposit may be paid under s. 10. -/
inductive GsbMinorPayee where
  | minorPersonally
  | guardianForHisUse
  deriving DecidableEq, Repr

/-- s. 10: a deposit made by the minor himself may be paid to him personally; a deposit made by
any other person on his behalf is paid to his guardian for his use. The Act sets no age floor and
no rupee ceiling for either route. -/
def gsbMinorPayee (depositMadeByMinorHimself : Bool) : GsbMinorPayee :=
  if depositMadeByMinorHimself = true then GsbMinorPayee.minorPersonally
  else GsbMinorPayee.guardianForHisUse

/-- The payee turns on who made the deposit. -/
theorem gsb_minor_payee_by_depositor :
    gsbMinorPayee true = GsbMinorPayee.minorPersonally ∧
      gsbMinorPayee false = GsbMinorPayee.guardianForHisUse :=
  ⟨rfl, rfl⟩

def gsbLunaticText : StatutoryText :=
  { act := "Government Savings Banks Act, 1873 (V of 1873)"
    citation := "Section 12"
    pdfFile := gsbPdf
    pdfPage := 6
    verbatim := "such Secretary may, from time to time, make payments out of the deposit to any proper person | Where a committee or manager of the depositor’s estate has been duly appointed, nothing in this section authorizes payments to any person other than such committee or manager." }

/-- s. 12: once the depositor's insanity or incapacity is proved to the Secretary's satisfaction,
payments may be made to "any proper person" — but where a committee or manager of the estate has
been duly appointed, to no one else. -/
def gsbLunaticPaymentAuthorised (incapacityProved committeeOrManagerAppointed
    payeeIsCommitteeOrManager payeeIsProperPerson : Bool) : Prop :=
  incapacityProved = true ∧
    (if committeeOrManagerAppointed = true then payeeIsCommitteeOrManager = true
      else payeeIsProperPerson = true)

/-- An appointed committee or manager displaces every other "proper person". -/
theorem gsb_committee_displaces_proper_person :
    ¬ gsbLunaticPaymentAuthorised true true false true ∧
      gsbLunaticPaymentAuthorised true true true false ∧
      gsbLunaticPaymentAuthorised true false false true :=
  ⟨fun h => Bool.noConfusion (show false = true from h.2), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## 7. Post Office National Savings Certificates Ordinance, 1944 (Ordinance No. XLII of 1944) -/

def nscTransferText : StatutoryText :=
  { act := "Post Office National Savings Certificates Ordinance, 1944 (XLII of 1944)"
    citation := "Sections 2(c), 3"
    pdfFile := nscPdf
    pdfPage := 3
    verbatim := "means a transfer inter vivos and does not include a transfer by operation of law. | no transfer, whether made before or after the commencement of this Ordinance or, as the case may be, before or after the making of a direction in pursuance of clause (b) of sub-section (2) of section I, of a savings certificate shall be valid without the previous consent in writing of an officer of the Post Office authorised by general or special order of the Federal Government in that behalf." }

/-- ss. 2(c) and 3: an *inter vivos* transfer of a savings certificate is invalid without the
previous written consent of an authorised officer of the Post Office — whether made before or
after the commencement of the Ordinance. Transfers by operation of law are not "transfers". -/
def nscTransferInvalidUnderSection3 (interVivos previousWrittenConsent : Bool) : Prop :=
  interVivos = true ∧ previousWrittenConsent = false

/-- Consent validates an inter vivos transfer, and devolution by operation of law never needs it. -/
theorem nsc_transfer_restriction_scope (consent : Bool) :
    nscTransferInvalidUnderSection3 true false ∧ ¬ nscTransferInvalidUnderSection3 true true ∧
      ¬ nscTransferInvalidUnderSection3 false consent :=
  ⟨⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.1⟩

def nscDeathText : StatutoryText :=
  { act := "Post Office National Savings Certificates Ordinance, 1944 (XLII of 1944)"
    citation := "Section 4(1)"
    pdfFile := nscPdf
    pdfPage := 3
    verbatim := "If a person dies and is at the time of his death the holder of a savings certificate, payment of the sum for the time being due thereon may be made in the manner provided in the Government Savings Banks Act, 1873 (V of 1873), for the payment of deposits belonging to the estates of deceased person, and the provisions of sections 4 to 9 of the said Act shall apply accordingly as if the holder of the savings certificate were a depositor in a Government Savings Bank and the sum for the time being due on the certificate were a deposit in such a Bank | Provided that in such application section 8 of the said Act shall be construed as if the reference therein to three thousand rupees were a reference to the amount of the maximum holding of savings certificates prescribed in the rules made or deemed to have been made under this Ordinance applicable to the particular savings certificate" }

/-- s. 4(1): on the holder's death the sum due on a savings certificate is paid as a deposit in a
Government Savings Bank would be, ss. 4 to 9 of the 1873 Act applying. The Ordinance itself states
no rupee ceiling and no clock: both come from s. 4(5) of the 1873 Act. -/
def nscSummaryPaymentAvailable (unnominatedSumDueRupees monthsSinceDeath : Nat)
    (representationProducedWithinThreeMonths : Bool) : Prop :=
  gsbSummaryPaymentAvailable unnominatedSumDueRupees monthsSinceDeath
    representationProducedWithinThreeMonths

/-- s. 4(1), first proviso: in s. 8 of the 1873 Act the reference to three thousand rupees is read
as the maximum holding prescribed by the rules for the particular class of certificate. -/
def nscCourtFeeBaseRupees (estateValueRupees sumDueRupees maximumHoldingRupees : Nat)
    (certificateExhibited : Bool) : Nat :=
  if sumDueRupees ≤ maximumHoldingRupees ∧ certificateExhibited = true then
    estateValueRupees - sumDueRupees
  else estateValueRupees

/-- The borrowed limits: Rs. 25,000 after three months, exactly as for a savings-bank deposit. -/
theorem nsc_summary_payment_borrows_savings_bank_limits :
    nscSummaryPaymentAvailable 25000 3 false ∧ ¬ nscSummaryPaymentAvailable 25001 3 false ∧
      ¬ nscSummaryPaymentAvailable 25000 2 false :=
  ⟨⟨by decide, by decide, by decide, rfl⟩, fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.2.1 (by decide)⟩

/-- The savings-bank ceiling and the Public Debt Act ceiling for Post Office Savings Certificates
are the same Rs. 25,000, but the two summary routes run on different clocks (three and six
months). -/
theorem nsc_two_summary_routes_same_ceiling_different_clocks :
    gsbSummaryCeilingRupees = pdaSummaryCeilingRupees PdaSecurityClass.postOfficeSavingsCertificate ∧
      nscSummaryPaymentAvailable 25000 3 false ∧
      ¬ pdaSummaryVestingAvailable PdaSecurityClass.postOfficeSavingsCertificate 25000 3 false
        false :=
  ⟨by decide, ⟨by decide, by decide, by decide, rfl⟩, fun h => absurd h.2.1 (by decide)⟩

/-- With a maximum holding of Rs. 50,000 prescribed by the rules, a Rs. 40,000 certificate is
excluded from the court-fee base although it is far above the Rs. 3,000 of the 1873 Act. -/
theorem nsc_court_fee_exclusion_tracks_maximum_holding :
    nscCourtFeeBaseRupees 100000 40000 50000 true = 60000 ∧
      gsbCourtFeeBaseRupees 100000 40000 true = 100000 :=
  ⟨by decide, by decide⟩

def nscMinorText : StatutoryText :=
  { act := "Post Office National Savings Certificates Ordinance, 1944 (XLII of 1944)"
    citation := "Section 5(3)"
    pdfFile := nscPdf
    pdfPage := 4
    verbatim := "payment of the sum for the time being due on a savings certificate held by or on behalf of a minor may be made- (a) to him personally, if he himself applied, for the certificate, or (b) for the use of the minor, if the application for the certificate was made by any person other than the minor,__ (i) to any such person, being a parent of the minor or guardian of his property, as may be nominated in that behalf in the form of application, or (ii) if no such nomination has been made, to any guardian of the property of the minor appointed by a competent Court, or where no such guardian has been so appointed, to either parent of the minor, or where neither parent is alive, to any other guardian of the minor" }

/-- To whom the sum due on a minor's savings certificate may be paid (s. 5(3)). -/
inductive NscMinorPayee where
  | minorPersonally
  | nominatedParentOrPropertyGuardian
  | courtAppointedPropertyGuardian
  | eitherParent
  | anyOtherGuardian
  deriving DecidableEq, Repr

/-- s. 5(3): to the minor personally if he himself applied for the certificate; otherwise, for his
use, to the parent or property guardian nominated in the application, or failing a nomination to a
Court-appointed guardian of his property, or failing that to either parent, or where neither
parent is alive to any other guardian. -/
def nscMinorPayee (minorHimselfApplied nominationInApplication courtGuardianOfPropertyAppointed
    eitherParentAlive : Bool) : NscMinorPayee :=
  match minorHimselfApplied, nominationInApplication, courtGuardianOfPropertyAppointed,
    eitherParentAlive with
  | true, _, _, _ => NscMinorPayee.minorPersonally
  | false, true, _, _ => NscMinorPayee.nominatedParentOrPropertyGuardian
  | false, false, true, _ => NscMinorPayee.courtAppointedPropertyGuardian
  | false, false, false, true => NscMinorPayee.eitherParent
  | false, false, false, false => NscMinorPayee.anyOtherGuardian

/-- A Court-appointed guardian of the property ranks ahead of living parents when no nomination
was made, but behind a nominated parent or guardian. -/
theorem nsc_minor_payee_priority (parentAlive court : Bool) :
    nscMinorPayee false false true parentAlive = NscMinorPayee.courtAppointedPropertyGuardian ∧
      nscMinorPayee false true court parentAlive =
        NscMinorPayee.nominatedParentOrPropertyGuardian ∧
      nscMinorPayee false false false true = NscMinorPayee.eitherParent ∧
      nscMinorPayee false false false false = NscMinorPayee.anyOtherGuardian :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A minor who applied for the certificate himself is always paid personally. -/
theorem nsc_minor_applicant_paid_personally (n c p : Bool) :
    nscMinorPayee true n c p = NscMinorPayee.minorPersonally :=
  rfl

def nscRulesText : StatutoryText :=
  { act := "Post Office National Savings Certificates Ordinance, 1944 (XLII of 1944)"
    citation := "Section 6(2)"
    pdfFile := nscPdf
    pdfPage := 4
    verbatim := "such rules may provide for the application for, the issue, maximum limits of holding and discharge of, and conditions as to interest or discount relating to, any class of savings certificate, and may also provide__ (a) that where any such maximum limits of holdings are exceeded, no interest shall be payable on the amount of such excess;" }

/-- s. 6(2)(a): the rules may fix maximum limits of holding and provide that no interest is payable
on the amount by which a holding exceeds them. Where a rule so provides, the interest-bearing part
of a holding is capped at the maximum. -/
def nscInterestBearingHoldingRupees (holdingRupees maximumHoldingRupees : Nat)
    (ruleDeniesInterestOnExcess : Bool) : Nat :=
  if ruleDeniesInterestOnExcess = true then min holdingRupees maximumHoldingRupees
  else holdingRupees

/-- Under such a rule the excess earns nothing. -/
theorem nsc_no_interest_on_excess_holding (holding maximum : Nat) :
    nscInterestBearingHoldingRupees holding maximum true ≤ maximum ∧
      nscInterestBearingHoldingRupees holding maximum false = holding :=
  ⟨z_min_le_right holding maximum, rfl⟩

/-! ## 8. Pakistan Coinage Act, 1906 (Act No. III of 1906) -/

def coinDenominationText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 6"
    pdfFile := coinPdf
    pdfPage := 4
    verbatim := "Coins may be coined at the Mint, or at a mint outside Pakistan, for issue under the authority of the Federal Govern-ment, of such denominations nor less then one rupee" }

/-- s. 6 (as amended by Act X of 2013): coins may be coined in such denominations "nor less then
one rupee" (sic) as the Federal Government notifies — no new denomination below one rupee
(denominations in paisa). -/
def coinDenominationPermitted (denominationPaisa : Nat) : Prop :=
  100 ≤ denominationPaisa

def coinLegalTenderText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 13(1)"
    pdfFile := coinPdf
    pdfPage := 4
    verbatim := "The coins issued under the authority of section 6 shall be legal tender in payment or on account for any sum: Provided that the coin has not been defaced and has not lost weight so as to be less than such weight as may be prescribed in its case." }

/-- The physical condition of a coin tendered in payment (weights in milligrams). -/
structure CoinCondition where
  defaced : Bool
  weightMg : Nat
  prescribedMinimumWeightMg : Nat
  deriving Repr

/-- s. 13(1): a coin issued under s. 6 is legal tender "in payment or on account for any sum",
provided it has not been defaced and has not lost weight so as to be less than the weight
prescribed in its case. The sum tendered is a parameter only to show that it plays no part: the
subsection as substituted by Act X of 2013 carries no rupee ceiling for any denomination. -/
def coinLegalTenderForSum (c : CoinCondition) (_sumPaisa : Nat) : Prop :=
  c.defaced = false ∧ c.prescribedMinimumWeightMg ≤ c.weightMg

/-- Unlimited legal tender: whether a s. 6 coin is legal tender never depends on the size of the
sum being paid. -/
theorem coin_legal_tender_unlimited (c : CoinCondition) (sumA sumB : Nat) :
    coinLegalTenderForSum c sumA ↔ coinLegalTenderForSum c sumB :=
  ⟨fun h => h, fun h => h⟩

/-- A defaced coin, or one worn below its prescribed weight, is not legal tender for any sum. -/
theorem coin_defaced_or_light_not_legal_tender (sum weight : Nat) :
    ¬ coinLegalTenderForSum ⟨true, weight, 0⟩ sum ∧ ¬ coinLegalTenderForSum ⟨false, 7999, 8000⟩ sum ∧
      coinLegalTenderForSum ⟨false, 8000, 8000⟩ sum :=
  ⟨fun h => Bool.noConfusion h.1, fun h => absurd h.2 (by decide),
    ⟨rfl, by decide⟩⟩

def coinCommemorativeGoldText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 13(2), proviso (a)(i)-(iii)"
    pdfFile := coinPdf
    pdfPage := 4
    verbatim := "All the gold or silver coins issued under the Act on or after the 1st day of January, 1976, shall continue as before to be legal tender in payment or on account for any sum: Provided that the coin has not been defaced and has not lost more than one-fortieth of weight as specified below:- (a) in case of gold,- (i) 33.437 grams in the case of three thousand rupee coin issued in 1976 to commemorate the conservation of Astor Markhor; (ii) 9 grams in the case of one thousand rupee coin issued in 1977 to commemorate the Islamic Summit Conference; (iii) 4.5 grams in the case of five hundred rupee coin issued in 1976 to celebrate the 100th birth anniversary of Quaid e Azam Muhammad Ali Jinnah; and" }

def coinCommemorativeSilverText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 13(2), proviso (a)(iv), (b)(i)-(v)"
    pdfFile := coinPdf
    pdfPage := 5
    verbatim := "(iv) 3.64 grams in the case of five hundred rupee coin issued in 1977 to celebrate the 100th birth anniversary of Allama Iqbal; and (b) in case of silver, | (i) 28.28 grams in case of one hundred rupee coin issued in 1976 to commemorate conservation of Western Trogopan; (ii) 20.44 grams in the case of one hundred rupee coin issued in 1976 to celebrate the 100th birth anniversary of Quaid e Azam Muhammad Ali Jinnah; (iii) 20.44 grams in the case of one hundred rupee coin issued in 1977 to commemorate the Islamic Summit Conference; (iv) 20.40 grams in the case of one hundred rupee coin issued in 1977 to celebrate the 100th birth anniversary of Allama Iqbal; and (v) 35 grams in the case of one hundred fifty rupee coin issued in 1976 to commemorate the conservation of Gharial Crocodile." }

/-- The nine gold and silver commemorative coins listed in the proviso to s. 13(2). -/
inductive CommemorativeCoin where
  | goldAstorMarkhor1976
  | goldIslamicSummit1977
  | goldQuaidCentenary1976
  | goldIqbalCentenary1977
  | silverWesternTragopan1976
  | silverQuaidCentenary1976
  | silverIslamicSummit1977
  | silverIqbalCentenary1977
  | silverGharialCrocodile1976
  deriving DecidableEq, Repr

/-- Face value in rupees, as named in s. 13(2). -/
def commemorativeFaceValueRupees : CommemorativeCoin → Nat
  | CommemorativeCoin.goldAstorMarkhor1976 => 3000
  | CommemorativeCoin.goldIslamicSummit1977 => 1000
  | CommemorativeCoin.goldQuaidCentenary1976 => 500
  | CommemorativeCoin.goldIqbalCentenary1977 => 500
  | CommemorativeCoin.silverWesternTragopan1976 => 100
  | CommemorativeCoin.silverQuaidCentenary1976 => 100
  | CommemorativeCoin.silverIslamicSummit1977 => 100
  | CommemorativeCoin.silverIqbalCentenary1977 => 100
  | CommemorativeCoin.silverGharialCrocodile1976 => 150

/-- Specified weight in milligrams (33.437 g, 9 g, 4.5 g, 3.64 g; 28.28 g, 20.44 g, 20.44 g,
20.40 g, 35 g). -/
def commemorativeSpecifiedWeightMg : CommemorativeCoin → Nat
  | CommemorativeCoin.goldAstorMarkhor1976 => 33437
  | CommemorativeCoin.goldIslamicSummit1977 => 9000
  | CommemorativeCoin.goldQuaidCentenary1976 => 4500
  | CommemorativeCoin.goldIqbalCentenary1977 => 3640
  | CommemorativeCoin.silverWesternTragopan1976 => 28280
  | CommemorativeCoin.silverQuaidCentenary1976 => 20440
  | CommemorativeCoin.silverIslamicSummit1977 => 20440
  | CommemorativeCoin.silverIqbalCentenary1977 => 20400
  | CommemorativeCoin.silverGharialCrocodile1976 => 35000

/-- s. 13(2): a listed commemorative coin remains legal tender for any sum provided it has not
been defaced and has not lost more than one-fortieth of its specified weight. -/
def commemorativeLegalTender (coin : CommemorativeCoin) (defaced : Bool) (currentWeightMg : Nat) :
    Prop :=
  defaced = false ∧
    40 * (commemorativeSpecifiedWeightMg coin - currentWeightMg) ≤
      commemorativeSpecifiedWeightMg coin

/-- An undefaced coin at or above its specified weight is always legal tender. -/
theorem commemorative_full_weight_is_legal_tender (coin : CommemorativeCoin) (weight : Nat)
    (h : commemorativeSpecifiedWeightMg coin ≤ weight) :
    commemorativeLegalTender coin false weight := by
  refine ⟨rfl, ?_⟩
  rw [z_sub_eq_zero_of_le h, Nat.mul_zero]
  exact Nat.zero_le _

/-- The one-fortieth tolerance in milligrams: the 9 g gold coin may lose 225 mg but not 226 mg;
the 33.437 g gold coin 835 mg but not 836 mg; the 35 g silver coin 875 mg but not 876 mg. -/
theorem commemorative_one_fortieth_tolerance :
    commemorativeLegalTender CommemorativeCoin.goldIslamicSummit1977 false 8775 ∧
      ¬ commemorativeLegalTender CommemorativeCoin.goldIslamicSummit1977 false 8774 ∧
      commemorativeLegalTender CommemorativeCoin.goldAstorMarkhor1976 false 32602 ∧
      ¬ commemorativeLegalTender CommemorativeCoin.goldAstorMarkhor1976 false 32601 ∧
      commemorativeLegalTender CommemorativeCoin.silverGharialCrocodile1976 false 34125 ∧
      ¬ commemorativeLegalTender CommemorativeCoin.silverGharialCrocodile1976 false 34124 :=
  ⟨⟨rfl, by decide⟩, fun h => absurd h.2 (by decide), ⟨rfl, by decide⟩,
    fun h => absurd h.2 (by decide), ⟨rfl, by decide⟩, fun h => absurd h.2 (by decide)⟩

/-- Defacement disqualifies a commemorative coin whatever its weight. -/
theorem commemorative_defaced_never_legal_tender (coin : CommemorativeCoin) (weight : Nat) :
    ¬ commemorativeLegalTender coin true weight :=
  fun h => Bool.noConfusion h.1

/-- Every listed commemorative denomination is at least one hundred rupees, and the two Rs. 500
gold coins differ in weight (4.5 g and 3.64 g). -/
theorem commemorative_denominations (coin : CommemorativeCoin) :
    100 ≤ commemorativeFaceValueRupees coin ∧
      commemorativeSpecifiedWeightMg CommemorativeCoin.goldQuaidCentenary1976 ≠
        commemorativeSpecifiedWeightMg CommemorativeCoin.goldIqbalCentenary1977 := by
  refine ⟨?_, by decide⟩
  cases coin <;> decide

def coinCallInText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 15A"
    pdfFile := coinPdf
    pdfPage := 5
    verbatim := "Notwithstanding anything contained in section 13, the Federal Government may, by | call in, with effect from such date as may be specified in the notification, any coin, of whatever date or denomination | and on and from the date so specified such coin shall cease to be a legal tender save to such extent as may be specified in the notification" }

/-- s. 15A: from the date specified in a calling-in notification a coin ceases to be legal tender,
save to such extent as the notification specifies. `calledInFrom = none`: not called in. -/
def coinLegalTenderAfterCallIn (calledInFrom : Option Nat) (savedByNotification : Bool)
    (day : Nat) : Prop :=
  match calledInFrom with
  | none => True
  | some effectiveDay => day < effectiveDay ∨ savedByNotification = true

/-- On and from the specified date an unsaved coin is no longer legal tender. -/
theorem coin_call_in_effective_from_specified_date (d : Nat) :
    ¬ coinLegalTenderAfterCallIn (some d) false d ∧ coinLegalTenderAfterCallIn (some (d + 1)) false d ∧
      coinLegalTenderAfterCallIn (some d) true d :=
  ⟨fun h => h.elim (fun h1 => Nat.lt_irrefl d h1) (fun h2 => Bool.noConfusion h2),
    Or.inl (Nat.lt_succ_self d), Or.inr rfl⟩

def coinDecimalText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 15AA"
    pdfFile := coinPdf
    pdfPage := 5
    verbatim := "State Bank of Pakistan shall exchange coins of paisa 1, 2, 5,10,25 and 50, already issued by the Federal Government, till such date as notified by the State Bank of Pakistan; thereafter, these coins shall cease to be legal tender." }

/-- s. 15AA: the sub-rupee decimal denominations (in paisa) which the State Bank exchanges until a
notified date. -/
def coinDecimalPaisaDenominations : List Nat := [1, 2, 5, 10, 25, 50]

/-- s. 15AA: a paisa coin of a listed denomination remains exchangeable (and legal tender) up to
and including the date notified by the State Bank; "thereafter" it ceases to be legal tender.
`notifiedLastDay = none`: no date notified yet. -/
def coinPaisaStillLegalTender (notifiedLastDay : Option Nat) (day : Nat) : Prop :=
  match notifiedLastDay with
  | none => True
  | some lastDay => day ≤ lastDay

/-- The notified date itself is still good; the day after is not. -/
theorem coin_paisa_demonetised_after_notified_date (d : Nat) :
    coinPaisaStillLegalTender (some d) d ∧ ¬ coinPaisaStillLegalTender (some d) (d + 1) :=
  ⟨Nat.le_refl d, Nat.not_succ_le_self d⟩

/-- None of the six paisa denominations of s. 15AA could be coined afresh under s. 6 as amended:
each is below the one-rupee floor, while a one-rupee coin is permitted. -/
theorem coin_paisa_denominations_below_section6_floor :
    coinDecimalPaisaDenominations.length = 6 ∧ ¬ coinDenominationPermitted 1 ∧
      ¬ coinDenominationPermitted 2 ∧ ¬ coinDenominationPermitted 5 ∧
      ¬ coinDenominationPermitted 10 ∧ ¬ coinDenominationPermitted 25 ∧
      ¬ coinDenominationPermitted 50 ∧ coinDenominationPermitted 100 :=
  ⟨by decide, by show ¬ (100 ≤ 1); decide, by show ¬ (100 ≤ 2); decide,
    by show ¬ (100 ≤ 5); decide, by show ¬ (100 ≤ 10); decide, by show ¬ (100 ≤ 25); decide,
    by show ¬ (100 ≤ 50); decide, Nat.le_refl 100⟩

def coinWearFloorText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 21(2)(c)"
    pdfFile := coinPdf
    pdfPage := 7
    verbatim := "determine the percentage of diminution in weight below standard weight not being less than two per cent in the case of silver coins or five per cent. in the case of pure nickel coins, which shall be the limit of reasonable wear." }

/-- Metals for which s. 21(2)(c) fixes a floor on the prescribed limit of reasonable wear. -/
inductive CoinMetal where
  | silver
  | pureNickel
  | other
  deriving DecidableEq, Repr

/-- s. 21(2)(c): the rule-prescribed limit of reasonable wear may not be less than two per cent for
silver coins or five per cent for pure nickel coins. -/
def coinWearLimitRuleValid (metal : CoinMetal) (wearLimitPercent : Nat) : Prop :=
  match metal with
  | CoinMetal.silver => 2 ≤ wearLimitPercent
  | CoinMetal.pureNickel => 5 ≤ wearLimitPercent
  | CoinMetal.other => True

/-- A one per cent limit is invalid for silver, and a four per cent limit invalid for pure nickel. -/
theorem coin_wear_limit_floors :
    coinWearLimitRuleValid CoinMetal.silver 2 ∧ ¬ coinWearLimitRuleValid CoinMetal.silver 1 ∧
      coinWearLimitRuleValid CoinMetal.pureNickel 5 ∧
      ¬ coinWearLimitRuleValid CoinMetal.pureNickel 4 :=
  ⟨Nat.le_refl 2, by show ¬ (2 ≤ 1); decide, Nat.le_refl 5, by show ¬ (5 ≤ 4); decide⟩

def coinCutText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Sections 16-18"
    pdfFile := coinPdf
    pdfPage := 6
    verbatim := "(a) has been diminished in weight so as to be more than such percentage below standard weight as may be prescribed as the limit of reasonable wear, or (b) has been defaced, he shall, by himself or another, cut or break the coin. | (a) if the coin has been diminished in weight so as to be more than such percentage below standard weight as may be prescribed as the limit of reasonable wear, but not more than such further percentage as may be prescribed in this behalf, he shall either return the pieces to the person tendering the coin, or, if such person so requests, shall receive and pay for the coin at such rates as may be prescribed in this behalf; and (b) if the coin has been diminished in weight so as to be more than such further percentage below standard weight so prescribed as aforesaid, he shall return the pieces to the person tendering the coin, who shall bear the loss caused by such cutting or breaking. | (a) if such person has reason to believe that the coin has been fraudulently defaced, he shall return the pieces to the person tendering the coin, who shall bear the loss caused by such cutting or breaking; (b) if such person has not reason to believe that the coin has been fraudulently defaced, he shall receive and pay for the coin at its nominal value. Explanation.-For the purposes of this section a coin which there is reason to believe has been defaced by sweating shall be deemed to have been fraudulently defaced." }

def coinBothGroundsText : StatutoryText :=
  { act := "Pakistan Coinage Act, 1906 (III of 1906)"
    citation := "Section 19"
    pdfFile := coinPdf
    pdfPage := 7
    verbatim := "(a) if he has reason to believe that the coin has been fraudulently defaced, under clause (a) of section 18, and (b) in other cases, under section 17." }

/-- A silver coin tendered to a person authorised under s. 16. `wearLimitPercent` is the
prescribed limit of reasonable wear and `furtherPercent` the further percentage of s. 17(a), both
measured below standard weight. -/
structure SilverCoinTender where
  standardWeightMg : Nat
  currentWeightMg : Nat
  wearLimitPercent : Nat
  furtherPercent : Nat
  defaced : Bool
  fraudulentlyDefaced : Bool
  deriving Repr

/-- The coin is diminished by *more than* `percent` per cent below standard weight. -/
def coinDiminishedBeyond (percent : Nat) (t : SilverCoinTender) : Prop :=
  percent * t.standardWeightMg < 100 * (t.standardWeightMg - t.currentWeightMg)

instance (percent : Nat) (t : SilverCoinTender) : Decidable (coinDiminishedBeyond percent t) :=
  inferInstanceAs
    (Decidable (percent * t.standardWeightMg < 100 * (t.standardWeightMg - t.currentWeightMg)))

/-- What the authorised person must do with the coin (ss. 16–19). -/
inductive CoinCutOutcome where
  | notCut
  | cutAndReturnedOrPaidAtPrescribedRate
  | cutAndReturnedTendererBearsLoss
  | cutAndPaidNominalValue
  deriving DecidableEq, Repr

/-- s. 17: the fate of a coin cut for diminution — within the further percentage the pieces are
returned or, at the tenderer's request, the coin is received and paid for at the prescribed rate;
beyond it the pieces are returned and the tenderer bears the loss. -/
def coinSection17Outcome (t : SilverCoinTender) : CoinCutOutcome :=
  if coinDiminishedBeyond t.furtherPercent t then CoinCutOutcome.cutAndReturnedTendererBearsLoss
  else CoinCutOutcome.cutAndReturnedOrPaidAtPrescribedRate

/-- ss. 16–19 combined. A coin is cut only if diminished beyond the limit of reasonable wear or
defaced (s. 16). Under ss. 16–19, a fraudulently defaced coin is always returned at the tenderer's
loss (ss. 18(a), 19(a)) — note that separately under s. 20, a person authorised under that section
who cuts a fraudulently defaced silver coin has discretion either to return the pieces at the
tenderer's loss or to receive and pay for the coin according to the value of the silver bullion
contained in it. Under ss. 16–19, a coin both defaced (not fraudulently) and diminished follows
s. 17 (s. 19(b)); a coin merely defaced without fraud is paid for at nominal value (s. 18(b)). -/
def coinCutOutcome (t : SilverCoinTender) : CoinCutOutcome :=
  if t.defaced = true then
    (if t.fraudulentlyDefaced = true then CoinCutOutcome.cutAndReturnedTendererBearsLoss
      else if coinDiminishedBeyond t.wearLimitPercent t then coinSection17Outcome t
      else CoinCutOutcome.cutAndPaidNominalValue)
  else if coinDiminishedBeyond t.wearLimitPercent t then coinSection17Outcome t
  else CoinCutOutcome.notCut

/-- Under the ss. 16–19 procedure (`coinCutOutcome`), fraudulent defacement always throws the loss
on the tenderer, whatever the coin's weight (contrast s. 20, which gives a person authorised under
s. 20 discretion, in the case of a silver coin, to pay the value of the silver bullion contained in
it instead of returning the pieces at the tenderer's loss). -/
theorem coin_fraudulent_defacement_tenderer_bears_loss (t : SilverCoinTender)
    (hd : t.defaced = true) (hf : t.fraudulentlyDefaced = true) :
    coinCutOutcome t = CoinCutOutcome.cutAndReturnedTendererBearsLoss := by
  unfold coinCutOutcome
  rw [if_pos hd, if_pos hf]

/-- A coin neither defaced nor worn beyond the limit of reasonable wear is not cut at all. -/
theorem coin_within_wear_limit_not_cut (t : SilverCoinTender) (hd : t.defaced = false)
    (hw : ¬ coinDiminishedBeyond t.wearLimitPercent t) :
    coinCutOutcome t = CoinCutOutcome.notCut := by
  unfold coinCutOutcome
  rw [if_neg (fun h => z_bool_absurd h hd), if_neg hw]

/-- Worked ladder for a 10,000 mg silver coin with a 2% wear limit and a 5% further percentage:
worn exactly 2% — not cut; worn 3% — cut and returned or paid at the prescribed rate; worn 6% —
cut at the tenderer's loss; innocently defaced at full weight — paid at nominal value; innocently
defaced and worn 3% — dealt with under s. 17. -/
theorem coin_cut_ladder :
    coinCutOutcome ⟨10000, 9800, 2, 5, false, false⟩ = CoinCutOutcome.notCut ∧
      coinCutOutcome ⟨10000, 9700, 2, 5, false, false⟩ =
        CoinCutOutcome.cutAndReturnedOrPaidAtPrescribedRate ∧
      coinCutOutcome ⟨10000, 9400, 2, 5, false, false⟩ =
        CoinCutOutcome.cutAndReturnedTendererBearsLoss ∧
      coinCutOutcome ⟨10000, 10000, 2, 5, true, false⟩ = CoinCutOutcome.cutAndPaidNominalValue ∧
      coinCutOutcome ⟨10000, 9700, 2, 5, true, false⟩ =
        CoinCutOutcome.cutAndReturnedOrPaidAtPrescribedRate :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 9. Foreign Private Investment (Promotion and Protection) Act, 1976 (Act No. XLII of 1976) -/

def fpiApplicationText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 1(3)"
    pdfFile := fpiPdf
    pdfPage := 2
    verbatim := "It shall apply to all industrial undertakings in Pakistan having foreign private investment established with the approval of the Federal Government after the first day of September, 1954" }

/-- s. 1(3): the Act applies to industrial undertakings having foreign private investment
established with the approval of the Federal Government *after* the first day of September, 1954
(dates as `yyyymmdd` numbers). -/
def fpiActApplies (hasForeignPrivateInvestment approvedByFederalGovernment : Bool)
    (establishedYyyymmdd : Nat) : Prop :=
  hasForeignPrivateInvestment = true ∧ approvedByFederalGovernment = true ∧
    19540901 < establishedYyyymmdd

/-- An undertaking established on 1 September 1954 itself is outside the Act; one established the
next day is inside. -/
theorem fpi_application_cutoff :
    ¬ fpiActApplies true true 19540901 ∧ fpiActApplies true true 19540902 ∧
      ¬ fpiActApplies true false 19760604 :=
  ⟨fun h => absurd h.2.2 (by decide), ⟨rfl, rfl, by decide⟩, fun h => Bool.noConfusion h.2.1⟩

def fpiDefinitionText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 2(1)(b)-(c)"
    pdfFile := fpiPdf
    pdfPage := 2
    verbatim := "means investment in foreign capital by a person who is not a citizen of Pakistan or who, being a citizen of Pakistan, is also the citizen of any other country or by a company incorporated outside Pakistan, but does not include investment by a foreign Government or agency of foreign Government; | but, for the purpose of investment by a person who, being a citizen of Pakistan, is also the citizen of any other country, does not include an undertaking or establishment engaged in providing banking or insurance services" }

/-- Kinds of investor distinguished by s. 2(1)(b). -/
inductive FpiInvestor where
  | foreignNational
  | pakistaniWithSecondCitizenship
  | companyIncorporatedOutsidePakistan
  | foreignGovernmentOrItsAgency
  | pakistaniCitizenOnly
  deriving DecidableEq, Repr

/-- s. 2(1)(b): investment by a non-citizen, by a Pakistani who is also a citizen of another
country (inserted by Act IV of 1993) or by a company incorporated outside Pakistan is "foreign
private investment"; investment by a foreign Government or its agency is not. -/
def fpiIsForeignPrivateInvestor : FpiInvestor → Bool
  | FpiInvestor.foreignNational => true
  | FpiInvestor.pakistaniWithSecondCitizenship => true
  | FpiInvestor.companyIncorporatedOutsidePakistan => true
  | FpiInvestor.foreignGovernmentOrItsAgency => false
  | FpiInvestor.pakistaniCitizenOnly => false

/-- s. 2(1)(b)–(c): assuming the undertaking otherwise falls within s. 2(1)(c) — in particular,
for any services undertaking (including banking or insurance), that those services have been
specified in this behalf by the Federal Government under s. 2(1)(c) — for a dual national,
"industrial undertaking" still excludes an undertaking or establishment engaged in providing
banking or insurance services. -/
def fpiUndertakingQualifies (investor : FpiInvestor) (bankingOrInsuranceServices : Bool) : Bool :=
  match investor, bankingOrInsuranceServices with
  | FpiInvestor.pakistaniWithSecondCitizenship, true => false
  | i, _ => fpiIsForeignPrivateInvestor i

/-- Banking and insurance are closed to dual nationals even if specified, whereas they are open to
other foreign private investors provided the Federal Government has specified those services as an
"industrial undertaking" under s. 2(1)(c); sovereign investors are outside the Act altogether. -/
theorem fpi_dual_national_banking_exclusion (sector : Bool) :
    fpiUndertakingQualifies FpiInvestor.pakistaniWithSecondCitizenship true = false ∧
      fpiUndertakingQualifies FpiInvestor.pakistaniWithSecondCitizenship false = true ∧
      fpiUndertakingQualifies FpiInvestor.foreignNational true = true ∧
      fpiUndertakingQualifies FpiInvestor.foreignGovernmentOrItsAgency sector = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases sector <;> rfl

def fpiDepositText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 4"
    pdfFile := fpiPdf
    pdfPage := 3
    verbatim := "When the foreign private investment is by a person who, being a citizen of Pakistan, is also the citizen of any other country, he shall deposit the entire amount of repatriable foreign investment in a foreign exchange account in Pakistan for its subsequent use for the purchase of machinery and other fixed assets of the undertaking" }

/-- s. 4: a dual national must deposit the *entire* amount of repatriable foreign investment in a
foreign exchange account in Pakistan. -/
def fpiDualNationalDepositSufficient (repatriableInvestment depositedInForeignExchangeAccount : Nat) :
    Prop :=
  repatriableInvestment ≤ depositedInForeignExchangeAccount

/-- "Entire" means entire: depositing all but one unit of the repatriable investment falls short. -/
theorem fpi_dual_national_deposit_entire_amount (repatriable : Nat) :
    fpiDualNationalDepositSufficient repatriable repatriable ∧
      ¬ fpiDualNationalDepositSufficient (repatriable + 1) repatriable :=
  ⟨Nat.le_refl repatriable, Nat.not_succ_le_self repatriable⟩

def fpiExpropriationText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 5(2)"
    pdfFile := fpiPdf
    pdfPage := 3
    verbatim := "Foreign capital or foreign private investment in an industrial undertaking shall not be acquired except under due process of law which provides for adequate compensation therefor to be settled in the currency of the country of origin of the capital or investment and specifies the principles on and the manner in which compensation is to be determined and given." }

/-- The features of an acquiring law that s. 5(2) demands. -/
structure FpiAcquisitionLaw where
  dueProcessOfLaw : Bool
  providesAdequateCompensation : Bool
  compensationInCurrencyOfCountryOfOrigin : Bool
  specifiesPrinciplesAndMannerOfCompensation : Bool
  deriving Repr

/-- s. 5(2): foreign capital or foreign private investment may be acquired only under due process
of law which provides for adequate compensation, settled in the currency of the country of origin,
and specifies the principles on and the manner in which compensation is determined and given. -/
def fpiAcquisitionLawful (l : FpiAcquisitionLaw) : Prop :=
  l.dueProcessOfLaw = true ∧ l.providesAdequateCompensation = true ∧
    l.compensationInCurrencyOfCountryOfOrigin = true ∧
    l.specifiesPrinciplesAndMannerOfCompensation = true

/-- Adequate compensation in rupees does not satisfy s. 5(2): the currency of the country of origin
is a separate requirement. -/
theorem fpi_compensation_must_be_in_currency_of_origin (l : FpiAcquisitionLaw)
    (h : l.compensationInCurrencyOfCountryOfOrigin = false) : ¬ fpiAcquisitionLawful l :=
  fun hl => z_bool_absurd hl.2.2.1 h

/-- Without due process no acquisition is lawful, whatever compensation is offered. -/
theorem fpi_no_acquisition_without_due_process (l : FpiAcquisitionLaw)
    (h : l.dueProcessOfLaw = false) : ¬ fpiAcquisitionLawful l :=
  fun hl => z_bool_absurd hl.1 h

def fpiRepatriationText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 6(a)"
    pdfFile := fpiPdf
    pdfPage := 4
    verbatim := "(a) a foreign investor in an industrial undertaking established after the 1st day of September, 1954, and approved by the Federal Government, may at any time repatriate in the currency of the country from which the investment originated- (i) foreign private investment to the extent of original investment; (ii) profits earned on such investment; and (iii) any additional amount resulting from the reinvested profits or appreciation of capital investment;" }

/-- s. 6(a): subject to the Foreign Exchange Regulation Act, 1947, a foreign investor may "at any
time" repatriate, in the currency of the country of origin, the original investment, the profits
earned on it and any additional amount resulting from reinvested profits or capital appreciation.
The Act sets no percentage cap and no minimum holding period. -/
def fpiRepatriableAmount (originalInvestment profitsEarned reinvestedProfitsOrAppreciation : Nat) :
    Nat :=
  originalInvestment + profitsEarned + reinvestedProfitsOrAppreciation

/-- The whole of the original investment is always repatriable, and every unit of profit or
appreciation adds to the repatriable amount one for one. -/
theorem fpi_repatriation_uncapped (original profits appreciation extra : Nat) :
    original ≤ fpiRepatriableAmount original profits appreciation ∧
      fpiRepatriableAmount original (profits + extra) appreciation =
        fpiRepatriableAmount original profits appreciation + extra := by
  refine ⟨Nat.le_trans (Nat.le_add_right original profits) (Nat.le_add_right _ appreciation), ?_⟩
  show original + (profits + extra) + appreciation = original + profits + appreciation + extra
  rw [← Nat.add_assoc original profits extra, Nat.add_assoc (original + profits) extra appreciation,
    Nat.add_comm extra appreciation, ← Nat.add_assoc (original + profits) appreciation extra]

def fpiTaxParityText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 8(2)"
    pdfFile := fpiPdf
    pdfPage := 4
    verbatim := "Foreign private investment shall not be subject to other or more burdensome taxes on income than those applicable to investment made in similar circumstances by citizens of Pakistan." }

/-- s. 8(2): foreign private investment may not bear "other or more burdensome" taxes on income
than investment made in similar circumstances by citizens of Pakistan. -/
def fpiTaxParityRespected (taxOnForeignInvestment taxOnComparableCitizenInvestment : Nat) : Prop :=
  taxOnForeignInvestment ≤ taxOnComparableCitizenInvestment

/-- Parity is a ceiling, not an equality: a lower tax on the foreign investor (for instance under
a s. 8(1) concession) is consistent with s. 8(2); a higher one is not. -/
theorem fpi_tax_parity_is_a_ceiling :
    fpiTaxParityRespected 30 35 ∧ fpiTaxParityRespected 35 35 ∧ ¬ fpiTaxParityRespected 36 35 :=
  ⟨by show 30 ≤ 35; decide, Nat.le_refl 35, by show ¬ (36 ≤ 35); decide⟩

def fpiRemovalDifficultyText : StatutoryText :=
  { act := "Foreign Private Investment (Promotion and Protection) Act, 1976 (XLII of 1976)"
    citation := "Section 10 proviso"
    pdfFile := fpiPdf
    pdfPage := 4
    verbatim := "Provided that no such power shall be exercised after the expiry of one year from the commencement of this Act." }

/-- s. 10, proviso: the removal-of-difficulties power may not be exercised after the expiry of one
year from the commencement of the Act. Modeled on coarse whole-month counts
(`monthsSinceCommencement` = completed months elapsed since commencement, abstracting away
intra-month days): `≤ 12` covers up to the 12-completed-month (one-year) boundary, while any
larger completed-month count is past expiry. -/
def fpiRemovalOfDifficultiesOrderInTime (monthsSinceCommencement : Nat) : Prop :=
  monthsSinceCommencement ≤ 12

/-- Under the completed-months convention, the power still holds at 12 completed months (the
one-year boundary) and has lapsed at 13 completed months. -/
theorem fpi_removal_of_difficulties_sunset :
    fpiRemovalOfDifficultiesOrderInTime 12 ∧ ¬ fpiRemovalOfDifficultiesOrderInTime 13 :=
  ⟨Nat.le_refl 12, by show ¬ (13 ≤ 12); decide⟩

/-! ## 10. Diplomatic and Consular Privileges Act, 1972 (Act No. IX of 1972)

Only the Articles of the two Vienna Conventions that are *set out in the Schedules* have the force
of law under s. 2(1), and they operate "subject to the other provisions of this Act" — notably
s. 3, which empowers the Federal Government by notification in the official Gazette to withdraw
privileges and immunities from a State's mission, consular posts, or connected persons on
reciprocity grounds where Pakistan's mission or consular post receives lesser treatment in that
State. "Immune" below therefore means immune under the baseline scheduled text itself (absent a
s. 3 reciprocity withdrawal notification or a sending-State waiver); where the Schedule says that a
person enjoys privileges "only to the extent admitted by the receiving State", the model returns
`false` (nothing is conferred by the Schedule alone). -/

def dcpForceOfLawText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Section 2(1)"
    pdfFile := dcpPdf
    pdfPage := 2
    verbatim := "the provisions of the Vienna Convention on Diplomatic Relations, 1961, set out in the First Schedule and Vienna Convention on Consular Relations, 1963, set out in the Second Schedule shall, subject to the other provisions of this Act, have the force of law in Pakistan." }

/-- s. 3 (sentence continues onto p. 3: "from the mission of that State or, as the case may be, from
all or any of the consular posts of that State, or from such persons connected therewith as it may
deem [f]it"): reciprocity-based withdrawal power of the Federal Government. -/
def dcpReciprocityRestrictionText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Section 3"
    pdfFile := dcpPdf
    pdfPage := 2
    verbatim := "If it appears to the Federal Government that the privileges and immunities, accorded to the mission or a consular post of Pakistan in the territory of any State, or to persons connected with that mission or consular post, are less than those conferred by this Act on the mission or a consular post of that State or on persons connected with that mission or consular post, the Federal Government may, by notification in the official Gazette, withdraw such of the privileges and immunities so conferred" }

/-- The Articles of the Vienna Convention on Diplomatic Relations, 1961 set out in the First
Schedule (pp. 3–9 of the PDF). -/
def vcdrScheduledArticles : List Nat :=
  [1, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]

/-- The Articles of the Vienna Convention on Consular Relations, 1963 set out in the Second
Schedule (pp. 9–21 of the PDF). -/
def vccrScheduledArticles : List Nat :=
  [1, 5, 15, 17, 31, 32, 33, 35, 39, 41, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61,
    62, 66, 67, 70, 71]

/-- Membership test for a scheduled Article number. -/
def articleScheduled : List Nat → Nat → Bool
  | [], _ => false
  | a :: rest, n => Nat.beq a n || articleScheduled rest n

/-- s. 2(1): a Convention provision has the force of law in Pakistan only if it is set out in the
relevant Schedule. -/
def dcpHasForceOfLaw (schedule : List Nat) (article : Nat) : Prop :=
  articleScheduled schedule article = true

/-- The First Schedule enacts eighteen Articles and the Second thirty. -/
theorem dcp_schedule_sizes :
    vcdrScheduledArticles.length = 18 ∧ vccrScheduledArticles.length = 30 :=
  ⟨by decide, by decide⟩

/-- The core diplomatic immunities (Arts. 29, 31, 32, 37) are enacted; Articles 9, 25, 26 and 41 of
the 1961 Convention are not set out in the First Schedule. -/
theorem vcdr_schedule_selection :
    dcpHasForceOfLaw vcdrScheduledArticles 29 ∧ dcpHasForceOfLaw vcdrScheduledArticles 31 ∧
      dcpHasForceOfLaw vcdrScheduledArticles 32 ∧ dcpHasForceOfLaw vcdrScheduledArticles 37 ∧
      ¬ dcpHasForceOfLaw vcdrScheduledArticles 9 ∧ ¬ dcpHasForceOfLaw vcdrScheduledArticles 25 ∧
      ¬ dcpHasForceOfLaw vcdrScheduledArticles 26 ∧ ¬ dcpHasForceOfLaw vcdrScheduledArticles 41 :=
  ⟨rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- The consular immunities (Arts. 41, 43, 44, 45) are enacted; Articles 36, 40, 42 and 63 of the
1963 Convention are not set out in the Second Schedule. -/
theorem vccr_schedule_selection :
    dcpHasForceOfLaw vccrScheduledArticles 41 ∧ dcpHasForceOfLaw vccrScheduledArticles 43 ∧
      dcpHasForceOfLaw vccrScheduledArticles 44 ∧ dcpHasForceOfLaw vccrScheduledArticles 45 ∧
      ¬ dcpHasForceOfLaw vccrScheduledArticles 36 ∧ ¬ dcpHasForceOfLaw vccrScheduledArticles 40 ∧
      ¬ dcpHasForceOfLaw vccrScheduledArticles 42 ∧ ¬ dcpHasForceOfLaw vccrScheduledArticles 63 :=
  ⟨rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

def dcpWaiverDeemingText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Section 2(2)-(3)"
    pdfFile := dcpPdf
    pdfPage := 2
    verbatim := "(2) For the purposes of Article 32 of the Convention set out in the First Schedule, a waiver by the head of the mission of any State or any person for the time being performing his functions shall be deemed to be a waiver by that State. (3) For the purposes of Articles 45 of the Convention set out in the Second Schedule and of that Article as applied by Article 58 of that Convention, a waiver shall be deemed to have been expressed by a State if it has been expressed by the head of the diplomatic mission of that State or by any person for the time being performing his functions or, if there is no such mission, by the head of the consular post concerned." }

/-- Who expressed a waiver of immunity. -/
inductive DcpWaiverSource where
  | headOfDiplomaticMission
  | personPerformingHeadOfMissionFunctions
  | headOfConsularPost
  | anyOtherPerson
  deriving DecidableEq, Repr

/-- s. 2(2): for Article 32 of the First Schedule, a waiver by the head of the mission, or by any
person for the time being performing his functions, is deemed a waiver by the sending State. -/
def dcpDiplomaticWaiverDeemedByState : DcpWaiverSource → Bool
  | DcpWaiverSource.headOfDiplomaticMission => true
  | DcpWaiverSource.personPerformingHeadOfMissionFunctions => true
  | DcpWaiverSource.headOfConsularPost => false
  | DcpWaiverSource.anyOtherPerson => false

/-- s. 2(3): for Article 45 of the Second Schedule, a waiver is deemed expressed by the State if
expressed by the head of its diplomatic mission (or the person performing his functions) or, *if
there is no such mission*, by the head of the consular post concerned. -/
def dcpConsularWaiverDeemedByState (source : DcpWaiverSource) (sendingStateHasDiplomaticMission : Bool) :
    Bool :=
  match source, sendingStateHasDiplomaticMission with
  | DcpWaiverSource.headOfDiplomaticMission, true => true
  | DcpWaiverSource.personPerformingHeadOfMissionFunctions, true => true
  | DcpWaiverSource.headOfConsularPost, false => true
  | _, _ => false

/-- The head of a consular post can waive consular immunity only where his State has no diplomatic
mission in Pakistan, and can never waive diplomatic immunity. -/
theorem dcp_consular_head_waiver_only_without_mission :
    dcpConsularWaiverDeemedByState DcpWaiverSource.headOfConsularPost false = true ∧
      dcpConsularWaiverDeemedByState DcpWaiverSource.headOfConsularPost true = false ∧
      dcpDiplomaticWaiverDeemedByState DcpWaiverSource.headOfConsularPost = false ∧
      dcpConsularWaiverDeemedByState DcpWaiverSource.headOfDiplomaticMission true = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### First Schedule — Vienna Convention on Diplomatic Relations, 1961 -/

def vcdrPremisesText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 22(1), (3)"
    pdfFile := dcpPdf
    pdfPage := 4
    verbatim := "1. The premises of the mission shall be inviolable. The agents of the receiving State may not enter them, except with the consent of the head of the mission. | 3. The premises of the mission, their furnishings and other property thereon and the means of transport of the mission shall be immune from search, requisition, attachment or execution." }

/-- Art. 22(1): agents of the receiving State may not enter the premises of the mission except
with the consent of the head of the mission. The Article contains no emergency exception. -/
def vcdrEntryToMissionPermitted (consentOfHeadOfMission _fireOrOtherDisaster : Bool) : Bool :=
  consentOfHeadOfMission

def vccrPremisesText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 31(2)"
    pdfFile := dcpPdf
    pdfPage := 13
    verbatim := "2. The authorities of the receiving State shall not enter that part of the consular premises which is used exclusively for the purpose of the work of the consular post except with the consent of the head of the consular post or of his designee or of the head of the diplomatic mission of the sending State. The consent of the head of the consular post may, however, be assumed in case of fire or other disaster requiring prompt protective action." }

/-- Second Schedule, Art. 31(2): the authorities may not enter the part of consular premises used
exclusively for the work of the post without consent (of the head of post, his designee or the
head of the diplomatic mission); but that consent may be *assumed* in case of fire or other
disaster requiring prompt protective action. Other parts of the premises are not covered by the
paragraph. -/
def vccrEntryToConsularPremisesPermitted (partUsedExclusivelyForConsularWork consent
    fireOrOtherDisaster : Bool) : Bool :=
  !partUsedExclusivelyForConsularWork || consent || fireOrOtherDisaster

/-- In a fire, the authorities may enter the working part of a consulate on assumed consent, but
not an embassy. -/
theorem dcp_fire_exception_consular_only :
    vccrEntryToConsularPremisesPermitted true false true = true ∧
      vcdrEntryToMissionPermitted false true = false ∧
      vccrEntryToConsularPremisesPermitted true false false = false :=
  ⟨rfl, rfl, rfl⟩

/-- Categories of persons connected with a diplomatic mission (First Schedule, Arts. 1 and 37). -/
inductive MissionCategory where
  | diplomaticAgent
  | familyOfDiplomaticAgent
  | administrativeOrTechnicalStaff
  | familyOfAdministrativeOrTechnicalStaff
  | serviceStaff
  | privateServant
  deriving DecidableEq, Repr

/-- A person connected with a mission, with the two status facts on which Arts. 37 and 38 turn. -/
structure MissionPerson where
  category : MissionCategory
  nationalOfReceivingState : Bool
  permanentlyResidentInReceivingState : Bool
  deriving Repr

/-- The three heads of jurisdiction named in Art. 31(1). -/
inductive Jurisdiction where
  | criminal
  | civil
  | administrative
  deriving DecidableEq, Repr

/-- The three excepted classes of civil and administrative action in Art. 31(1)(a)–(c).
`privateImmovableProperty` means a real action about private immovable property in the receiving
State *not* held on behalf of the sending State for the purposes of the mission. -/
inductive Article31Exception where
  | none
  | privateImmovableProperty
  | privateSuccession
  | privateProfessionalOrCommercialActivity
  deriving DecidableEq, Repr

/-- A proceeding before the courts or authorities of the receiving State. `officialAct` records
that it concerns an act performed in the exercise of the person's functions / in the course of his
duties. -/
structure Proceeding where
  jurisdiction : Jurisdiction
  officialAct : Bool
  exception : Article31Exception
  deriving Repr

def vcdrJurisdictionText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 31(1)"
    pdfFile := dcpPdf
    pdfPage := 5
    verbatim := "1. A diplomatic agent shall enjoy immunity from the criminal jurisdiction of the receiving State. He shall also enjoy immunity from its civil and administrative jurisdiction, except in the case of: (a) a real action relating to private immovable property situated in the territory of the receiving State, unless he holds it on behalf of the sending State for the purposes of the mission; (b) an action relating to succession in which the diplomatic agent is involved as executor, administrator, heir or legatee as a private person and not on behalf of the sending State: (c) an action relating to any professional or commercial activity exercised by the diplomatic agent in the receiving State outside his official functions." }

/-- Art. 31(1): the full immunity of a diplomatic agent — absolute from criminal jurisdiction;
from civil and administrative jurisdiction save in the three excepted classes of action. -/
def vcdrFullImmunity (c : Proceeding) : Bool :=
  match c.jurisdiction with
  | Jurisdiction.criminal => true
  | _ =>
    (match c.exception with
      | Article31Exception.none => true
      | _ => false)

def vcdrStaffText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 37(1)-(3)"
    pdfFile := dcpPdf
    pdfPage := 7
    verbatim := "1. The members of the family of a diplomatic agent forming part of his house-hold shall, if they are not nationals of the receiving State, enjoy the privileges and immunities specified in Articles 29 to 36. 2. Members of the administrative and technical staff of the mission, together with members of their families forming part of their respective households, shall, if they are not nationals of or permanently resident in the receiving State, enjoy the privileges and immunities specified in Articles 29 to 35, except that the immunity from civil and administrative jurisdiction of the receiving State specified in paragraph 1 of Article 31 shall not extend to acts performed outside the course of their duties. They shall also enjoy the privileges specified in Article 36, paragraph 1, in respect of articles imported at the time of first installation. 3. Members of the service staff of the mission who are not nationals of or permanently resident in the receiving State shall enjoy immunity in respect of acts performed in the course of their duties," }

def vcdrPrivateServantText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 37(4)"
    pdfFile := dcpPdf
    pdfPage := 8
    verbatim := "4. Private servants of members of the mission shall, if they are not nationals of or permanently resident in the receiving State, be exempt from dues and taxes on the emoluments they receive by reasons of their employment. | they may enjoy privileges and immunities only to the extent admitted by the receiving State." }

def vcdrNationalsText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 38"
    pdfFile := dcpPdf
    pdfPage := 8
    verbatim := "1. Except in so for as additional privileges and immunities may be granted by the receiving State, a diplomatic agent who is a national of or permanently resident in that State shall enjoy only immunity from jurisdiction, and inviolability, in respect of official acts performed in the exercise of his functions. 2. Other members of the staff of the mission and private servants who are nationals of or permanently resident in the receiving State shall enjoy privileges and immunities only to the extent admitted by the receiving State." }

/-- The jurisdictional-immunity matrix of the First Schedule (Arts. 31, 37 and 38):

* a diplomatic agent has full Art. 31 immunity, unless he is a national of or permanently resident
  in the receiving State, in which case he has immunity only for official acts (Art. 38(1));
* members of his family forming part of his household have the same full immunity if they are not
  *nationals* of the receiving State (Art. 37(1) — permanent residence is not mentioned);
* administrative and technical staff, and their household families, if neither nationals nor
  permanent residents, have full criminal immunity, but civil and administrative immunity only for
  acts performed in the course of their duties (Art. 37(2));
* service staff, if neither nationals nor permanent residents, are immune only in respect of acts
  performed in the course of their duties (Art. 37(3));
* private servants, and locally recruited staff generally, have only what the receiving State
  admits (Arts. 37(4), 38(2)). -/
def vcdrImmuneFromJurisdiction (p : MissionPerson) (c : Proceeding) : Bool :=
  match p.category, p.nationalOfReceivingState, p.permanentlyResidentInReceivingState with
  | MissionCategory.diplomaticAgent, false, false => vcdrFullImmunity c
  | MissionCategory.diplomaticAgent, _, _ => c.officialAct
  | MissionCategory.familyOfDiplomaticAgent, false, _ => vcdrFullImmunity c
  | MissionCategory.familyOfDiplomaticAgent, true, _ => false
  | MissionCategory.administrativeOrTechnicalStaff, false, false =>
    (match c.jurisdiction with
      | Jurisdiction.criminal => true
      | _ => c.officialAct && vcdrFullImmunity c)
  | MissionCategory.familyOfAdministrativeOrTechnicalStaff, false, false =>
    (match c.jurisdiction with
      | Jurisdiction.criminal => true
      | _ => c.officialAct && vcdrFullImmunity c)
  | MissionCategory.serviceStaff, false, false => c.officialAct
  | _, _, _ => false

/-- Under the First Schedule itself (Arts. 31(1), 38(1)), a non-local diplomatic agent's criminal
immunity is absolute: it does not depend on whether the act was official or private. (Under DCP
s. 2(1) the Schedule operates "subject to the other provisions of this Act", so this baseline
immunity remains subject to sending-State waiver under Art. 32 and to the Federal Government's
reciprocity-based withdrawal power by official Gazette notification under s. 3.) -/
theorem vcdr_agent_criminal_immunity_absolute (official : Bool) (e : Article31Exception) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
      ⟨Jurisdiction.criminal, official, e⟩ = true :=
  rfl

/-- The three Art. 31(1) exceptions remove a diplomatic agent's civil immunity, while an ordinary
private civil claim (for instance a private debt) remains barred. -/
theorem vcdr_agent_civil_immunity_and_exceptions (official : Bool) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
        ⟨Jurisdiction.civil, false, Article31Exception.none⟩ = true ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
        ⟨Jurisdiction.civil, official, Article31Exception.privateImmovableProperty⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
        ⟨Jurisdiction.civil, official, Article31Exception.privateSuccession⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
        ⟨Jurisdiction.administrative, official,
          Article31Exception.privateProfessionalOrCommercialActivity⟩ = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Administrative and technical staff: personal (absolute) immunity from criminal jurisdiction,
but only functional immunity from civil and administrative jurisdiction. -/
theorem vcdr_admin_tech_criminal_personal_civil_functional (official : Bool)
    (e : Article31Exception) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.administrativeOrTechnicalStaff, false, false⟩
        ⟨Jurisdiction.criminal, official, e⟩ = true ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.administrativeOrTechnicalStaff, false, false⟩
        ⟨Jurisdiction.civil, false, Article31Exception.none⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.administrativeOrTechnicalStaff, false, false⟩
        ⟨Jurisdiction.civil, true, Article31Exception.none⟩ = true :=
  ⟨rfl, rfl, rfl⟩

/-- Service staff: functional immunity only — a private crime is triable, an act in the course of
duties is not. -/
theorem vcdr_service_staff_functional_only (e : Article31Exception) (j : Jurisdiction) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.serviceStaff, false, false⟩
        ⟨Jurisdiction.criminal, false, e⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.serviceStaff, false, false⟩ ⟨j, true, e⟩ = true :=
  ⟨rfl, rfl⟩

/-- Private servants have no immunity from jurisdiction under the Schedule itself. -/
theorem vcdr_private_servant_no_scheduled_immunity (national resident : Bool) (c : Proceeding) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.privateServant, national, resident⟩ c = false := by
  cases national <;> cases resident <;> rfl

/-- Art. 38(1): a diplomatic agent who is a national of, or permanently resident in, Pakistan keeps
immunity only for official acts — even from criminal jurisdiction. -/
theorem vcdr_local_agent_official_acts_only (e : Article31Exception) (j : Jurisdiction) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, true, false⟩
        ⟨Jurisdiction.criminal, false, e⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, true⟩
        ⟨Jurisdiction.criminal, false, e⟩ = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, true, false⟩ ⟨j, true, e⟩ = true :=
  ⟨rfl, rfl, rfl⟩

/-- Textual asymmetry between Arts. 37(1) and 38(1): a permanently resident (non-national) family
member of a diplomatic agent keeps full criminal immunity, although a permanently resident agent
would not; a family member who is a national has none. -/
theorem vcdr_family_test_is_nationality_only (resident official : Bool) (e : Article31Exception) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.familyOfDiplomaticAgent, false, true⟩
        ⟨Jurisdiction.criminal, official, e⟩ = true ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.familyOfDiplomaticAgent, true, resident⟩
        ⟨Jurisdiction.criminal, official, e⟩ = false :=
  ⟨rfl, rfl⟩

/-- Locally recruited staff (nationals or permanent residents) below the rank of diplomatic agent
have no immunity under the Schedule itself (Art. 38(2)). -/
theorem vcdr_local_staff_no_scheduled_immunity (c : Proceeding) :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.administrativeOrTechnicalStaff, true, false⟩ c =
        false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.administrativeOrTechnicalStaff, false, true⟩ c =
        false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.serviceStaff, true, false⟩ c = false ∧
      vcdrImmuneFromJurisdiction ⟨MissionCategory.serviceStaff, false, true⟩ c = false :=
  ⟨rfl, rfl, rfl, rfl⟩

def vcdrPersonText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 29"
    pdfFile := dcpPdf
    pdfPage := 5
    verbatim := "The person of a diplomatic agent shall be inviolable. He shall not be liable to any from of arrest or detention." }

/-- Art. 29 with Arts. 37 and 38: who enjoys Art. 29 personal inviolability ("not be liable to any
form of arrest or detention"). A non-local diplomatic agent (and, through Art. 37(1)–(2),
non-national family members and non-local administrative and technical staff with their families)
is personally inviolable; a local diplomatic agent only in respect of official acts; service staff
and private servants do not enjoy Art. 29 personal inviolability (though non-local service staff
still enjoy Art. 37(3) jurisdictional immunity for acts performed in the course of their duties). -/
def vcdrInviolableFromArrest (p : MissionPerson) (officialAct : Bool) : Bool :=
  match p.category, p.nationalOfReceivingState, p.permanentlyResidentInReceivingState with
  | MissionCategory.diplomaticAgent, false, false => true
  | MissionCategory.diplomaticAgent, _, _ => officialAct
  | MissionCategory.familyOfDiplomaticAgent, false, _ => true
  | MissionCategory.administrativeOrTechnicalStaff, false, false => true
  | MissionCategory.familyOfAdministrativeOrTechnicalStaff, false, false => true
  | _, _, _ => false

/-- Under Art. 29 (read with Arts. 37–38), a non-local diplomatic agent (and non-local
administrative/technical staff) enjoys personal inviolability and cannot be arrested even for a
private act; service staff lack Art. 29 personal inviolability and can be arrested for non-official
acts (Art. 37(3) grants immunity for acts performed in the course of their duties). -/
theorem vcdr_arrest_matrix (official : Bool) :
    vcdrInviolableFromArrest ⟨MissionCategory.diplomaticAgent, false, false⟩ official = true ∧
      vcdrInviolableFromArrest ⟨MissionCategory.administrativeOrTechnicalStaff, false, false⟩
        official = true ∧
      vcdrInviolableFromArrest ⟨MissionCategory.serviceStaff, false, false⟩ official = false ∧
      vcdrInviolableFromArrest ⟨MissionCategory.diplomaticAgent, true, false⟩ false = false :=
  ⟨rfl, rfl, rfl, rfl⟩

def vcdrWaiverText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 32"
    pdfFile := dcpPdf
    pdfPage := 6
    verbatim := "1. The immunity from jurisdiction of diplomatic agents and of persons enjoying immunity under Article 37 may be waived by the sending State. 2. The waiver must always be express. 3. The initiation of proceedings by a diplomatic agent or by a person enjoying immunity from jurisdiction under Article 37 shall preclude him from invoking immunity from jurisdiction in respect of any counter-claim directly connected with the principal claim. 4. Waiver of immunity from jurisdiction in respect of civil of administrative proceedings shall not be held to imply waiver of immunity in respect of the execution of the judgment, for which a separate waiver shall be necessary." }

/-- Art. 32(1)–(2): a waiver of diplomatic immunity must come from the sending State and must
always be express. -/
def vcdrWaiverValid (bySendingState express : Bool) : Bool :=
  bySendingState && express

/-- The waiver position in a civil or administrative proceeding against a person who would
otherwise be immune. -/
structure WaiverRecord where
  jurisdictionValidlyWaived : Bool
  executionSeparatelyWaived : Bool
  deriving Repr

/-- Art. 32(1)–(3): the court may hear the matter if the person is not immune, if immunity from
jurisdiction has been validly waived, or if the matter is a counter-claim directly connected with
a principal claim which that person himself initiated. -/
def vcdrCourtMayHear (immune : Bool) (w : WaiverRecord)
    (directlyConnectedCounterClaimToOwnSuit : Bool) : Bool :=
  !immune || w.jurisdictionValidlyWaived || directlyConnectedCounterClaimToOwnSuit

/-- Art. 32(4): for an immune person, a civil or administrative judgment can be executed only if,
in addition, immunity from execution has been separately waived. -/
def vcdrJudgmentMayBeExecuted (immune : Bool) (w : WaiverRecord)
    (directlyConnectedCounterClaimToOwnSuit : Bool) : Bool :=
  vcdrCourtMayHear immune w directlyConnectedCounterClaimToOwnSuit &&
    (!immune || w.executionSeparatelyWaived)

/-- An implied waiver, or one not given by the sending State, is no waiver. -/
theorem vcdr_waiver_must_be_express_and_by_state (b : Bool) :
    vcdrWaiverValid true true = true ∧ vcdrWaiverValid b false = false ∧
      vcdrWaiverValid false b = false := by
  refine ⟨rfl, ?_, rfl⟩
  cases b <;> rfl

/-- Waiver of jurisdiction is not waiver of execution: with only the first, the court may give
judgment but the judgment cannot be executed; with both it can. -/
theorem vcdr_execution_needs_separate_waiver :
    vcdrCourtMayHear true ⟨true, false⟩ false = true ∧
      vcdrJudgmentMayBeExecuted true ⟨true, false⟩ false = false ∧
      vcdrJudgmentMayBeExecuted true ⟨true, true⟩ false = true :=
  ⟨rfl, rfl, rfl⟩

/-- A waiver of execution alone achieves nothing: without a waiver of jurisdiction (or a connected
counter-claim) there is no judgment to execute. -/
theorem vcdr_execution_waiver_alone_insufficient :
    vcdrCourtMayHear true ⟨false, true⟩ false = false ∧
      vcdrJudgmentMayBeExecuted true ⟨false, true⟩ false = false :=
  ⟨rfl, rfl⟩

/-- An immune person who sues exposes himself to a directly connected counter-claim, but the
resulting judgment still cannot be executed without a separate waiver. -/
theorem vcdr_counter_claim_heard_but_not_executed :
    vcdrCourtMayHear true ⟨false, false⟩ true = true ∧
      vcdrJudgmentMayBeExecuted true ⟨false, false⟩ true = false :=
  ⟨rfl, rfl⟩

def vcdrExecutionText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 31(3)"
    pdfFile := dcpPdf
    pdfPage := 5
    verbatim := "3. No measures of execution may be taken in respect of a diplomatic agent except in the cases coming under sub-paragraphs (a), (b) and (c) of paragraph 1 of this Article, and provided that the measures concerned can be taken without infringing the inviolability of his person or of his residence." }

/-- Art. 31(3): measures of execution against a diplomatic agent are possible only in the three
excepted classes of case, and only if they can be taken without infringing the inviolability of
his person or of his residence. -/
def vcdrExecutionAgainstAgentPermitted (e : Article31Exception)
    (infringesPersonOrResidence : Bool) : Bool :=
  match e, infringesPersonOrResidence with
  | Article31Exception.none, _ => false
  | _, false => true
  | _, true => false

/-- Even a judgment in an excepted case (say, on a private commercial activity) cannot be enforced
by entering the agent's residence. -/
theorem vcdr_execution_never_infringes_inviolability (e : Article31Exception) :
    vcdrExecutionAgainstAgentPermitted e true = false ∧
      vcdrExecutionAgainstAgentPermitted
        Article31Exception.privateProfessionalOrCommercialActivity false = true ∧
      vcdrExecutionAgainstAgentPermitted Article31Exception.none false = false := by
  refine ⟨?_, rfl, rfl⟩
  cases e <;> rfl

def vcdrDurationText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "First Schedule, Article 39(2)"
    pdfFile := dcpPdf
    pdfPage := 8
    verbatim := "However, with respect to acts performed by such a person in the exercise of his functions as a member of the mission, immunity shall continue to subsist." }

/-- Art. 39(2): once a person's functions have ended and he has left (or the reasonable period has
expired) his privileges and immunities cease, except that immunity for acts performed in the
exercise of his functions as a member of the mission continues to subsist. -/
def vcdrImmunityAfterDeparture (immuneWhileInPost officialAct : Bool) : Bool :=
  immuneWhileInPost && officialAct

/-- After departure only functional immunity survives: a former diplomatic agent can be sued or
prosecuted for a private act for which he was immune while in post. -/
theorem vcdr_only_functional_immunity_survives_departure (immune : Bool) :
    vcdrImmunityAfterDeparture true false = false ∧ vcdrImmunityAfterDeparture true true = true ∧
      vcdrImmunityAfterDeparture immune false = false := by
  refine ⟨rfl, rfl, ?_⟩
  cases immune <;> rfl

/-! ### Second Schedule — Vienna Convention on Consular Relations, 1963 -/

/-- Second Schedule, Art. 1(1)(g) and Art. 1(2). Note the official PDF p. 10 printer typo in
Art. 1(2): "the provisions of Chapter II govern consular posts headed by honorary consular officer"
(for "Chapter III", which is printed on p. 19 as the heading of Arts. 58 ff.). -/
def vccrMemberDefinitionText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 1(1)(g), (2)"
    pdfFile := dcpPdf
    pdfPage := 10
    verbatim := "(g) “members of the consular post” means consular officers, consular employees and members of the service staff; | 2. Consular officers are of two categories, namely career consular officers and honorary consular officers. The provisions of Chapter II of the present Convention apply to consular posts headed by career consular officers, the provisions of Chapter II govern consular posts headed by honorary consular officer." }

/-- Categories of persons connected with a consular post (Second Schedule, Art. 1). Under
Art. 1(1)(g), only consular officers (career or honorary under Art. 1(2)), consular employees, and
members of the service staff are "members of the consular post"; family members and private staff
are not. -/
inductive ConsularCategory where
  | careerConsularOfficer
  | honoraryConsularOfficer
  | consularEmployee
  | serviceStaffMember
  | familyMember
  | privateStaffMember
  deriving DecidableEq, Repr

/-- A person connected with a consular post. -/
structure ConsularPerson where
  category : ConsularCategory
  nationalOrPermanentResidentOfReceivingState : Bool
  privateGainfulOccupation : Bool
  deriving Repr

/-- The two classes of civil action carved out of consular immunity by Art. 43(2). -/
inductive Article43CarveOut where
  | none
  | contractNotAsAgentOfSendingState
  | thirdPartyVehicleVesselOrAircraftAccident
  deriving DecidableEq, Repr

/-- A proceeding against a consular officer or employee. `consularAct`: the act was performed in
the exercise of consular functions. -/
structure ConsularProceeding where
  jurisdiction : Jurisdiction
  consularAct : Bool
  carveOut : Article43CarveOut
  deriving Repr

def vccrJurisdictionText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 43"
    pdfFile := dcpPdf
    pdfPage := 15
    verbatim := "1. Consular officers and consular employees shall not be amenable to the jurisdiction of the judicial or administrative authorities of the receiving State in respect of acts performed in the exercise of consular functions. 2. The provisions of paragraph 1 of this Article shall not, however, apply in respect of a Civil action either: (a) arising out of a contract concluded by a consular officer or a consular employee in which he did not contract expressly or impliedly as an agent of the sending State; or (b) by a third party for damage arising from an accident in the receiving State caused by a vehicle, vessel or aircraft." }

/-- Art. 43: the purely functional immunity of consular officers and consular employees — only for
acts performed in the exercise of consular functions, and not for a civil action within either
carve-out of paragraph 2. -/
def vccrFunctionalImmunity (c : ConsularProceeding) : Bool :=
  match c.consularAct, c.jurisdiction, c.carveOut with
  | false, _, _ => false
  | true, Jurisdiction.civil, Article43CarveOut.contractNotAsAgentOfSendingState => false
  | true, Jurisdiction.civil, Article43CarveOut.thirdPartyVehicleVesselOrAircraftAccident => false
  | true, _, _ => true

def vccrGainfulOccupationText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 57(1)"
    pdfFile := dcpPdf
    pdfPage := 19
    verbatim := "1. Privileges and immunities provided in this Chapter shall not be accorded: (a) to consular employees or to members of the services staff who carry on any private gainful occupation in the receiving State; (b) to members of the family of a person referred to in sub-paragraph (a) of this paragraph or to members of his private staff; (c) to members of the family of a memeber of a consular post who themselves carry on any private gainful occupation in the receiving State." }

def vccrHonoraryText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 58(2)"
    pdfFile := dcpPdf
    pdfPage := 19
    verbatim := "2. Article 43, paragraph 3 of Article 44, Articles 45 and 53 shall apply to honorary consular officers." }

def vccrNationalsText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 71"
    pdfFile := dcpPdf
    pdfPage := 21
    verbatim := "1. Except in so far as additional facilities, privileges and immunities may be granted by the receiving State, consular officers who are nationals of or permanently resident in the receiving State shall enjoy only immunity from jurisdiction and personal inviolability in respect of official acts performed in the exercise of their functions, and the privilege provided in paragraph 3 of Article 44. 2. Other members of the consular post who are nationals of or permanently resident in the receiving State and members of their families, as well as members of the families of consular officers referred to in paragraph 1 of this Articles, shall enjoy facilities, privileges and immunities only in so far as these are granted to them by the receiving State." }

/-- The jurisdictional-immunity matrix of the Second Schedule (Arts. 43, 57, 58 and 71):

* career and honorary consular officers have the Art. 43 functional immunity (Art. 58(2) applies
  Art. 43 to honorary officers; under Art. 71(1), local officers retain immunity for official acts
  — as an explicit modeling reading, applying the Art. 43(2) civil carve-outs to local consular
  officers as well, although Art. 71(1) speaks of "immunity from jurisdiction ... in respect of
  official acts performed in the exercise of their functions" without expressly citing Art. 43(2),
  so that a local consular officer's functional immunity is treated as no broader than Art. 43);
* consular employees have it too, unless they are nationals or permanent residents (Art. 71(2)) or
  carry on a private gainful occupation in the receiving State (Art. 57(1)(a));
* members of the service staff, family members and private staff have no immunity from
  jurisdiction under the Schedule. -/
def vccrImmuneFromJurisdiction (p : ConsularPerson) (c : ConsularProceeding) : Bool :=
  match p.category, p.nationalOrPermanentResidentOfReceivingState, p.privateGainfulOccupation with
  | ConsularCategory.careerConsularOfficer, _, _ => vccrFunctionalImmunity c
  | ConsularCategory.honoraryConsularOfficer, _, _ => vccrFunctionalImmunity c
  | ConsularCategory.consularEmployee, false, false => vccrFunctionalImmunity c
  | _, _, _ => false

/-- The decisive contrast with the First Schedule: for a private (non-official) crime a diplomatic
agent is immune from criminal jurisdiction and a career consular officer is not. -/
theorem dcp_private_crime_diplomat_immune_consul_not :
    vcdrImmuneFromJurisdiction ⟨MissionCategory.diplomaticAgent, false, false⟩
        ⟨Jurisdiction.criminal, false, Article31Exception.none⟩ = true ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, false, false⟩
        ⟨Jurisdiction.criminal, false, Article43CarveOut.none⟩ = false :=
  ⟨rfl, rfl⟩

/-- No consular immunity ever attaches to an act outside the exercise of consular functions,
whoever the person and whatever the jurisdiction. -/
theorem vccr_no_immunity_for_non_consular_acts (p : ConsularPerson) (j : Jurisdiction)
    (k : Article43CarveOut) : vccrImmuneFromJurisdiction p ⟨j, false, k⟩ = false := by
  cases p with
  | mk category isLocal gainful =>
    cases category <;> cases isLocal <;> cases gainful <;> rfl

/-- For official acts a consular officer is immune from criminal and administrative jurisdiction,
but a road-accident claim by a third party, or a claim on a contract not made as agent of the
sending State, can be brought even though the act was official. -/
theorem vccr_article_43_carve_outs :
    vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, false, false⟩
        ⟨Jurisdiction.criminal, true, Article43CarveOut.none⟩ = true ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, false, false⟩
        ⟨Jurisdiction.civil, true, Article43CarveOut.thirdPartyVehicleVesselOrAircraftAccident⟩ =
        false ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, false, false⟩
        ⟨Jurisdiction.civil, true, Article43CarveOut.contractNotAsAgentOfSendingState⟩ = false ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, false, false⟩
        ⟨Jurisdiction.civil, true, Article43CarveOut.none⟩ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A consular employee loses even functional immunity by carrying on a private gainful occupation
or by being a national or permanent resident; service staff never had it. -/
theorem vccr_employee_and_service_staff (c : ConsularProceeding) (isLocal gainful : Bool) :
    vccrImmuneFromJurisdiction ⟨ConsularCategory.consularEmployee, false, true⟩ c = false ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.consularEmployee, true, false⟩ c = false ∧
      vccrImmuneFromJurisdiction ⟨ConsularCategory.serviceStaffMember, isLocal, gainful⟩ c = false := by
  refine ⟨rfl, rfl, ?_⟩
  cases isLocal <;> cases gainful <;> rfl

/-- Under this model (including the explicit modeling reading applying Art. 43(2) carve-outs to
local consular officers under Art. 71(1)), an honorary consular officer has the same Art. 43
immunity for consular acts as a career officer. -/
theorem vccr_honorary_officer_same_functional_immunity (isLocal gainful : Bool)
    (c : ConsularProceeding) :
    vccrImmuneFromJurisdiction ⟨ConsularCategory.honoraryConsularOfficer, isLocal, gainful⟩ c =
      vccrImmuneFromJurisdiction ⟨ConsularCategory.careerConsularOfficer, isLocal, gainful⟩ c := by
  cases isLocal <;> cases gainful <;> rfl

def vccrArrestText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 41"
    pdfFile := dcpPdf
    pdfPage := 14
    verbatim := "1. Consular officers shall not be liable to arrest or detention pending trial, except in the case of a grave crime and pursuant to a decision by the competent judicial authority. 2. Except in the case specified in paragraph 1 of this Article, consular officers shall not be committed to prison or liable to any other form of restriction on their personal freedom save in execution of a judicial decision of final effect." }

/-- Art. 41(1): a (career, non-local) consular officer may be arrested or detained pending trial
only in the case of a grave crime *and* pursuant to a decision by the competent judicial
authority. -/
def vccrPreTrialDetentionPermitted (graveCrime decisionOfCompetentJudicialAuthority : Bool) : Bool :=
  graveCrime && decisionOfCompetentJudicialAuthority

/-- Art. 41(2): apart from that case, a consular officer may be imprisoned or otherwise restricted
in his personal freedom only in execution of a judicial decision of final effect. -/
def vccrRestrictionOfLibertyPermitted (graveCrime decisionOfCompetentJudicialAuthority
    judicialDecisionOfFinalEffect : Bool) : Bool :=
  vccrPreTrialDetentionPermitted graveCrime decisionOfCompetentJudicialAuthority ||
    judicialDecisionOfFinalEffect

/-- The grave-crime exception needs both elements: a grave crime without a judicial decision, or a
judicial decision for a lesser offence, does not permit pre-trial detention. -/
theorem vccr_grave_crime_exception_needs_both (b : Bool) :
    vccrPreTrialDetentionPermitted true true = true ∧
      vccrPreTrialDetentionPermitted true false = false ∧
      vccrPreTrialDetentionPermitted false b = false :=
  ⟨rfl, rfl, rfl⟩

/-- For a lesser offence a consular officer can be imprisoned only on a final judicial decision —
whereas a diplomatic agent can never be arrested or detained at all. -/
theorem vccr_final_judgment_route_and_diplomatic_contrast (official : Bool) :
    vccrRestrictionOfLibertyPermitted false false true = true ∧
      vccrRestrictionOfLibertyPermitted false true false = false ∧
      vcdrInviolableFromArrest ⟨MissionCategory.diplomaticAgent, false, false⟩ official = true :=
  ⟨rfl, rfl, rfl⟩

def vccrEvidenceText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 44(1), (3)"
    pdfFile := dcpPdf
    pdfPage := 15
    verbatim := "1. Members of a consular post may be called upon to attend as witnesses in the course of judicial or administrative proceedings. A consular employee or a member of the service staff shall not, except in the case mentioned in paragraph 3 of this Article, decline to give evidence. If a consular officer should decline to do so, no coercive measure or penalty may be applied to him. | 3. Members of consular post are under no obligation to give evidence concerning matters connected with the exercise of their functions or to produce official correspondence and documents relating thereto. They are also entitled to decline to give evidence as expert witnesses with regard to the law of the sending State." }

/-- Art. 44(1) and (3), read with Art. 1(1)(g), Art. 57(1)(a), Art. 58(2) and Art. 71(1)–(2):
whether a person connected with a consular post can be compelled to give evidence under the Second
Schedule alone (absent additional privileges granted by the receiving State):

* a career consular officer who is neither a national nor a permanent resident of Pakistan is
  exempt on matters connected with his functions (Art. 44(3)) and cannot be subjected to coercive
  measures or penalties even on non-functional matters (Art. 44(1));
* a local career consular officer (Art. 71(1)) and any honorary consular officer (Art. 58(2), and
  Art. 71(1) if local) receive ONLY the Art. 44(3) functional-matter privilege — not the Art. 44(1)
  non-coercion protection on non-functional matters;
* a consular employee or member of the service staff receives the Art. 44(3) functional-matter
  privilege ONLY when neither a national/permanent resident (Art. 71(2)) nor carrying on a private
  gainful occupation in the receiving State (Art. 57(1)(a)), and on non-functional matters "shall
  not ... decline to give evidence" (Art. 44(1));
* family members and private staff are NOT "members of the consular post" under Art. 1(1)(g) and
  have no Art. 44 evidence privilege at all (`compellable = true`). -/
def vccrEvidenceCompellable (p : ConsularPerson) (matterConnectedWithFunctions : Bool) : Bool :=
  match p.category, p.nationalOrPermanentResidentOfReceivingState,
      p.privateGainfulOccupation, matterConnectedWithFunctions with
  | ConsularCategory.careerConsularOfficer, false, _, _ => false
  | ConsularCategory.careerConsularOfficer, true, _, true => false
  | ConsularCategory.honoraryConsularOfficer, _, _, true => false
  | ConsularCategory.consularEmployee, false, false, true => false
  | ConsularCategory.serviceStaffMember, false, false, true => false
  | _, _, _, _ => true

/-- Complete Art. 44 / 1(1)(g) / 57(1)(a) / 58(2) / 71(1)–(2) evidence-compellability matrix:
* non-local career consular officers cannot be coerced on functional or non-functional matters;
* local career officers and honorary officers (local or non-local) are exempt on functional matters
  only and compellable on non-functional matters;
* non-local, non-gainfully-occupied consular employees and service staff are exempt on functional
  matters only and compellable on non-functional matters, whereas local or gainfully occupied
  employees and service staff are compellable even on functional matters;
* family members and private staff (outside Art. 1(1)(g)) are always compellable under Art. 44. -/
theorem vccr_evidence_matrix (isLocal gainful functional : Bool) :
    vccrEvidenceCompellable ⟨ConsularCategory.careerConsularOfficer, false, gainful⟩ functional =
        false ∧
      vccrEvidenceCompellable ⟨ConsularCategory.careerConsularOfficer, true, gainful⟩ true =
        false ∧
      vccrEvidenceCompellable ⟨ConsularCategory.careerConsularOfficer, true, gainful⟩ false =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.honoraryConsularOfficer, isLocal, gainful⟩ true =
        false ∧
      vccrEvidenceCompellable ⟨ConsularCategory.honoraryConsularOfficer, isLocal, gainful⟩ false =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.consularEmployee, false, false⟩ true = false ∧
      vccrEvidenceCompellable ⟨ConsularCategory.consularEmployee, false, false⟩ false = true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.consularEmployee, true, gainful⟩ functional =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.consularEmployee, isLocal, true⟩ functional =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.serviceStaffMember, false, false⟩ true = false ∧
      vccrEvidenceCompellable ⟨ConsularCategory.serviceStaffMember, false, false⟩ false = true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.serviceStaffMember, true, gainful⟩ functional =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.serviceStaffMember, isLocal, true⟩ functional =
        true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.familyMember, isLocal, gainful⟩ functional = true ∧
      vccrEvidenceCompellable ⟨ConsularCategory.privateStaffMember, isLocal, gainful⟩ functional =
        true := by
  cases isLocal <;> cases gainful <;> cases functional <;> decide

/-- Career non-local consular officers are the ONLY class protected from coercive measures or
penalties on non-functional matters under Art. 44(1). -/
theorem vccr_non_functional_evidence_privilege_career_non_local_only (p : ConsularPerson) :
    vccrEvidenceCompellable p false = false ↔
      p.category = ConsularCategory.careerConsularOfficer ∧
        p.nationalOrPermanentResidentOfReceivingState = false := by
  cases p with
  | mk category isLocal gainful =>
    cases category <;> cases isLocal <;> cases gainful <;> decide

def vccrWaiverText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 45"
    pdfFile := dcpPdf
    pdfPage := 15
    verbatim := "1. The sending State may waive, with regard to a member of the consular post any of the privileges and immunities provided for in Articles 41, 43 and 44. 2. The waiver shall in all cases be express, except as provided in paragraph 3 of this Article, and shall be communicated to the receiving State in writing. 3. The initiation of proceedings by a consular officer or a consular employee in a matter where he might enjoy immunity from jurisdiction under Article 43 shall preclude him from invoking immunity from jurisdiction in respect of any counterclaim directly connected with the principal claim. 4. The waiver of immunity from jurisdiction for the purposes of civil or administrative proceedings shall not be deemed o imply the waiver of immunity form the measures of execution resulting form the judicial decision; in respect of such measures, a separate waiver shall be necessary." }

/-- Art. 45(1)–(2): a waiver of consular immunity must come from the sending State, be express and
be communicated to the receiving State in writing. -/
def vccrWaiverValid (bySendingState express communicatedInWriting : Bool) : Bool :=
  bySendingState && express && communicatedInWriting

/-- Art. 45(4): as under Art. 32(4), execution of a civil or administrative judgment needs a
separate waiver. -/
def vccrJudgmentMayBeExecuted (immune : Bool) (w : WaiverRecord)
    (directlyConnectedCounterClaimToOwnSuit : Bool) : Bool :=
  vcdrJudgmentMayBeExecuted immune w directlyConnectedCounterClaimToOwnSuit

/-- The consular waiver is the more formal of the two: an express waiver by the sending State that
is not communicated in writing satisfies Art. 32 of the First Schedule but not Art. 45 of the
Second. -/
theorem dcp_consular_waiver_needs_writing :
    vcdrWaiverValid true true = true ∧ vccrWaiverValid true true false = false ∧
      vccrWaiverValid true true true = true :=
  ⟨rfl, rfl, rfl⟩

/-- Under both Schedules a waiver of jurisdiction does not carry a waiver of execution. -/
theorem dcp_separate_execution_waiver_in_both_schedules :
    vcdrJudgmentMayBeExecuted true ⟨true, false⟩ false = false ∧
      vccrJudgmentMayBeExecuted true ⟨true, false⟩ false = false ∧
      vccrJudgmentMayBeExecuted true ⟨true, true⟩ false = true :=
  ⟨rfl, rfl, rfl⟩

def vccrDurationText : StatutoryText :=
  { act := "Diplomatic and Consular Privileges Act, 1972 (IX of 1972)"
    citation := "Second Schedule, Article 53(4)"
    pdfFile := dcpPdf
    pdfPage := 18
    verbatim := "4. However, with respect to acts performed by a consular officer or a consular employee in the exercise of his functions, immunity from jurisdiction shall continue to subsist without limitation of time." }

/-- Art. 53(4): for acts performed by a consular officer or consular employee in the exercise of
his functions, immunity from jurisdiction continues "without limitation of time" after his
functions end — whatever the number of years elapsed. -/
def vccrImmunityAfterFunctionsEnd (immuneWhileInPost consularAct : Bool) (_yearsSinceDeparture : Nat) :
    Bool :=
  immuneWhileInPost && consularAct

/-- Time never erodes the functional immunity, and never revives anything else. -/
theorem vccr_functional_immunity_perpetual (years : Nat) :
    vccrImmunityAfterFunctionsEnd true true years = true ∧
      vccrImmunityAfterFunctionsEnd true false years = false :=
  ⟨rfl, rfl⟩

end Statutes.BankingTreasuryAndPublicDebt
