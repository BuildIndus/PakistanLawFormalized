import Statutes.Source

/-! # Co-operatives, insolvency, charitable trusts, sea carriage, ADR and anti-terrorism clocks
Six federal statutes, every number checked against the official Pakistan Code PDF:

1. **Co-operative Societies Act, 1912 (II of 1912)** — s. 5 (share-capital portion capped at
   one-fifth AND interest in shares capped at Rs. 1,000; registered-society members exempt),
   s. 6(1) (ten persons above eighteen), s. 8(2) (signatories), s. 13 (one vote only where
   liability is NOT limited by shares), s. 33 (one-fourth reserve before any distribution),
   s. 34 (charity capped at ten per cent of the REMAINING net profits, and only to a charitable
   purpose as defined in s. 2 of the Charitable Endowments Act, 1890 — the PDF puts this cap in
   s. 34, not s. 33).
2. **Provincial Insolvency Act, 1920 (V of 1920)** — s. 9 (creditor: Rs. 500, a liquidated sum
   payable immediately or at a certain future time, act of insolvency within three months),
   s. 10 (debtor: Rs. 500 OR arrest OR attachment in execution of a money decree), s. 53 (two
   years) and s. 54 (three months) avoidance windows, s. 61(1)(b) (Rs. 20 wage priority),
   s. 74 (Rs. 500 summary administration, six months), s. 75(4) (thirty / ninety days).
3. **Charitable and Religious Trusts Act, 1920 (XIV of 1920)** — s. 3 proviso (three years of
   accounts), s. 5(3)–(5) (three months to sue; stay until the suit is finally decided),
   s. 12 (ninety days).
4. **Carriage of Goods by Sea Act, 1925 (XXVI of 1925), Schedule** — Art. III r. 6 (three days'
   notice for non-apparent damage; one-year suit bar "in any event"), Art. IV r. 5 (a ceiling of
   100 per package or unit — the official PDF prints the figure as one hundred followed by a
   slash and a dash, WITHOUT a currency sign; Art. IX makes the units gold value).
5. **Alternative Dispute Resolution Act, 2017 (XX of 2017)** — s. 9(2)–(3) (30 + 15 days by the
   same referring Court or ADR Centre; 60 + 30 days by the Court), s. 14(2) (30 days), s. 17
   (willful violation; penal costs up to Rs. 100,000), s. 4(1) (seven years). The fifteen days
   in this Act is an EXTENSION of the Neutral's clock; the Act has no notice or objection window.
6. **Anti-Terrorism Act, 1997 (XXVII of 1997)** — s. 11EEEE (duration-and-reasons gate only:
   three months; three-year sunset; 24 hours), s. 19 (JIT of five, quorum three; thirty working
   days; interim report on days 31–33 after the FIR; seven-day trial; two adjournments), s. 21E
   (24 hours, or production within the temporary order's own period of at most 24 hours; at most
   thirty days at one time, with the fifteen-day per-order floor only as a literal-minimum
   reading; ninety days in total), s. 25 (3 / 15 / 30 days; seven working days; two Judges).

Periods of months and years are reckoned on calendar dates by the corresponding-day convention
stated at `withinMonthsAfter`; that convention is a modelling choice, not statutory text.
Day-count appeal clocks (PIA s. 75(4), CRT s. 12, ATA s. 25) are the ordinary statutory periods;
the Limitation Act, 1908 adjustments (s. 4 court closed on the last day, s. 5 condonation, s. 12
exclusions, and their application to special-law periods through s. 29(2)) are not quoted here and
are modelled only where stated (caller-supplied exclusions and condonation in PIA s. 75).

## Territorial scope of the cited texts

The model follows the base text printed in each official PDF. It does NOT model provincial
amendments, repeals or opt-outs recorded in the PDFs' footnotes:

* **Co-operative Societies Act, 1912** — PDF p. 4 n. 1 records that the Act was repealed in its
  application to the Province of Sind (Sind Act VII of 1925, s. 72) and to the Province of West
  Pakistan (W.P. Ord. No. VII of 1965), amended for the Punjab (Punjab Act No. 10 of 1955) and to
  the extent of the Islamabad Capital Territory (Ordinance No. XXVII of 1981).
* **Provincial Insolvency Act, 1920** — s. 1(2) (PDF p. 6): it extends to the whole of Pakistan
  EXCEPT the Karachi Division. Under s. 81 (PDF p. 30) a Provincial Government may by notification
  disapply the provisions listed in Schedule II (PDF pp. 33–34), which include ss. 53, 54 and 61
  (except s. 61(1)(a) and (4)). Punjab amendments are recorded at p. 9 n. 1 (new s. 10(1)(aa)) and
  p. 28 n. 1 ("two thousand rupees" in s. 74). Under s. 61(2) (PDF p. 24) the s. 61(1) priority
  debts rank equally between themselves and abate in equal proportions if the property is
  insufficient; that rateable abatement is not modelled.
* **Charitable and Religious Trusts Act, 1920** — PDF p. 2 n. 1 records its repeal in the
  N.W.F.P. (N.W.F.P. Muslim Wakfs Act, 1947, s. 37), and the s. 1(2) proviso lets a Provincial
  Government exclude a Province, area, trust or class of trusts.
* **Alternative Dispute Resolution Act, 2017** — s. 1(2) (PDF p. 3): it extends to the Islamabad
  Capital Territory only.

Every formalized rule sits beside its verbatim `StatutoryText`. All hand-written theorems are
kernel-checked with zero axioms. -/

namespace Statutes.CoopsInsolvencyAndADR

private def coopPdf : String :=
  "pdfs/administratorb51796e1b9add21418ccf580a1114678-15f8545f28e8.pdf"

private def piaPdf : String :=
  "pdfs/administratorfc3aa04cce2bdc77ca20fd7620c6e3e9-5b799f81bb0a.pdf"

private def crtPdf : String :=
  "pdfs/administrator4813a5fb8905b60eda98ebb361bd9e4e-5b9be289a388.pdf"

private def cogsaPdf : String :=
  "pdfs/administrator4a83245a574af5239b38c27738ae88ac-bea3e1edecaf.pdf"

private def adrPdf : String :=
  "pdfs/administratord6aea558b86186e8b71dd65ad16d2f3d-33652259344e.pdf"

private def ataPdf : String :=
  "pdfs/administrator0c000814bbb1b4188b0855eb6e5dd446-3e945130908f.pdf"

/-! ## Shared axiom-free helpers -/

theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

theorem z_le_of_mul_le_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact absurd h (Nat.not_le_of_gt (z_mul_lt_mul_left hk (Nat.lt_of_not_ge hab)))

theorem z_le_min {a b c : Nat} (hb : a ≤ b) (hc : a ≤ c) : a ≤ min b c := by
  rw [Nat.min_def]
  by_cases h : b ≤ c
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact hc

/-- Sum of a list of amounts. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

/-- Every entry of the list satisfies `p`. -/
def Each (p : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => p x ∧ Each p xs

instance decEach (p : Nat → Prop) [DecidablePred p] : (l : List Nat) → Decidable (Each p l)
  | [] => isTrue True.intro
  | x :: xs =>
    match (inferInstance : Decidable (p x)), decEach p xs with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)

theorem each_imp {p q : Nat → Prop} (hpq : ∀ x, p x → q x) (l : List Nat) (h : Each p l) :
    Each q l := by
  induction l with
  | nil => exact True.intro
  | cons x xs ih =>
    have h' : p x ∧ Each p xs := h
    exact ⟨hpq x h'.1, ih h'.2⟩

/-- If every entry is at most `hi`, the sum is at most `length × hi`. -/
theorem total_le_length_mul {hi : Nat} (l : List Nat) (h : Each (fun x => x ≤ hi) l) :
    total l ≤ l.length * hi := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h' : x ≤ hi ∧ Each (fun x => x ≤ hi) xs := h
    change x + total xs ≤ (xs.length + 1) * hi
    rw [z_add_mul, Nat.one_mul, Nat.add_comm x]
    exact Nat.add_le_add (ih h'.2) h'.1

/-- If every entry is at least `lo`, the sum is at least `length × lo`. -/
theorem length_mul_le_total {lo : Nat} (l : List Nat) (h : Each (fun x => lo ≤ x) l) :
    l.length * lo ≤ total l := by
  induction l with
  | nil => exact Nat.le_of_eq (Nat.zero_mul lo)
  | cons x xs ih =>
    have h' : lo ≤ x ∧ Each (fun x => lo ≤ x) xs := h
    change (xs.length + 1) * lo ≤ x + total xs
    rw [z_add_mul, Nat.one_mul, Nat.add_comm x]
    exact Nat.add_le_add (ih h'.2) h'.1

/-- If `k` times every entry is at most `c`, then `k` times the sum is at most `length × c`. -/
theorem scaled_total_le {k c : Nat} (l : List Nat) (h : Each (fun x => k * x ≤ c) l) :
    k * total l ≤ l.length * c := by
  induction l with
  | nil => exact Nat.le_of_eq (Nat.zero_mul c).symm
  | cons x xs ih =>
    have h' : k * x ≤ c ∧ Each (fun x => k * x ≤ c) xs := h
    change k * (x + total xs) ≤ (xs.length + 1) * c
    rw [z_add_mul, Nat.one_mul, Nat.mul_add, Nat.add_comm (k * x)]
    exact Nat.add_le_add (ih h'.2) h'.1

/-! ## Calendar periods of months and years

Several provisions below measure a period of months or years between two events. The General
Clauses Act, 1897, s. 3(33) and s. 3(59), defines "month" and "year" as a month and a year
"reckoned according to the British calendar" (not quoted as a `StatutoryText` here). The model
reckons the period FORWARD from the earlier event by the corresponding-day convention: the last
day in time is the day of the `n`-th following month bearing the same number as the day of the
earlier event, and when that month has no such day the whole of that month is in time. This
convention is a modelling choice; none of the six statutes states a computation rule. -/

/-- A calendar date supplied by the caller (`month` in `1..12`, `day` a real day of the month). -/
structure CalDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr

/-- Months elapsed on a single month-line. -/
abbrev CalDate.monthIndex (d : CalDate) : Nat := 12 * d.year + d.month

/-- `a` is the same day as `b` or an earlier day. -/
abbrev onOrBefore (a b : CalDate) : Prop :=
  a.monthIndex < b.monthIndex ∨ (a.monthIndex = b.monthIndex ∧ a.day ≤ b.day)

/-- `b` is not earlier than `a` and falls within `n` calendar months after `a`. -/
abbrev withinMonthsAfter (n : Nat) (a b : CalDate) : Prop :=
  onOrBefore a b ∧
    (b.monthIndex < a.monthIndex + n ∨ (b.monthIndex = a.monthIndex + n ∧ b.day ≤ a.day))

/-- A longer period contains every shorter one measured from the same event. -/
theorem withinMonthsAfter_mono {n m : Nat} (hnm : n ≤ m) {a b : CalDate}
    (h : withinMonthsAfter n a b) : withinMonthsAfter m a b := by
  refine ⟨h.1, ?_⟩
  cases h.2 with
  | inl hlt => exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left hnm _))
  | inr heq =>
    cases Nat.eq_or_lt_of_le hnm with
    | inl e => rw [← e]; exact Or.inr heq
    | inr hlt =>
      exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq heq.1) (Nat.add_lt_add_left hlt _))

/-- The day of the event itself is always within the period. -/
theorem withinMonthsAfter_same_day (n : Nat) (a : CalDate) : withinMonthsAfter n a a := by
  refine ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, ?_⟩
  cases n with
  | zero => exact Or.inr ⟨rfl, Nat.le_refl _⟩
  | succ k => exact Or.inl (Nat.lt_add_of_pos_right (Nat.succ_pos k))

/-- The corresponding day is the last day in time; a shorter final month is wholly in time; the
period never runs backward; and it crosses a year end. -/
theorem calendar_window_boundaries :
    withinMonthsAfter 3 ⟨2024, 1, 15⟩ ⟨2024, 4, 15⟩ ∧
    ¬ withinMonthsAfter 3 ⟨2024, 1, 15⟩ ⟨2024, 4, 16⟩ ∧
    withinMonthsAfter 3 ⟨2023, 11, 30⟩ ⟨2024, 2, 29⟩ ∧
    ¬ withinMonthsAfter 3 ⟨2023, 11, 30⟩ ⟨2024, 3, 1⟩ ∧
    ¬ withinMonthsAfter 3 ⟨2024, 4, 15⟩ ⟨2024, 1, 15⟩ ∧
    withinMonthsAfter 3 ⟨2023, 12, 10⟩ ⟨2024, 3, 10⟩ := by
  decide

/-! ## Part I. Co-operative Societies Act, 1912 -/

/-! ### Section 5 — restrictions on a member's shareholding and interest -/

def coop5Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 5"
    pdfFile := coopPdf
    pdfPage := 5
    verbatim := "Where the liability of the members of a society is limited by shares, no member other than a registered society shall— (a) hold more than such portion of the share capital of the society, subject to a maximum of one-fifth, as may be prescribed by the rules; or (b) have or claim any interest in the shares of the Society exceeding one thousand rupees." }

/-- s. 5(b): one thousand rupees, in paise. -/
def s5InterestCapPaise : Nat := 1000 * 100

/-- s. 5(a): the rules may prescribe a portion `num/den` of the share capital only up to the
statutory maximum of one-fifth. -/
abbrev s5RulePortionValid (num den : Nat) : Prop :=
  0 < den ∧ 5 * num ≤ den

/-- What one member holds: share capital held (in the same unit as the society's share capital)
and the interest held or claimed in the shares (in paise). -/
structure S5Holding where
  shareCapitalHeld : Nat
  interestInSharesPaise : Nat
  deriving Repr

/-- s. 5: in a society limited by shares, a member other than a registered society must stay
within BOTH limits — the prohibition is of holding more than the prescribed portion "or" having
an interest above Rs. 1,000, so breaching either one is a breach. The prescribed portion counts
only if the rule itself is valid (positive denominator and at most the statutory maximum of
one-fifth), so a rule prescribing one-fourth, or a zero denominator, never yields compliance. -/
abbrev s5MemberCompliant (limitedByShares memberIsRegisteredSociety : Bool)
    (ruleNum ruleDen shareCapital : Nat) (h : S5Holding) : Prop :=
  limitedByShares = true → memberIsRegisteredSociety = false →
    s5RulePortionValid ruleNum ruleDen ∧
    ruleDen * h.shareCapitalHeld ≤ ruleNum * shareCapital ∧
    h.interestInSharesPaise ≤ s5InterestCapPaise

/-- **s. 5(a) ceiling:** whatever portion the rules validly prescribe, a holding within it is at
most one-fifth of the share capital. -/
theorem s5_portion_ceiling {num den cap held : Nat} (hv : s5RulePortionValid num den)
    (h : den * held ≤ num * cap) : 5 * held ≤ cap := by
  apply z_le_of_mul_le_mul_left hv.1
  have h1 : 5 * (den * held) ≤ 5 * (num * cap) := Nat.mul_le_mul_left 5 h
  have h2 : 5 * (num * cap) ≤ den * cap := by
    rw [← z_mul_assoc 5 num cap]; exact Nat.mul_le_mul_right cap hv.2
  have e : den * (5 * held) = 5 * (den * held) := by
    rw [← z_mul_assoc den 5 held, Nat.mul_comm den 5, z_mul_assoc 5 den held]
  rw [e]; exact Nat.le_trans h1 h2

/-- **s. 5:** an individual member of a share-limited society holds at most one-fifth of the
share capital and has an interest of at most Rs. 1,000 — the one-fifth master cap follows from
compliance alone, with no separate validity hypothesis on the rule. -/
theorem s5_individual_member_capped {num den cap : Nat} {h : S5Holding}
    (hc : s5MemberCompliant true false num den cap h) :
    5 * h.shareCapitalHeld ≤ cap ∧ h.interestInSharesPaise ≤ 100000 :=
  have hc' := hc rfl rfl
  ⟨s5_portion_ceiling hc'.1 hc'.2.1, hc'.2.2⟩

/-- **s. 5 exemption:** a member that is itself a registered society is under neither limit. -/
theorem s5_registered_society_exempt (limitedByShares : Bool) (num den cap : Nat)
    (h : S5Holding) : s5MemberCompliant limitedByShares true num den cap h :=
  fun _ hf => Bool.noConfusion hf

/-- **s. 5 scope:** the section applies only where liability is limited by shares. -/
theorem s5_applies_only_when_limited_by_shares (memberIsRegisteredSociety : Bool)
    (num den cap : Nat) (h : S5Holding) :
    s5MemberCompliant false memberIsRegisteredSociety num den cap h :=
  fun ht _ => Bool.noConfusion ht

/-- **Consequence of the one-fifth ceiling:** if the whole of a positive share capital is held
by members none of whom is a registered society, each within the prescribed portion, there are
at least five of them. -/
theorem s5_full_subscription_needs_five_members {num den cap : Nat}
    (hv : s5RulePortionValid num den) (hcap : 0 < cap) (holdings : List Nat)
    (hall : Each (fun x => den * x ≤ num * cap) holdings) (hsub : total holdings = cap) :
    5 ≤ holdings.length := by
  have h5 : Each (fun x => 5 * x ≤ cap) holdings :=
    each_imp (fun _ hx => s5_portion_ceiling hv hx) holdings hall
  have hs := scaled_total_le holdings h5
  rw [hsub, Nat.mul_comm 5 cap, Nat.mul_comm holdings.length cap] at hs
  exact z_le_of_mul_le_mul_left hcap hs

/-- **Consequence of the Rs. 1,000 ceiling:** `n` such members together have an interest in the
shares of at most `n × Rs. 1,000`. -/
theorem s5_aggregate_interest_bound (interestsPaise : List Nat)
    (hall : Each (fun x => x ≤ s5InterestCapPaise) interestsPaise) :
    total interestsPaise ≤ interestsPaise.length * 100000 :=
  total_le_length_mul interestsPaise hall

/-- Boundaries: exactly one-fifth and exactly Rs. 1,000 are allowed; one unit more of either is
not; rules cannot prescribe one-fourth, so a holding of one-fourth under such a rule is not
compliant; a zero-denominator rule never yields compliance. -/
theorem s5_boundaries :
    s5RulePortionValid 1 5 ∧ ¬ s5RulePortionValid 1 4 ∧
    s5MemberCompliant true false 1 5 5000 ⟨1000, 100000⟩ ∧
    ¬ s5MemberCompliant true false 1 5 5000 ⟨1001, 100000⟩ ∧
    ¬ s5MemberCompliant true false 1 5 5000 ⟨1000, 100001⟩ ∧
    ¬ s5MemberCompliant true false 1 4 5000 ⟨1250, 100000⟩ ∧
    ¬ s5MemberCompliant true false 1 0 5000 ⟨0, 0⟩ ∧
    s5MemberCompliant true true 1 5 5000 ⟨5000, 500000⟩ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Section 6(1) — conditions of registration -/

def coop6Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 6(1)"
    pdfFile := coopPdf
    pdfPage := 5
    verbatim := "No society, other than a society of which a member is a registered society, shall be registered under this Act which does not consist of at least ten persons above the age of eighteen years and, where the object of the society is the creation of funds to be lent to its members, unless such persons— (a) reside in the same town or village or in the same group of villages; or (b) save where the Registrar otherwise directs, are members of the same tribe, class, caste or occupation." }

/-- An age fine enough to tell "eighteen years" from "above the age of eighteen years". -/
structure Age where
  completedYears : Nat
  pastLastBirthday : Bool
  deriving Repr

/-- "above the age of eighteen years", read literally: older than exactly eighteen. -/
abbrev aboveEighteen (a : Age) : Prop :=
  18 < a.completedYears ∨ (a.completedYears = 18 ∧ a.pastLastBirthday = true)

def countAboveEighteen : List Age → Nat
  | [] => 0
  | a :: rest => (if aboveEighteen a then 1 else 0) + countAboveEighteen rest

/-- s. 6(1): minimum number of persons above eighteen. -/
def s6MinimumPersons : Nat := 10

structure S6Society where
  hasRegisteredSocietyMember : Bool
  persons : List Age
  objectIsLendingToMembers : Bool
  sameTownVillageOrGroup : Bool
  sameTribeClassCasteOrOccupation : Bool
  registrarDirectsOtherwise : Bool

/-- s. 6(1). Clause (b) is read as an alternative that is available unless the Registrar directs
otherwise. A society with a registered-society member is outside the sub-section. -/
abbrev s6ConditionsMet (s : S6Society) : Prop :=
  s.hasRegisteredSocietyMember = false →
    s6MinimumPersons ≤ countAboveEighteen s.persons ∧
    (s.objectIsLendingToMembers = true →
      s.sameTownVillageOrGroup = true ∨
      (s.sameTribeClassCasteOrOccupation = true ∧ s.registrarDirectsOtherwise = false))

theorem countAboveEighteen_le_length (l : List Age) : countAboveEighteen l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    change (if aboveEighteen a then 1 else 0) + countAboveEighteen rest ≤ rest.length + 1
    by_cases h : aboveEighteen a
    · rw [if_pos h, Nat.add_comm]; exact Nat.add_le_add_right ih 1
    · rw [if_neg h, Nat.zero_add]; exact Nat.le_succ_of_le ih

/-- **s. 6(1):** a society with no registered-society member that meets the conditions has at
least ten persons. -/
theorem s6_at_least_ten_persons (s : S6Society) (hno : s.hasRegisteredSocietyMember = false)
    (h : s6ConditionsMet s) : 10 ≤ s.persons.length :=
  Nat.le_trans (h hno).1 (countAboveEighteen_le_length s.persons)

/-- **s. 6(1) age boundary:** a person exactly eighteen is not counted; a person a day past the
eighteenth birthday is. -/
theorem s6_age_boundary :
    ¬ aboveEighteen ⟨18, false⟩ ∧ aboveEighteen ⟨18, true⟩ ∧ aboveEighteen ⟨19, false⟩ ∧
    ¬ aboveEighteen ⟨17, true⟩ := by
  decide

/-- **s. 6(1) count boundary:** ten qualifying persons suffice, nine do not, and nine adults plus
one person exactly eighteen do not. -/
theorem s6_count_boundary :
    s6ConditionsMet ⟨false, List.replicate 10 ⟨30, false⟩, false, false, false, false⟩ ∧
    ¬ s6ConditionsMet ⟨false, List.replicate 9 ⟨30, false⟩, false, false, false, false⟩ ∧
    ¬ s6ConditionsMet
      ⟨false, ⟨18, false⟩ :: List.replicate 9 ⟨30, false⟩, false, false, false, false⟩ ∧
    s6ConditionsMet ⟨true, [], true, false, false, false⟩ := by
  decide

/-- **s. 6(1) credit societies:** common residence qualifies; common tribe, class, caste or
occupation qualifies unless the Registrar directs otherwise; neither tie disqualifies. -/
theorem s6_lending_society_tie :
    s6ConditionsMet ⟨false, List.replicate 10 ⟨30, false⟩, true, true, false, false⟩ ∧
    s6ConditionsMet ⟨false, List.replicate 10 ⟨30, false⟩, true, false, true, false⟩ ∧
    ¬ s6ConditionsMet ⟨false, List.replicate 10 ⟨30, false⟩, true, false, true, true⟩ ∧
    ¬ s6ConditionsMet ⟨false, List.replicate 10 ⟨30, false⟩, true, false, false, false⟩ := by
  decide

/-! ### Section 8(2) — who signs the application -/

def coop8Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 8(2)"
    pdfFile := coopPdf
    pdfPage := 6
    verbatim := "The application shall be signed— (a) in the case of a society of which no member is a registered society, by at least ten persons qualified in accordance with the requirements of section 6, sub-section (1); and (b) in the case of a society of which a member is a registered society, by a duly authorised person on behalf of every such registered society, and where all the members of the society are not registered societies, by ten other members or, when there are less than ten other members, by all of them." }

/-- s. 8(2): signatures required from members who are not registered societies. Under clause
(b) every member registered society must in addition sign through a duly authorised person. -/
def s8IndividualSignaturesRequired (hasRegisteredSocietyMember : Bool) (otherMembers : Nat) :
    Nat :=
  match hasRegisteredSocietyMember with
  | false => 10
  | true => min 10 otherMembers

/-- **s. 8(2)(b):** the requirement never exceeds ten and never exceeds the other members. -/
theorem s8_federated_signatures_bounded (otherMembers : Nat) :
    s8IndividualSignaturesRequired true otherMembers ≤ 10 ∧
    s8IndividualSignaturesRequired true otherMembers ≤ otherMembers :=
  ⟨z_min_le_left 10 otherMembers, z_min_le_right 10 otherMembers⟩

theorem s8_signature_examples :
    s8IndividualSignaturesRequired false 25 = 10 ∧
    s8IndividualSignaturesRequired true 25 = 10 ∧
    s8IndividualSignaturesRequired true 4 = 4 ∧
    s8IndividualSignaturesRequired true 0 = 0 := by
  decide

/-! ### Section 13 — votes of members -/

def coop13Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 13(1)–(2)"
    pdfFile := coopPdf
    pdfPage := 6
    verbatim := "Where the liability of the members of a registered society is not limited by shares, each member shall, notwithstanding the amount of his interest in the capital, have one vote only as a member in the affairs of the society. | (2) Where the liability of the members of a registered society is limited by shares, each member shall have as many votes as may be prescribed by the bye-laws." }

/-- s. 13: votes of a member whose interest in the capital is `interestInCapital`. -/
def s13Votes (limitedByShares : Bool) (interestInCapital byeLawVotes : Nat) : Nat :=
  match limitedByShares, interestInCapital with
  | false, _ => 1
  | true, _ => byeLawVotes

/-- **s. 13(1) one member, one vote:** where liability is not limited by shares, every member
has exactly one vote whatever the interest in the capital and whatever the bye-laws say. -/
theorem s13_one_member_one_vote (interestInCapital byeLawVotes : Nat) :
    s13Votes false interestInCapital byeLawVotes = 1 := rfl

/-- **s. 13(2):** one member, one vote is NOT the rule for a society limited by shares; there the
bye-laws fix the number of votes. -/
theorem s13_share_limited_votes_follow_bye_laws (interestInCapital byeLawVotes : Nat) :
    s13Votes true interestInCapital byeLawVotes = byeLawVotes := rfl

/-! ### Section 33 — reserve fund before any distribution -/

def coop33Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 33"
    pdfFile := coopPdf
    pdfPage := 11
    verbatim := "No part of the funds of a registered society shall be divided by way of bonus or dividend or otherwise among its members. Provided that after at least one-fourth of the net profits in any year have been carried to a reserve fund, payments from the remainder of such profits and from any profits of past years available for distribution may be made among the members to such extent and under such conditions as may be prescribed by the rules or bye-laws. | Provided also that in the case of a society with unlimited liability no distribution of profits shall be made without the general or special order of the Provincial Government in this behalf." }

/-- s. 33: the statutory outer limit on a distribution among members. At least one-fourth of the
year's net profits must first be carried to the reserve fund; the payment comes from the
remainder and from distributable profits of past years; an unlimited society also needs the
general or special order of the Provincial Government in this behalf (`governmentOrder`). Rules
and bye-laws may narrow this further. -/
abbrev s33DistributionAllowed (unlimitedLiability governmentOrder : Bool)
    (netProfit carriedToReserve pastProfitsAvailable distribution : Nat) : Prop :=
  carriedToReserve ≤ netProfit ∧ netProfit ≤ 4 * carriedToReserve ∧
  distribution ≤ (netProfit - carriedToReserve) + pastProfitsAvailable ∧
  (unlimitedLiability = true → governmentOrder = true)

/-- Once one-fourth has gone to reserve, the remainder is at most three-fourths. -/
theorem z_remainder_three_quarters {n c : Nat} (hc : c ≤ n) (hq : n ≤ 4 * c) :
    4 * (n - c) ≤ 3 * n := by
  have hr : n - c + c = n := z_sub_add_cancel hc
  have e4 : 4 * c = 3 * c + c := by
    rw [show (4 : Nat) = 3 + 1 from rfl, z_add_mul, Nat.one_mul]
  have h1 : n - c + c ≤ 3 * c + c := by rw [hr, ← e4]; exact hq
  have h2 : n - c ≤ 3 * c := z_le_of_add_le_add_right h1
  have e4r : 4 * (n - c) = 3 * (n - c) + (n - c) := by
    rw [show (4 : Nat) = 3 + 1 from rfl, z_add_mul, Nat.one_mul]
  have e3 : 3 * (n - c) + 3 * c = 3 * n := by rw [← Nat.mul_add, hr]
  rw [e4r, ← e3]
  exact Nat.add_le_add_left h2 _

/-- **s. 33:** out of the current year's profits alone, members can receive at most
three-fourths. -/
theorem s33_current_year_distribution_at_most_three_quarters
    {unlimitedLiability governmentOrder : Bool} {netProfit carriedToReserve distribution : Nat}
    (h : s33DistributionAllowed unlimitedLiability governmentOrder netProfit carriedToReserve 0
      distribution) :
    4 * distribution ≤ 3 * netProfit :=
  Nat.le_trans (Nat.mul_le_mul_left 4 h.2.2.1) (z_remainder_three_quarters h.1 h.2.1)

/-- **s. 33 second proviso:** an unlimited society distributes nothing without the order. -/
theorem s33_unlimited_needs_government_order
    {netProfit carriedToReserve pastProfitsAvailable distribution : Nat}
    (h : s33DistributionAllowed true false netProfit carriedToReserve pastProfitsAvailable
      distribution) : False :=
  Bool.noConfusion (h.2.2.2 rfl)

/-- Boundaries on net profits of 400: a reserve of 100 allows 300 to be paid, 301 is too much,
and a reserve of 99 allows nothing. -/
theorem s33_boundaries :
    s33DistributionAllowed false false 400 100 0 300 ∧
    ¬ s33DistributionAllowed false false 400 100 0 301 ∧
    ¬ s33DistributionAllowed false false 400 99 0 0 ∧
    s33DistributionAllowed false false 400 100 50 350 ∧
    s33DistributionAllowed true true 400 100 0 300 := by
  decide

/-! ### Section 34 — contribution to a charitable purpose -/

def coop34Text : StatutoryText :=
  { act := "Co-operative Societies Act, 1912 (II of 1912)"
    citation := "Section 34"
    pdfFile := coopPdf
    pdfPage := 11
    verbatim := "Any registered society may, with the sanction of the Registrar, after one-fourth of the net profits in any year has been carried to a reserve fund, contribute an amount not exceeding ten per cent of the remaining net profits to any charitable purpose, as defined in section 2 of the Charitable Endowments Act, 1890 (VI of 1890)." }

/-- s. 34: with the Registrar's sanction, after the one-fourth reserve, and only to a charitable
purpose as defined in s. 2 of the Charitable Endowments Act, 1890 (`forCharitablePurpose`; that
definition is not quoted here and the caller decides it), a contribution of at most ten per cent
of the remaining net profits. -/
abbrev s34ContributionAllowed (registrarSanction forCharitablePurpose : Bool)
    (netProfit carriedToReserve contribution : Nat) : Prop :=
  registrarSanction = true ∧ forCharitablePurpose = true ∧ carriedToReserve ≤ netProfit ∧
  netProfit ≤ 4 * carriedToReserve ∧ 10 * contribution ≤ netProfit - carriedToReserve

/-- **s. 34 effective ceiling:** ten per cent of the remainder is at most 7.5 per cent
(three-fortieths) of the year's net profits. -/
theorem s34_contribution_at_most_three_fortieths
    {registrarSanction forCharitablePurpose : Bool} {netProfit carriedToReserve contribution : Nat}
    (h : s34ContributionAllowed registrarSanction forCharitablePurpose netProfit carriedToReserve
      contribution) :
    40 * contribution ≤ 3 * netProfit := by
  have h1 : 4 * (10 * contribution) ≤ 4 * (netProfit - carriedToReserve) :=
    Nat.mul_le_mul_left 4 h.2.2.2.2
  rw [← z_mul_assoc 4 10 contribution] at h1
  exact Nat.le_trans h1 (z_remainder_three_quarters h.2.2.1 h.2.2.2.1)

/-- Boundaries on net profits of 400 with the minimum reserve of 100: 30 may be given, 31 may
not; nothing may be given without the Registrar's sanction or for a non-charitable purpose. -/
theorem s34_boundaries :
    s34ContributionAllowed true true 400 100 30 ∧
    ¬ s34ContributionAllowed true true 400 100 31 ∧
    ¬ s34ContributionAllowed false true 400 100 30 ∧
    ¬ s34ContributionAllowed true false 400 100 30 ∧
    ¬ s34ContributionAllowed true true 400 99 1 := by
  decide

/-! ## Part II. Provincial Insolvency Act, 1920 -/

/-! ### Section 9 — conditions on which a creditor may petition -/

def pia9Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 9(1)"
    pdfFile := piaPdf
    pdfPage := 9
    verbatim := "(1) A creditor shall not be entitled to present in insolvency petition against a debtor unless | (a) the debt owing by the debtor to the creditor, or, if two or more creditors join in the petition, the aggregate amount of debts owing to such creditors, amounts to five hundred rupees, and (b) the debt is a liquidated sum payable either immediately or at some certain future time, and (c) the act of insolvency on which the petition is grounded has occurred within three months before the presentation of the petition." }

def pia9SecuredText : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 9(2)"
    pdfFile := piaPdf
    pdfPage := 9
    verbatim := "If the petitioning creditor is a secured creditor, he shall in his petition either state that he is willing to relinquish his security for the benefit of the creditors in the event of the debtor being adjudged insolvent, or give an estimate of the value of the security. In the latter case, he may be admitted as a petitioning creditor to the extent of the balance of the debt due to him after deducting the value so estimated in the same way as if the were an unsecured creditor." }

/-- s. 9(1)(a): five hundred rupees, in paise. -/
def s9MinimumDebtPaise : Nat := 500 * 100

/-- s. 9(2): the amount for which a secured creditor counts as a petitioning creditor. -/
def s9SecuredCreditorDebt (relinquishesSecurity : Bool) (debtPaise securityEstimatePaise : Nat) :
    Nat :=
  match relinquishesSecurity with
  | true => debtPaise
  | false => debtPaise - securityEstimatePaise

structure CreditorPetition where
  /-- One entry per petitioning creditor, in paise. For a secured creditor the entry is the
  amount for which s. 9(2) admits him: the whole debt if he states he will relinquish the
  security, otherwise the balance after deducting his estimate of its value
  (`s9SecuredCreditorDebt`). -/
  debtsPaise : List Nat
  /-- s. 9(1)(b): the debt is a liquidated sum. -/
  liquidatedSum : Bool
  /-- s. 9(1)(b): the debt is payable either immediately or at some certain future time. -/
  presentlyOrCertainlyPayable : Bool
  actOfInsolvency : CalDate
  presented : CalDate

/-- s. 9(1): all three conditions. "amounts to five hundred rupees" is read as "at least";
clause (b) needs BOTH a liquidated sum AND payability immediately or at a certain future time. -/
abbrev s9CreditorMayPetition (p : CreditorPetition) : Prop :=
  s9MinimumDebtPaise ≤ total p.debtsPaise ∧ p.liquidatedSum = true ∧
  p.presentlyOrCertainlyPayable = true ∧
  withinMonthsAfter 3 p.actOfInsolvency p.presented

/-- **s. 9(1)(a):** no creditor petition lies on aggregate debts below Rs. 500. -/
theorem s9_no_petition_below_five_hundred (p : CreditorPetition)
    (hlow : total p.debtsPaise < 50000) : ¬ s9CreditorMayPetition p :=
  fun h => Nat.not_le_of_gt hlow h.1

/-- **s. 9(1)(a) aggregation:** two creditors owed Rs. 250 each may petition together though
neither may petition alone. -/
theorem s9_joint_creditors_aggregate :
    s9CreditorMayPetition ⟨[25000, 25000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 2, 1⟩⟩ ∧
    ¬ s9CreditorMayPetition ⟨[25000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 2, 1⟩⟩ := by
  decide

/-- **s. 9(1)(b)–(c) boundaries:** an unliquidated claim fails; a liquidated sum that is not
payable immediately or at a certain future time fails; a petition on the corresponding day three
months after the act of insolvency is in time and one a day later is not. -/
theorem s9_boundaries :
    s9CreditorMayPetition ⟨[50000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 4, 15⟩⟩ ∧
    ¬ s9CreditorMayPetition ⟨[50000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 4, 16⟩⟩ ∧
    ¬ s9CreditorMayPetition ⟨[49999], true, true, ⟨2024, 1, 15⟩, ⟨2024, 4, 15⟩⟩ ∧
    ¬ s9CreditorMayPetition ⟨[50000], false, true, ⟨2024, 1, 15⟩, ⟨2024, 4, 15⟩⟩ ∧
    ¬ s9CreditorMayPetition ⟨[50000], true, false, ⟨2024, 1, 15⟩, ⟨2024, 4, 15⟩⟩ := by
  decide

/-- **s. 9(2) feeds s. 9(1)(a):** a secured creditor owed Rs. 800 who values his security at
Rs. 400 is admitted for only Rs. 400 and cannot petition alone; relinquishing the security lets
him petition on the whole Rs. 800. -/
theorem s9_secured_creditor_net_debt_threshold :
    ¬ s9CreditorMayPetition
      ⟨[s9SecuredCreditorDebt false 80000 40000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 2, 1⟩⟩ ∧
    s9CreditorMayPetition
      ⟨[s9SecuredCreditorDebt true 80000 40000], true, true, ⟨2024, 1, 15⟩, ⟨2024, 2, 1⟩⟩ := by
  decide

/-- **s. 9(2):** a secured creditor never counts for more than the debt, and valuing the
security can take the creditor below the Rs. 500 threshold that relinquishing would meet. -/
theorem s9_secured_creditor (relinquishes : Bool) (debtPaise securityEstimatePaise : Nat) :
    s9SecuredCreditorDebt relinquishes debtPaise securityEstimatePaise ≤ debtPaise ∧
    s9SecuredCreditorDebt true 80000 40000 = 80000 ∧
    s9SecuredCreditorDebt false 80000 40000 = 40000 := by
  refine ⟨?_, rfl, rfl⟩
  cases relinquishes
  · exact Nat.sub_le debtPaise securityEstimatePaise
  · exact Nat.le_refl debtPaise

/-! ### Section 10 — conditions on which a debtor may petition -/

def pia10Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 10(1)"
    pdfFile := piaPdf
    pdfPage := 9
    verbatim := "(1) A debtor shall not be entitled to present an insolvency petition, unless he is unable to pay his debts and | (a) his debts amount to five hundred rupees; or (b) he is under arrest or imprisonment in execution of the decree of any Court for the payment of money ; or (c) an order of attachment in execution of such a decree has been made, and is subsisting, against his property." }

def pia10LeaveText : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 10(2)"
    pdfFile := piaPdf
    pdfPage := 9
    verbatim := "has been annulled, owing to his failure to apply, or to prosecute an application for his discharge, shall not be entitled to present an insolvency petition without the leave of the Court by which the order of adjudication was annulled." }

/-- s. 10(1)(a): five hundred rupees, in paise — the unamended base text. In the Punjab a new
clause (aa) is inserted after clause (a) by the Punjab Relief of Indebtedness Act, 1934 (PDF p. 9
n. 1); that provincial clause is not modelled. -/
def s10MinimumDebtPaise : Nat := 500 * 100

structure DebtorPetition where
  unableToPayDebts : Bool
  debtsPaise : Nat
  /-- s. 10(1)(b): THIS debtor is under arrest or imprisonment in execution of the decree of any
  Court for the payment of money (not arrest or custody on any other footing). -/
  underArrestOrImprisonment : Bool
  /-- s. 10(1)(c): an order of attachment in execution of such a money decree has been made, and
  is subsisting, against THIS debtor's property. -/
  attachmentSubsisting : Bool
  earlierAdjudicationAnnulledForDischargeDefault : Bool
  leaveOfAnnullingCourt : Bool

/-- s. 10 (unamended base text): inability to pay is always required; clauses (a)–(c) are
alternatives; a debtor whose earlier adjudication was annulled for a discharge default needs
leave. The s. 10(2) conditions on which the Court may grant leave are not modelled. -/
abbrev s10DebtorMayPetition (p : DebtorPetition) : Prop :=
  p.unableToPayDebts = true ∧
  (s10MinimumDebtPaise ≤ p.debtsPaise ∨ p.underArrestOrImprisonment = true ∨
    p.attachmentSubsisting = true) ∧
  (p.earlierAdjudicationAnnulledForDischargeDefault = true → p.leaveOfAnnullingCourt = true)

/-- **s. 10(1):** a debtor owing less than Rs. 500 may petition only when under arrest or
imprisonment, or under a subsisting attachment, in execution of a money decree. -/
theorem s10_small_debtor_needs_arrest_or_attachment (p : DebtorPetition)
    (hlow : p.debtsPaise < 50000) (h : s10DebtorMayPetition p) :
    p.underArrestOrImprisonment = true ∨ p.attachmentSubsisting = true := by
  cases h.2.1 with
  | inl hdebt => exact absurd hdebt (Nat.not_le_of_gt hlow)
  | inr hrest => exact hrest

/-- **ss. 9 and 10 compared:** the Rs. 500 figure is the same, but only the debtor has a way
round it — a debtor owing one rupee who is under arrest may petition, while no creditor may
petition for less than Rs. 500. -/
theorem s10_debtor_has_bypass_creditor_has_none :
    s10MinimumDebtPaise = s9MinimumDebtPaise ∧
    s10DebtorMayPetition ⟨true, 100, true, false, false, false⟩ ∧
    (∀ p : CreditorPetition, total p.debtsPaise < 50000 → ¬ s9CreditorMayPetition p) :=
  ⟨rfl, by decide, s9_no_petition_below_five_hundred⟩

/-- Boundaries: Rs. 500 suffices and one paisa less does not; ability to pay bars the petition;
the earlier annulment bars it without leave. -/
theorem s10_boundaries :
    s10DebtorMayPetition ⟨true, 50000, false, false, false, false⟩ ∧
    ¬ s10DebtorMayPetition ⟨true, 49999, false, false, false, false⟩ ∧
    s10DebtorMayPetition ⟨true, 0, false, true, false, false⟩ ∧
    ¬ s10DebtorMayPetition ⟨false, 9000000, true, true, false, false⟩ ∧
    ¬ s10DebtorMayPetition ⟨true, 50000, false, false, true, false⟩ ∧
    s10DebtorMayPetition ⟨true, 50000, false, false, true, true⟩ := by
  decide

/-! ### Sections 53 and 54 — avoidance of voluntary transfers and of preferences -/

def pia53Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 53"
    pdfFile := piaPdf
    pdfPage := 21
    verbatim := "Any transfer of property not being a transfer made before and in consideration of marriage or made in favour of a purchaser or incumbrancer in good faith and for valuable consideration shall, if the transferor is adjudged insolent on a petition presented within two years after the date of the transfer, be voidable as against the receiver and may be annulled by the Court." }

def pia54Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 54(1)"
    pdfFile := piaPdf
    pdfPage := 21
    verbatim := "(1) Every transfer of property, every payment made, every obligation incurred, and every judicial proceeding taken or suffered by any person unable to pay his debt as they become due from his own money in favour of any creditor, with a view of giving that creditor a preference over the other creditors, shall, if such person is adjudged insolvent on a petition presented within three months after the date thereof, be deemed fraudulent and void as against the receiver, and shall be annulled by the Court." }

structure Transfer where
  date : CalDate
  beforeAndInConsiderationOfMarriage : Bool
  toGoodFaithPurchaserOrIncumbrancerForValue : Bool

/-- s. 53: a transfer outside the two exceptions is voidable against the receiver when the
transferor is adjudged insolvent on a petition presented within two years after it. -/
abbrev s53Voidable (t : Transfer) (adjudgedInsolvent : Bool) (petitionPresented : CalDate) :
    Prop :=
  t.beforeAndInConsiderationOfMarriage = false ∧
  t.toGoodFaithPurchaserOrIncumbrancerForValue = false ∧ adjudgedInsolvent = true ∧
  withinMonthsAfter (2 * 12) t.date petitionPresented

structure Preference where
  date : CalDate
  debtorUnableToPayDebtsAsDue : Bool
  inFavourOfCreditor : Bool
  withViewToPrefer : Bool

/-- s. 54(1): a preference is void against the receiver when the debtor is adjudged insolvent on
a petition presented within three months after it. -/
abbrev s54Void (p : Preference) (adjudgedInsolvent : Bool) (petitionPresented : CalDate) : Prop :=
  p.debtorUnableToPayDebtsAsDue = true ∧ p.inFavourOfCreditor = true ∧
  p.withViewToPrefer = true ∧ adjudgedInsolvent = true ∧
  withinMonthsAfter 3 p.date petitionPresented

/-- **ss. 53–54 windows nest:** every petition inside the three-month preference window is also
inside the two-year voluntary-transfer window measured from the same date. -/
theorem s54_window_inside_s53_window {d petition : CalDate}
    (h : withinMonthsAfter 3 d petition) : withinMonthsAfter (2 * 12) d petition :=
  withinMonthsAfter_mono (by decide) h

/-- **s. 53 exceptions:** a marriage settlement or a good-faith purchase for value is never
voidable under s. 53, however soon the petition follows. -/
theorem s53_exceptions (t : Transfer) (adjudged : Bool) (petition : CalDate)
    (hex : t.beforeAndInConsiderationOfMarriage = true ∨
      t.toGoodFaithPurchaserOrIncumbrancerForValue = true) :
    ¬ s53Voidable t adjudged petition := by
  intro h
  cases hex with
  | inl hm => rw [h.1] at hm; exact Bool.noConfusion hm
  | inr hg => rw [h.2.1] at hg; exact Bool.noConfusion hg

/-- **s. 9(1)(c) and s. 54 fit together:** when a creditor's petition is in time and is grounded
on a preference as the act of insolvency, that petition is always early enough for the
preference to be void under s. 54 if adjudication follows. -/
theorem s9_petition_grounded_on_preference_avoids_it (p : CreditorPetition) (pref : Preference)
    (hp : s9CreditorMayPetition p) (hdate : pref.date = p.actOfInsolvency)
    (hu : pref.debtorUnableToPayDebtsAsDue = true) (hc : pref.inFavourOfCreditor = true)
    (hv : pref.withViewToPrefer = true) : s54Void pref true p.presented := by
  refine ⟨hu, hc, hv, rfl, ?_⟩
  rw [hdate]
  exact hp.2.2.2

/-- s. 53 boundaries: the corresponding day two years on is in time and the next day is not;
without adjudication nothing is voidable. -/
theorem s53_boundaries :
    s53Voidable ⟨⟨2020, 3, 15⟩, false, false⟩ true ⟨2022, 3, 15⟩ ∧
    ¬ s53Voidable ⟨⟨2020, 3, 15⟩, false, false⟩ true ⟨2022, 3, 16⟩ ∧
    ¬ s53Voidable ⟨⟨2020, 3, 15⟩, false, false⟩ false ⟨2020, 4, 1⟩ := by
  decide

/-- s. 54 boundaries: the corresponding day three months on is in time and the next day is not;
without a view to prefer nothing is void. -/
theorem s54_boundaries :
    s54Void ⟨⟨2024, 1, 15⟩, true, true, true⟩ true ⟨2024, 4, 15⟩ ∧
    ¬ s54Void ⟨⟨2024, 1, 15⟩, true, true, true⟩ true ⟨2024, 4, 16⟩ ∧
    ¬ s54Void ⟨⟨2024, 1, 15⟩, true, true, false⟩ true ⟨2024, 2, 1⟩ := by
  decide

/-- **s. 53 reaches where s. 54 cannot:** a gift made six months before the petition is caught
by s. 53 although a preference of that date is beyond s. 54. -/
theorem s53_reaches_beyond_s54 :
    s53Voidable ⟨⟨2024, 1, 15⟩, false, false⟩ true ⟨2024, 7, 15⟩ ∧
    ¬ s54Void ⟨⟨2024, 1, 15⟩, true, true, true⟩ true ⟨2024, 7, 15⟩ := by
  decide

/-! ### Section 61(1)(b) — priority of wages -/

def pia61Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 61(1)(b)"
    pdfFile := piaPdf
    pdfPage := 24
    verbatim := "all salary or wages, not exceeding twenty rupees in all, of any clerk, servant or labourer in respect of services rendered to the insolvent during four months before the date of the presentation of the petition." }

/-- s. 61(1)(b): twenty rupees, in paise. -/
def s61WagePriorityCapPaise : Nat := 20 * 100

/-- s. 61(1)(b): the part of a clerk's, servant's or labourer's wages for the four months before
the petition that is paid in priority; the rest ranks as an ordinary debt. -/
def s61PriorityWagesPaise (wagesForFourMonthsPaise : Nat) : Nat :=
  min wagesForFourMonthsPaise s61WagePriorityCapPaise

/-- **s. 61(1)(b):** the priority never exceeds Rs. 20 nor the wages actually due. -/
theorem s61_priority_wages_capped (wages : Nat) :
    s61PriorityWagesPaise wages ≤ 2000 ∧ s61PriorityWagesPaise wages ≤ wages :=
  ⟨z_min_le_right wages s61WagePriorityCapPaise, z_min_le_left wages s61WagePriorityCapPaise⟩

theorem s61_priority_wage_examples :
    s61PriorityWagesPaise 1500 = 1500 ∧ s61PriorityWagesPaise 2000 = 2000 ∧
    s61PriorityWagesPaise 90000 = 2000 := by
  decide

/-! ### Section 74 — summary administration -/

def pia74Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 74"
    pdfFile := piaPdf
    pdfPage := 28
    verbatim := "if the Court is satisfied by affidavit or otherwise that the property of the debtor is not likely to exceed in value five hundred rupees | (v) the debtor shall apply for his discharge within six months from the date of adjudication; and" }

/-- s. 74: five hundred rupees, in paise — the unamended base text. PDF p. 28 n. 1: "In Punjab
read 'two thousand rupees'" (Punjab Relief of Indebtedness Act, 1934, s. 4); that provincial
figure is not modelled. -/
def s74SummaryLimitPaise : Nat := 500 * 100

/-- s. 74: the Court may order summary administration when the debtor's property is not likely
to exceed Rs. 500 in value. -/
abbrev s74SummaryAdministrationAvailable (likelyPropertyValuePaise : Nat) : Prop :=
  likelyPropertyValuePaise ≤ s74SummaryLimitPaise

/-- s. 74(v): in a summary administration the debtor applies for discharge within six months
from the date of adjudication. -/
abbrev s74DischargeApplicationInTime (adjudication application : CalDate) : Prop :=
  withinMonthsAfter 6 adjudication application

theorem s74_boundaries :
    s74SummaryAdministrationAvailable 50000 ∧ ¬ s74SummaryAdministrationAvailable 50001 ∧
    s74DischargeApplicationInTime ⟨2024, 1, 15⟩ ⟨2024, 7, 15⟩ ∧
    ¬ s74DischargeApplicationInTime ⟨2024, 1, 15⟩ ⟨2024, 7, 16⟩ := by
  decide

/-! ### Sections 75(4) and 78(1) — appeal periods -/

def pia75Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 75(4)"
    pdfFile := piaPdf
    pdfPage := 29
    verbatim := "The periods of limitation for appeals to the District Court and to the High Court under this section shall be thirty days and ninety days, respectively." }

def pia78Text : StatutoryText :=
  { act := "Provincial Insolvency Act, 1920 (V of 1920)"
    citation := "Section 78(1)"
    pdfFile := piaPdf
    pdfPage := 29
    verbatim := "The provisions of sections 5 and 12 of the Limitation Act, 1908 (IX of 1908), shall apply to appeals and applications under this Act, and for the purpose of the said section 12, a decision under section 4 shall be deemed to be a decree." }

inductive S75Forum where
  | districtCourt
  | highCourt
  deriving DecidableEq, Repr

/-- s. 75(4): period of limitation for the appeal, in days. -/
def s75AppealDays : S75Forum → Nat
  | .districtCourt => 30
  | .highCourt => 90

/-- s. 75(4): the ordinary, unadjusted statutory clock — days elapsed since the order, with no
Limitation Act adjustment at all. -/
abbrev s75OrdinaryClockMet (forum : S75Forum) (daysElapsed : Nat) : Prop :=
  daysElapsed ≤ s75AppealDays forum

/-- ss. 75(4) and 78(1): the appeal is in time if the days elapsed, less the time the CALLER
computes as excluded under s. 12 of the Limitation Act (made applicable by s. 78(1)), are within
the period, or if the Court has in its discretion condoned the delay under s. 5 of that Act
(`delayCondoned` records that outcome; the model does not decide sufficient cause). Limitation Act
s. 4 (Court closed on the last day) is not modelled. -/
abbrev s75AppealInTime (forum : S75Forum) (daysElapsed excludedDays : Nat)
    (delayCondoned : Bool) : Prop :=
  daysElapsed - excludedDays ≤ s75AppealDays forum ∨ delayCondoned = true

/-- The ordinary clock is the special case with nothing excluded and no condonation. -/
theorem s75_ordinary_clock_is_unadjusted_case (forum : S75Forum) (daysElapsed : Nat)
    (h : s75OrdinaryClockMet forum daysElapsed) : s75AppealInTime forum daysElapsed 0 false :=
  Or.inl h

/-- **s. 75(4):** the High Court period is exactly three times the District Court period. -/
theorem s75_high_court_period_is_triple :
    s75AppealDays .highCourt = 3 * s75AppealDays .districtCourt := rfl

/-- **s. 75(4):** a day-count in time for the District Court is in time for the High Court. -/
theorem s75_district_time_implies_high_court_time {daysElapsed excludedDays : Nat}
    {delayCondoned : Bool}
    (h : s75AppealInTime .districtCourt daysElapsed excludedDays delayCondoned) :
    s75AppealInTime .highCourt daysElapsed excludedDays delayCondoned := by
  cases h with
  | inl hd => exact Or.inl (Nat.le_trans hd (by decide))
  | inr hc => exact Or.inr hc

theorem s75_boundaries :
    s75AppealInTime .districtCourt 30 0 false ∧ ¬ s75AppealInTime .districtCourt 31 0 false ∧
    s75AppealInTime .districtCourt 35 5 false ∧ s75AppealInTime .districtCourt 200 0 true ∧
    s75AppealInTime .highCourt 90 0 false ∧ ¬ s75AppealInTime .highCourt 91 0 false := by
  decide

/-! ## Part III. Charitable and Religious Trusts Act, 1920 -/

/-! ### Section 3, proviso — how far back accounts may be reached -/

def crt3Text : StatutoryText :=
  { act := "Charitable and Religious Trusts Act, 1920 (XIV of 1920)"
    citation := "Section 3, proviso"
    pdfFile := crtPdf
    pdfPage := 3
    verbatim := "(2) directing that the accounts of the trust shall be examined and audited: Provided that no person shall apply for any such direction in respect of accounts relating to a period more than three years prior to the date of the petition." }

/-- s. 3 proviso: an examination-and-audit direction may be sought only for accounts whose
period begins no more than three years before the date of the petition. -/
abbrev crt3AccountsWithinReach (accountsPeriodStart petition : CalDate) : Prop :=
  withinMonthsAfter (3 * 12) accountsPeriodStart petition

/-- Boundaries: accounts beginning on the corresponding day three years back are within reach;
accounts beginning a day earlier are not. -/
theorem crt3_boundaries :
    crt3AccountsWithinReach ⟨2021, 6, 10⟩ ⟨2024, 6, 10⟩ ∧
    ¬ crt3AccountsWithinReach ⟨2021, 6, 9⟩ ⟨2024, 6, 10⟩ ∧
    crt3AccountsWithinReach ⟨2024, 1, 1⟩ ⟨2024, 6, 10⟩ := by
  decide

/-! ### Section 5(3)–(5) — stay while the trust is disputed by suit -/

def crt5Text : StatutoryText :=
  { act := "Charitable and Religious Trusts Act, 1920 (XIV of 1920)"
    citation := "Section 5(3)–(5)"
    pdfFile := crtPdf
    pdfPage := 3
    verbatim := "(3) If any person appears at the hearing of the petition and either denies the existence of the trust or denies that it is a trust to which this Act applies, and undertakes to institute within three months a suit for a declaration to that effect and for any other appropriate relief, the Court shall order a stay of the proceedings and, if such suit is so instituted, shall continue the stay, until the suit is finally decided. (4) If no such undertaking is given, or if after the expiry of the three months no such suit has been instituted, the Court shall itself decide the question. | Provided that, where a suit has been instituted in accordance with the provisions of sub-section (3), no order shall be passed by the Court which conflicts with the final decision therein." }

inductive Crt5Course where
  /-- `today` is earlier than the undertaking: no s. 5(3) stay has begun yet, and this is NOT
  the post-deadline expiry of s. 5(4). -/
  | beforeUndertaking
  | courtDecidesQuestion
  | proceedingsStayed
  | stayContinuesUntilSuitDecided
  /-- The suit was so instituted and has been finally decided: the stay is over, and under the
  s. 5(5) proviso no order may conflict with the final decision. -/
  | stayEndedSuitFinallyDecided
  deriving DecidableEq, Repr

/-- s. 5(3)–(5), as things stand on `today`. The three months are reckoned from the day of the
undertaking. Chronology is enforced: a day before the undertaking is `beforeUndertaking`; a suit
counts as "so instituted" only if it was filed on or after the undertaking, within the three
months, AND on or before `today` (a stay never continues on the strength of a suit not yet
filed); once that suit is finally decided (`suitFinallyDecided`) the stay ends. Until a timely
suit is filed the original stay runs to the end of the three months; after that, with no timely
suit, the Court itself decides. -/
def crt5Course (undertakingGivenOn suitInstitutedOn : Option CalDate) (suitFinallyDecided : Bool)
    (today : CalDate) : Crt5Course :=
  match undertakingGivenOn with
  | none => .courtDecidesQuestion
  | some u =>
    if onOrBefore u today then
      match suitInstitutedOn with
      | some s =>
        if withinMonthsAfter 3 u s ∧ onOrBefore s today then
          match suitFinallyDecided with
          | true => .stayEndedSuitFinallyDecided
          | false => .stayContinuesUntilSuitDecided
        else if withinMonthsAfter 3 u today then .proceedingsStayed else .courtDecidesQuestion
      | none => if withinMonthsAfter 3 u today then .proceedingsStayed else .courtDecidesQuestion
    else .beforeUndertaking

/-- **s. 5(4):** with no undertaking the Court itself decides the question. -/
theorem crt5_no_undertaking_court_decides (suit : Option CalDate) (decided : Bool)
    (today : CalDate) : crt5Course none suit decided today = .courtDecidesQuestion := rfl

/-- **s. 5(3):** a suit instituted within the three months continues the stay, on every day from
its filing, until the suit is finally decided. -/
theorem crt5_timely_suit_continues_stay {u s today : CalDate} (hu : onOrBefore u today)
    (h : withinMonthsAfter 3 u s) (hs : onOrBefore s today) :
    crt5Course (some u) (some s) false today = .stayContinuesUntilSuitDecided :=
  (if_pos hu).trans ((if_pos (⟨h, hs⟩ : withinMonthsAfter 3 u s ∧ onOrBefore s today)).trans rfl)

/-- **s. 5(3) "until the suit is finally decided":** once that suit is finally decided the stay
ends. -/
theorem crt5_stay_ends_when_suit_finally_decided {u s today : CalDate} (hu : onOrBefore u today)
    (h : withinMonthsAfter 3 u s) (hs : onOrBefore s today) :
    crt5Course (some u) (some s) true today = .stayEndedSuitFinallyDecided :=
  (if_pos hu).trans ((if_pos (⟨h, hs⟩ : withinMonthsAfter 3 u s ∧ onOrBefore s today)).trans rfl)

/-- **s. 5(4):** on a day on or after the undertaking, once the three months have expired with no
suit, the Court itself decides. -/
theorem crt5_expiry_without_suit_court_decides {u today : CalDate} (decided : Bool)
    (hu : onOrBefore u today) (h : ¬ withinMonthsAfter 3 u today) :
    crt5Course (some u) none decided today = .courtDecidesQuestion :=
  (if_pos hu).trans (if_neg h)

/-- **Chronology:** a date before the undertaking is never treated as the s. 5(4) expiry; it is
`beforeUndertaking`, whatever the suit facts. -/
theorem crt5_pre_undertaking_date_not_expiry {u today : CalDate} (suit : Option CalDate)
    (decided : Bool) (h : ¬ onOrBefore u today) :
    crt5Course (some u) suit decided today = .beforeUndertaking :=
  if_neg h

theorem crt5_boundaries :
    crt5Course (some ⟨2024, 1, 15⟩) none false ⟨2024, 4, 15⟩ = .proceedingsStayed ∧
    crt5Course (some ⟨2024, 1, 15⟩) none false ⟨2024, 4, 16⟩ = .courtDecidesQuestion ∧
    crt5Course (some ⟨2024, 1, 15⟩) none false ⟨2024, 1, 14⟩ = .beforeUndertaking ∧
    crt5Course (some ⟨2024, 1, 15⟩) (some ⟨2024, 4, 15⟩) false ⟨2025, 1, 1⟩ =
      .stayContinuesUntilSuitDecided ∧
    crt5Course (some ⟨2024, 1, 15⟩) (some ⟨2024, 4, 15⟩) true ⟨2025, 1, 1⟩ =
      .stayEndedSuitFinallyDecided ∧
    crt5Course (some ⟨2024, 1, 15⟩) (some ⟨2024, 4, 15⟩) false ⟨2024, 3, 1⟩ =
      .proceedingsStayed ∧
    crt5Course (some ⟨2024, 1, 15⟩) (some ⟨2024, 4, 16⟩) false ⟨2025, 1, 1⟩ =
      .courtDecidesQuestion := by
  decide

/-! ### Section 12 — appeal -/

def crt12Text : StatutoryText :=
  { act := "Charitable and Religious Trusts Act, 1920 (XIV of 1920)"
    citation := "Section 12"
    pdfFile := crtPdf
    pdfPage := 5
    verbatim := "Any person aggrieved by an order passed, or direction given under this Act, may, within ninety days of the date of such order or direction prefer an appeal to the High Court." }

/-- s. 12: days within which the appeal to the High Court is preferred. -/
def crt12AppealDays : Nat := 90

/-- s. 12: the ordinary, unadjusted statutory clock in days after the order or direction. The
Act does not itself apply Limitation Act ss. 5 or 12 (contrast PIA s. 78(1)); any adjustment
under the Limitation Act, 1908 (s. 4 Court closed on the last day; s. 12 exclusions through
s. 29(2)(a)) is outside the quoted text and not modelled. -/
abbrev crt12AppealInTime (daysAfterOrder : Nat) : Prop :=
  daysAfterOrder ≤ crt12AppealDays

/-- **s. 12:** ninety days, the same period the Provincial Insolvency Act of the same year gives
for its High Court appeal. -/
theorem crt12_appeal_period :
    crt12AppealInTime 90 ∧ ¬ crt12AppealInTime 91 ∧
    crt12AppealDays = s75AppealDays .highCourt := by
  decide

/-! ## Part IV. Carriage of Goods by Sea Act, 1925 — Schedule (Rules relating to bills of lading) -/

/-! ### Article III, rule 6 — notice of loss or damage and the one-year suit bar -/

def cogsaIII6NoticeText : StatutoryText :=
  { act := "Carriage of Goods by Sea Act, 1925 (XXVI of 1925)"
    citation := "Schedule, Article III, rule 6 (notice)"
    pdfFile := cogsaPdf
    pdfPage := 5
    verbatim := "Unless notice of loss or damage and the general nature of such loss or damage be given in writing to the carrier or his agent at the port of discharge before or at the time of the removal of the goods into the custody of the person entitled to delivery thereof under the contract of carriage, or, if the loss or damage b not apparent, within three days, such removal shall be prima facie evidence of the delivery by the carrier of the goods as described in the bill of lading. The notice in writing need not be given if the state of the goods has at the time of their receipt been the subject of joint survey or inspection." }

def cogsaIII6SuitText : StatutoryText :=
  { act := "Carriage of Goods by Sea Act, 1925 (XXVI of 1925)"
    citation := "Schedule, Article III, rule 6 (suit)"
    pdfFile := cogsaPdf
    pdfPage := 5
    verbatim := "In any event the carrier and the ship shall be discharged from all liability in respect of loss or damage unless suit is brought within one year after delivery of the goods or the date when the goods should have been delivered." }

/-- Art. III r. 6: when notice IN WRITING of the loss or damage and its general nature was given
TO THE CARRIER OR HIS AGENT AT THE PORT OF DISCHARGE. Oral notice, or notice to anyone else,
is `notGiven`. -/
inductive R6Notice where
  | notGiven
  | beforeOrAtRemoval
  | daysAfterRemoval (days : Nat)
  deriving Repr

/-- Art. III r. 6: days allowed for notice when the loss or damage is not apparent. -/
def r6HiddenDamageNoticeDays : Nat := 3

/-- Art. III r. 6: written notice is in time before or at removal, or — only where the loss or
damage is not apparent — within three days. -/
def r6NoticeInTime (lossApparent : Bool) : R6Notice → Bool
  | .notGiven => false
  | .beforeOrAtRemoval => true
  | .daysAfterRemoval d => !lossApparent && decide (d ≤ r6HiddenDamageNoticeDays)

/-- Art. III r. 6: without timely notice (and without a joint survey or inspection) removal is
prima facie evidence that the carrier delivered the goods as described in the bill of lading.
`jointSurvey` means the state of the goods has, AT THE TIME OF THEIR RECEIPT, been the subject of
joint survey or inspection; a survey at any other time does not count. -/
def r6RemovalIsPrimaFacieEvidence (lossApparent jointSurvey : Bool) (notice : R6Notice) : Bool :=
  !jointSurvey && !r6NoticeInTime lossApparent notice

/-- Art. III r. 6: suit brought within one year after delivery or the date when the goods should
have been delivered (and not before that date). -/
abbrev r6SuitInTime (deliveryOrDueDate suit : CalDate) : Prop :=
  withinMonthsAfter 12 deliveryOrDueDate suit

/-- Art. III r. 6: the one year has EXPIRED by `suit` — `suit` falls after the corresponding day
one year on. A suit date before delivery (or the due date) is not an expiry; this is checked
separately so that a pre-delivery date is never treated as extinguished. -/
abbrev r6YearExpired (deliveryOrDueDate suit : CalDate) : Prop :=
  deliveryOrDueDate.monthIndex + 12 < suit.monthIndex ∨
  (suit.monthIndex = deliveryOrDueDate.monthIndex + 12 ∧ deliveryOrDueDate.day < suit.day)

/-- A suit in time is never after the year's expiry. -/
theorem r6_in_time_not_expired {d s : CalDate} (h : r6SuitInTime d s) : ¬ r6YearExpired d s := by
  intro hx
  cases h.2 with
  | inl hlt =>
    cases hx with
    | inl hgt => exact Nat.lt_asymm hlt hgt
    | inr heq => exact Nat.lt_irrefl _ (heq.1 ▸ hlt)
  | inr heq =>
    cases hx with
    | inl hgt => exact Nat.lt_irrefl _ (heq.1 ▸ hgt)
    | inr heq2 => exact Nat.not_le_of_gt heq2.2 heq.2

structure R6Position where
  removalIsPrimaFacieEvidenceOfDelivery : Bool
  carrierAndShipDischarged : Bool
  deriving Repr

/-- Art. III r. 6: the claimant's position on a suit brought on `suit`. The carrier and the ship
are discharged only when the year has expired (`r6YearExpired`); a suit dated before delivery or
the due date is premature but not extinguished. -/
def r6Position (lossApparent jointSurvey : Bool) (notice : R6Notice)
    (deliveryOrDueDate suit : CalDate) : R6Position :=
  { removalIsPrimaFacieEvidenceOfDelivery :=
      r6RemovalIsPrimaFacieEvidence lossApparent jointSurvey notice
    carrierAndShipDischarged := decide (r6YearExpired deliveryOrDueDate suit) }

/-- **Art. III r. 6:** for damage that is not apparent, notice `d` days after removal is in time
exactly when `d ≤ 3`. -/
theorem r6_hidden_damage_notice_window (d : Nat) :
    r6NoticeInTime false (.daysAfterRemoval d) = decide (d ≤ 3) := rfl

/-- **Art. III r. 6:** for apparent damage no notice after removal is in time. -/
theorem r6_apparent_damage_needs_notice_at_removal (d : Nat) :
    r6NoticeInTime true (.daysAfterRemoval d) = false := rfl

/-- **Art. III r. 6:** after a joint survey or inspection the want of notice raises no
presumption. -/
theorem r6_joint_survey_dispenses_with_notice (lossApparent : Bool) (notice : R6Notice) :
    r6RemovalIsPrimaFacieEvidence lossApparent true notice = false := rfl

/-- **Missed notice only shifts evidence:** whatever happened about notice, a suit brought within
the year leaves the carrier and the ship undischarged. -/
theorem r6_missed_notice_does_not_discharge (lossApparent jointSurvey : Bool) (notice : R6Notice)
    {deliveryOrDueDate suit : CalDate} (h : r6SuitInTime deliveryOrDueDate suit) :
    (r6Position lossApparent jointSurvey notice deliveryOrDueDate suit).carrierAndShipDischarged
      = false :=
  decide_eq_false (r6_in_time_not_expired h)

/-- **The one-year bar applies "in any event":** a suit brought after the year has expired finds
the carrier and the ship discharged even where notice was perfect or a joint survey was held. -/
theorem r6_one_year_bar_in_any_event (lossApparent jointSurvey : Bool) (notice : R6Notice)
    {deliveryOrDueDate suit : CalDate} (h : r6YearExpired deliveryOrDueDate suit) :
    (r6Position lossApparent jointSurvey notice deliveryOrDueDate suit).carrierAndShipDischarged
      = true :=
  decide_eq_true h

/-- **Chronology:** a suit date before delivery (or the due date) is not in time under the rule's
window, yet it is NOT treated as extinguished by the one-year expiry. -/
theorem r6_pre_delivery_date_not_extinguished (lossApparent jointSurvey : Bool)
    (notice : R6Notice) :
    ¬ r6SuitInTime ⟨2024, 5, 20⟩ ⟨2024, 5, 19⟩ ∧
    R6Position.carrierAndShipDischarged
      (r6Position lossApparent jointSurvey notice ⟨2024, 5, 20⟩ ⟨2024, 5, 19⟩) = false :=
  ⟨by decide, rfl⟩

theorem r6_boundaries :
    r6NoticeInTime false (.daysAfterRemoval 3) = true ∧
    r6NoticeInTime false (.daysAfterRemoval 4) = false ∧
    r6RemovalIsPrimaFacieEvidence true false (.daysAfterRemoval 1) = true ∧
    r6RemovalIsPrimaFacieEvidence false false .notGiven = true ∧
    r6RemovalIsPrimaFacieEvidence false false .beforeOrAtRemoval = false ∧
    r6SuitInTime ⟨2024, 5, 20⟩ ⟨2025, 5, 20⟩ ∧ ¬ r6SuitInTime ⟨2024, 5, 20⟩ ⟨2025, 5, 21⟩ ∧
    ¬ r6YearExpired ⟨2024, 5, 20⟩ ⟨2025, 5, 20⟩ ∧ r6YearExpired ⟨2024, 5, 20⟩ ⟨2025, 5, 21⟩ ∧
    ¬ r6YearExpired ⟨2024, 5, 20⟩ ⟨2024, 5, 19⟩ := by
  decide

/-! ### Article IV, rule 5 — limit of liability per package or unit -/

def cogsaIV5Text : StatutoryText :=
  { act := "Carriage of Goods by Sea Act, 1925 (XXVI of 1925)"
    citation := "Schedule, Article IV, rule 5"
    pdfFile := cogsaPdf
    pdfPage := 7
    verbatim := "Neither the carrier nor the ship shall in any event be or become liable for any loss or damage to or in connection with goods in an amount exceeding 100/- per package or unit, or the equivalent of that sum in other currency, unless the nature and value of such goods have been declared by the shipper before shipment and inserted in the bill of lading. | By agreement between the carrier, master or agent of the carrier and the shipper another maximum amount than that mentioned in this paragraph may be fixed, provided that such maximum shall not be less than figure above named. Neither the carrier nor the ship shall be responsible in any event for loss or damage to or in connection with goods if the nature or value thereof has been knowingly mis-stated by the shipper in the bill of lading." }

def cogsaIII8Text : StatutoryText :=
  { act := "Carriage of Goods by Sea Act, 1925 (XXVI of 1925)"
    citation := "Schedule, Article III, rule 8"
    pdfFile := cogsaPdf
    pdfPage := 6
    verbatim := "Any clause, covenant or agreement in a contract of carriage relieving the carrier or the ship from liability for loss or damage to or in connection with goods arising from negligence, fault or failure in the duties and obligations provided in this Article or lessening such liability otherwise than as provided in these Rules, shall be null and void and of no effect." }

def cogsaIXText : StatutoryText :=
  { act := "Carriage of Goods by Sea Act, 1925 (XXVI of 1925)"
    citation := "Schedule, Article IX"
    pdfFile := cogsaPdf
    pdfPage := 9
    verbatim := "The monetary units mentioned in these Rules are to be taken to be gold value." }

/-- Art. IV r. 5: the figure per package or unit, in the gold-value monetary units of Art. IX.
The official PDF prints the bare figure with no currency sign. -/
def r5StatutoryCap : Nat := 100

/-- Art. IV r. 5 with Art. III r. 8: the maximum in force. An agreed maximum cannot be less than
the statutory figure, so a lower one leaves the statutory figure in place.

Scope: this models only the ORDINARY per-package ceiling on a liability that otherwise exists.
Whether the carrier is liable at all depends on the Art. IV immunities (not modelled), and the
ceiling yields to Art. V (surrender of immunities or increase of liability embodied in the bill
of lading), Art. VI (special non-negotiable-receipt agreements), Art. VII (before loading and
after discharge) and Art. VIII (statutory shipowner limitation), none modelled. The PDF also
does not say how a contractually agreed higher maximum interacts with a declared value; the model
simply lets a declared and inserted value lift the limit (the declaration is itself only prima
facie evidence against the carrier under Art. IV r. 5). -/
def r5Cap (agreedMaximum : Option Nat) : Nat :=
  match agreedMaximum with
  | none => r5StatutoryCap
  | some m => max m r5StatutoryCap

/-- Art. IV r. 5: liability for one package or unit whose proved loss is `loss`. A knowing
mis-statement of nature or value in the bill of lading removes all responsibility; a declaration
before shipment inserted in the bill of lading lifts the limit; otherwise the limit applies. -/
def r5PackageLiability (agreedMaximum : Option Nat)
    (knowinglyMisstated declaredAndInserted : Bool) (loss : Nat) : Nat :=
  match knowinglyMisstated, declaredAndInserted with
  | true, _ => 0
  | false, true => loss
  | false, false => min loss (r5Cap agreedMaximum)

/-- Art. IV r. 5 applied to each undeclared package or unit of a shipment. -/
def r5ShipmentLiability (agreedMaximum : Option Nat) : List Nat → Nat
  | [] => 0
  | loss :: rest =>
    r5PackageLiability agreedMaximum false false loss + r5ShipmentLiability agreedMaximum rest

/-- **Art. IV r. 5:** no agreement brings the maximum below the statutory figure. -/
theorem r5_cap_never_below_statutory_figure (agreedMaximum : Option Nat) :
    100 ≤ r5Cap agreedMaximum := by
  cases agreedMaximum with
  | none => exact Nat.le_refl 100
  | some m => exact z_le_max_right m r5StatutoryCap

/-- **Art. IV r. 5:** for an undeclared package the liability is at most the loss and at most
the maximum in force; with no agreement it is at most 100. -/
theorem r5_undeclared_package_capped (agreedMaximum : Option Nat) (loss : Nat) :
    r5PackageLiability agreedMaximum false false loss ≤ loss ∧
    r5PackageLiability agreedMaximum false false loss ≤ r5Cap agreedMaximum ∧
    r5PackageLiability none false false loss ≤ 100 :=
  ⟨z_min_le_left loss _, z_min_le_right loss _, z_min_le_right loss _⟩

/-- **Art. IV r. 5:** an agreed maximum can only raise, never lower, what the cargo owner
recovers. -/
theorem r5_agreement_never_lowers_recovery (m loss : Nat) :
    r5PackageLiability none false false loss ≤ r5PackageLiability (some m) false false loss :=
  z_le_min (z_min_le_left loss _)
    (Nat.le_trans (z_min_le_right loss r5StatutoryCap) (z_le_max_right m r5StatutoryCap))

/-- **Art. IV r. 5:** a declared and inserted value lifts the limit; a knowing mis-statement
removes all responsibility whatever was declared. -/
theorem r5_declaration_and_misstatement (agreedMaximum : Option Nat) (declared : Bool)
    (loss : Nat) :
    r5PackageLiability agreedMaximum false true loss = loss ∧
    r5PackageLiability agreedMaximum true declared loss = 0 :=
  ⟨rfl, rfl⟩

/-- **Art. IV r. 5 is per package or unit:** a shipment of `n` undeclared packages carries a
liability of at most `n` times the maximum in force. -/
theorem r5_shipment_capped (agreedMaximum : Option Nat) (losses : List Nat) :
    r5ShipmentLiability agreedMaximum losses ≤ losses.length * r5Cap agreedMaximum := by
  induction losses with
  | nil => exact Nat.zero_le _
  | cons loss rest ih =>
    change r5PackageLiability agreedMaximum false false loss +
      r5ShipmentLiability agreedMaximum rest ≤ (rest.length + 1) * r5Cap agreedMaximum
    rw [z_add_mul, Nat.one_mul,
      Nat.add_comm (r5PackageLiability agreedMaximum false false loss)]
    exact Nat.add_le_add ih (z_min_le_right loss _)

theorem r5_examples :
    r5PackageLiability none false false 60 = 60 ∧
    r5PackageLiability none false false 100 = 100 ∧
    r5PackageLiability none false false 5000 = 100 ∧
    r5PackageLiability (some 400) false false 5000 = 400 ∧
    r5PackageLiability (some 40) false false 5000 = 100 ∧
    r5PackageLiability none false true 5000 = 5000 ∧
    r5PackageLiability none true true 5000 = 0 ∧
    r5ShipmentLiability none [5000, 5000, 60] = 260 := by
  decide

/-! ## Part V. Alternative Dispute Resolution Act, 2017 -/

/-! ### Section 9(2)–(3) — time for the Neutral and for the arbitrator -/

def adr9Text : StatutoryText :=
  { act := "Alternative Dispute Resolution Act, 2017 (XX of 2017)"
    citation := "Section 9(2)–(3)"
    pdfFile := adrPdf
    pdfPage := 5
    verbatim := "(2) A Neutral appointed by the Court or an ADR Centre to whom the matter is referred for mediation, conciliation or other mode of ADR shall dispose of the matter within a period of thirty days: Provided that the Court or the ADR Centre, as the case may be, may for sufficient cause extend this period for further fifteen days on a request made by the Neutral. (3) If the matter is referred to an arbitrator, he shall complete the process within sixty days: Provided that the Court may for sufficient cause extend this period for further thirty days on a request made by the arbitrator." }

inductive AdrMode where
  | mediationConciliationOrOther
  | arbitration
  deriving DecidableEq, Repr

inductive AdrExtender where
  | court
  | adrCentre
  deriving DecidableEq, Repr

/-- s. 9(2)–(3): days allowed before any extension. -/
def adr9BaseDays : AdrMode → Nat
  | .mediationConciliationOrOther => 30
  | .arbitration => 60

/-- s. 9(2)–(3) provisos: the further days an extension adds. -/
def adr9ExtensionDays : AdrMode → Nat
  | .mediationConciliationOrOther => 15
  | .arbitration => 30

/-- s. 9(2)–(3) provisos: who may grant the single numerical extension of `adr9ExtensionDays`,
and on what preconditions. It needs sufficient cause and a request by the Neutral or arbitrator.
Under sub-section (2) the extender must be the SAME body that made the reference — "the Court or
the ADR Centre, as the case may be" (`referredBy`); sub-section (3) names the Court alone. This
checks only the extension gate, not the merits of the cause. -/
def adr9ExtensionValid (mode : AdrMode) (referredBy by_ : AdrExtender)
    (sufficientCause requestedByNeutral : Bool) : Bool :=
  sufficientCause && requestedByNeutral &&
    match mode with
    | .mediationConciliationOrOther => decide (by_ = referredBy)
    | .arbitration => decide (by_ = .court)

/-- s. 9(2)–(3): the last day for disposal; each proviso is read as allowing one extension. -/
def adr9DeadlineDays (mode : AdrMode) (validlyExtended : Bool) : Nat :=
  match validlyExtended with
  | false => adr9BaseDays mode
  | true => adr9BaseDays mode + adr9ExtensionDays mode

abbrev adr9DisposedInTime (mode : AdrMode) (validlyExtended : Bool) (days : Nat) : Prop :=
  days ≤ adr9DeadlineDays mode validlyExtended

/-- **s. 9 outer limits:** 45 days for mediation, conciliation or another mode; 90 days for
arbitration. -/
theorem adr9_outer_limits :
    adr9DeadlineDays .mediationConciliationOrOther true = 45 ∧
    adr9DeadlineDays .arbitration true = 90 := ⟨rfl, rfl⟩

/-- **s. 9:** a disposal in time, extended or not, is within base plus extension. -/
theorem adr9_in_time_within_outer_limit {mode : AdrMode} {validlyExtended : Bool} {days : Nat}
    (h : adr9DisposedInTime mode validlyExtended days) :
    days ≤ adr9BaseDays mode + adr9ExtensionDays mode := by
  cases validlyExtended
  · exact Nat.le_trans h (Nat.le_add_right _ _)
  · exact h

/-- **s. 9 structure:** in both modes the extension is exactly half the base period, and
arbitration gets exactly twice the time of the other modes at every stage. -/
theorem adr9_extension_is_half_base_and_arbitration_double :
    (∀ mode, 2 * adr9ExtensionDays mode = adr9BaseDays mode) ∧
    (∀ validlyExtended, adr9DeadlineDays .arbitration validlyExtended =
      2 * adr9DeadlineDays .mediationConciliationOrOther validlyExtended) := by
  refine ⟨?_, ?_⟩
  · intro mode; cases mode <;> rfl
  · intro e; cases e <;> rfl

/-- **s. 9:** even a fully extended mediation ends before an unextended arbitration must. -/
theorem adr9_extended_mediation_shorter_than_arbitration :
    adr9DeadlineDays .mediationConciliationOrOther true < adr9DeadlineDays .arbitration false := by
  decide

/-- **s. 9(2)–(3) provisos:** the ADR Centre cannot extend an arbitration; under sub-section (2)
only the referring Court or ADR Centre "as the case may be" extends — a Court cannot extend a
Centre's mediation and vice versa; and no one extends without sufficient cause and a request
from the Neutral or arbitrator. -/
theorem adr9_extension_limits (mode : AdrMode) (referredBy by_ : AdrExtender) (b : Bool) :
    adr9ExtensionValid .arbitration .court .adrCentre true true = false ∧
    adr9ExtensionValid .arbitration .court .court true true = true ∧
    adr9ExtensionValid .mediationConciliationOrOther .adrCentre .adrCentre true true = true ∧
    adr9ExtensionValid .mediationConciliationOrOther .court .court true true = true ∧
    adr9ExtensionValid .mediationConciliationOrOther .adrCentre .court true true = false ∧
    adr9ExtensionValid .mediationConciliationOrOther .court .adrCentre true true = false ∧
    adr9ExtensionValid mode referredBy by_ false b = false ∧
    adr9ExtensionValid mode referredBy by_ true false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem adr9_boundaries :
    adr9DisposedInTime .mediationConciliationOrOther false 30 ∧
    ¬ adr9DisposedInTime .mediationConciliationOrOther false 31 ∧
    adr9DisposedInTime .mediationConciliationOrOther true 45 ∧
    ¬ adr9DisposedInTime .mediationConciliationOrOther true 46 ∧
    adr9DisposedInTime .arbitration false 60 ∧ ¬ adr9DisposedInTime .arbitration false 61 ∧
    adr9DisposedInTime .arbitration true 90 ∧ ¬ adr9DisposedInTime .arbitration true 91 := by
  decide

/-! ### Section 14(2) — compounding of offences -/

def adr14Text : StatutoryText :=
  { act := "Alternative Dispute Resolution Act, 2017 (XX of 2017)"
    citation := "Section 14(2)"
    pdfFile := adrPdf
    pdfPage := 6
    verbatim := "(2) The Neutral appointed under sub-section (1) shall try to facilitate compounding of the offence within thirty days." }

/-- s. 14(2): days within which the Neutral tries to facilitate compounding. The sub-section
provides no extension. -/
def adr14CompoundingDays : Nat := 30

/-- **s. 14(2):** the criminal-side clock equals the unextended civil mediation clock. -/
theorem adr14_matches_unextended_mediation :
    adr14CompoundingDays = adr9DeadlineDays .mediationConciliationOrOther false := rfl

/-! ### Section 17 — penal costs; section 4(1) — lawyers on the panel -/

def adr17Text : StatutoryText :=
  { act := "Alternative Dispute Resolution Act, 2017 (XX of 2017)"
    citation := "Section 17"
    pdfFile := adrPdf
    pdfPage := 7
    verbatim := "Any person who willfully violates any provision of this Act, rules or any order of the Court with which he is required to comply shall be liable to penal costs which may extend to one hundred thousand rupees, in addition to any other costs or penalty to which he may be liable under the relevant law." }

/-- s. 17: ceiling on penal costs, in rupees. -/
def adr17PenalCostsCapRupees : Nat := 100000

/-- s. 17: the amount check only — penal costs "may extend to" one hundred thousand rupees. -/
abbrev adr17PenalCostsWithinCap (rupees : Nat) : Prop :=
  rupees ≤ adr17PenalCostsCapRupees

/-- s. 17: penal costs lie only against a person who WILLFULLY violates a provision of the Act,
the rules or an order of the Court he is required to comply with, and only up to the cap; they
are in addition to any other costs or penalty under the relevant law (not modelled). -/
abbrev adr17PenalCostsMayBeImposed (willfulViolation : Bool) (rupees : Nat) : Prop :=
  willfulViolation = true ∧ adr17PenalCostsWithinCap rupees

def adr4Text : StatutoryText :=
  { act := "Alternative Dispute Resolution Act, 2017 (XX of 2017)"
    citation := "Section 4(1)"
    pdfFile := adrPdf
    pdfPage := 4
    verbatim := "shall notify in the official Gazette a panel of Neutrals for each district from amongst lawyers with at least seven years practising experience, retired Judges, retired civil servants, ulema, jurists, technocrats and experts and such other persons of repute and integrity having such qualifications and experience as may be prescribed:" }

/-- s. 4(1): practising experience a lawyer needs for the panel of Neutrals, in years. -/
def adr4LawyerExperienceYears : Nat := 7

abbrev adr4LawyerEligible (practisingYears : Nat) : Prop :=
  adr4LawyerExperienceYears ≤ practisingYears

theorem adr17_and_adr4_boundaries :
    adr17PenalCostsWithinCap 100000 ∧ ¬ adr17PenalCostsWithinCap 100001 ∧
    adr17PenalCostsMayBeImposed true 100000 ∧ ¬ adr17PenalCostsMayBeImposed false 1 ∧
    adr4LawyerEligible 7 ∧ ¬ adr4LawyerEligible 6 := by
  decide

/-! ## Part VI. Anti-Terrorism Act, 1997 -/

/-! ### Section 11EEEE — preventive detention for inquiry -/

def ata11EEEEText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 11EEEE(1)"
    pdfFile := ataPdf
    pdfPage := 20
    verbatim := "The Government or, where the provisions of section 4 have been invoked, the armed forces or civil armed forces, as the case may be, subject to the specific or general order of the Government in this regard, for a period not exceeding three months and after recording reasons thereof, issue order for the preventative detention of any person who has been concerned in any offence under this Act relating to the security or defence of Pakistan or any part thereof, or public order relating to target killing, kidnapping for ransom, and extortion, bhatta, or the maintenance of supplies or services, or against whom sufficient grounds exist of his having been so concerned, for purpose of inquiry: Provided that the detention of such person, including detention for a further period after three months, shall be subject to the provision of Article 10 of the Constitution." }

def ata11EEEESunsetText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 11EEEE(2A) and (3)"
    pdfFile := ataPdf
    pdfPage := 21
    verbatim := "The provisions of sub-sections (1) and (2) shall remain in force for a period of three years from the commencement of the Anti-Terrorism (Amendment) Act, 2025 (XXVIII of 2025). | (3) The detenue shall be produced in camera before the presiding officer of the court or in his absence before the District and Sessions Judge or the Magistrate appointed under the Shariah Nizam-e-Adl Regulation, 2009, within twenty-four hours of his detention, and before the presiding officer of the court if and when any extension in the period of detention is requested." }

structure S11EEEEOrder where
  issuedOn : CalDate
  detentionEnds : CalDate
  reasonsRecorded : Bool
  forPurposeOfInquiry : Bool

/-- s. 11EEEE(1) and (2A) — the DURATION-AND-REASONS gate only: one order covers a period not
exceeding three months, with reasons recorded, for the purpose of inquiry, and is issued while
sub-section (1) remains in force — three years from the commencement of the 2025 amending Act, a
date the PDF does not state and the caller supplies. Counting the exact anniversary day as still
within the three years (and the corresponding day as within three months) is the calendar
convention of `withinMonthsAfter`, not statutory text.

This is NOT full validity of a detention order. Sub-section (1) also requires an authorised
issuer (the Government, or — where s. 4 has been invoked — the armed forces or civil armed
forces subject to the Government's specific or general order), a person concerned in a
qualifying offence or against whom sufficient grounds exist of his having been so concerned, and
its proviso subjects the detention, INCLUDING the initial three months as well as any further
period, to Article 10 of the Constitution. None of these is modelled. -/
abbrev s11EEEEDurationAndReasonsGate (amendingActCommencement : CalDate) (o : S11EEEEOrder) :
    Prop :=
  o.reasonsRecorded = true ∧ o.forPurposeOfInquiry = true ∧
  withinMonthsAfter 3 o.issuedOn o.detentionEnds ∧
  withinMonthsAfter (3 * 12) amendingActCommencement o.issuedOn

/-- s. 11EEEE(3): the twenty-four-hour clock for the first production only. The sub-section
permits production before the presiding officer or, in his absence, before the District and
Sessions Judge or a Magistrate appointed under the Shariah Nizam-e-Adl Regulation, 2009 (forum not
modelled), and separately requires production before the presiding officer whenever an extension
of detention is requested (no clock stated; not modelled). -/
abbrev s11EEEEProducedInTime (hoursSinceDetention : Nat) : Prop :=
  hoursSinceDetention ≤ 24

/-- **s. 11EEEE(2A) sunset:** an order passing the gate is issued within three years of the
amending Act's commencement, and its detention ends within three years and three months of it. -/
theorem s11EEEE_detention_ends_before_sunset_plus_three_months {c : CalDate} {o : S11EEEEOrder}
    (h : s11EEEEDurationAndReasonsGate c o) :
    withinMonthsAfter (3 * 12) c o.issuedOn ∧ o.detentionEnds.monthIndex ≤ c.monthIndex + 39 := by
  refine ⟨h.2.2.2, ?_⟩
  have hIssued : o.issuedOn.monthIndex ≤ c.monthIndex + 36 := by
    cases h.2.2.2.2 with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr heq => exact Nat.le_of_eq heq.1
  have hEnd : o.detentionEnds.monthIndex ≤ o.issuedOn.monthIndex + 3 := by
    cases h.2.2.1.2 with
    | inl hlt => exact Nat.le_of_lt hlt
    | inr heq => exact Nat.le_of_eq heq.1
  exact Nat.le_trans hEnd (Nat.add_le_add_right hIssued 3)

/-- Boundaries, taking 1 September 2025 as an illustrative commencement date: three months to the
corresponding day is valid and a day more is not; reasons must be recorded. -/
theorem s11EEEE_three_month_boundaries :
    s11EEEEDurationAndReasonsGate ⟨2025, 9, 1⟩ ⟨⟨2026, 1, 10⟩, ⟨2026, 4, 10⟩, true, true⟩ ∧
    ¬ s11EEEEDurationAndReasonsGate ⟨2025, 9, 1⟩ ⟨⟨2026, 1, 10⟩, ⟨2026, 4, 11⟩, true, true⟩ ∧
    ¬ s11EEEEDurationAndReasonsGate ⟨2025, 9, 1⟩ ⟨⟨2026, 1, 10⟩, ⟨2026, 4, 10⟩, false, true⟩ := by
  decide

/-- Sunset boundaries on the same illustrative commencement date: an order on the corresponding
day three years on passes the gate (the anniversary-day convention) and one a day later does
not. -/
theorem s11EEEE_sunset_boundaries :
    s11EEEEDurationAndReasonsGate ⟨2025, 9, 1⟩ ⟨⟨2028, 9, 1⟩, ⟨2028, 12, 1⟩, true, true⟩ ∧
    ¬ s11EEEEDurationAndReasonsGate ⟨2025, 9, 1⟩ ⟨⟨2028, 9, 2⟩, ⟨2028, 12, 1⟩, true, true⟩ := by
  decide

theorem s11EEEE_production_boundary :
    s11EEEEProducedInTime 24 ∧ ¬ s11EEEEProducedInTime 25 := by
  decide

/-! ### Section 19 — investigation and trial clocks -/

def ata19JitText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 19(1) (Joint Investigation Team)"
    pdfFile := ataPdf
    pdfPage := 35
    verbatim := "The JIT shall comprise five members and for the meeting purposes the quorum shall consist of three members." }

/-- s. 19(1): members of a Joint Investigation Team. -/
def s19JitMembers : Nat := 5

/-- s. 19(1): quorum of a Joint Investigation Team. -/
def s19JitQuorum : Nat := 3

/-- **s. 19(1):** the quorum is a majority, so any two quorate meetings of a five-member team
have a member in common. -/
theorem s19_jit_quorate_meetings_overlap (a b common : Nat) (ha : s19JitQuorum ≤ a)
    (hb : s19JitQuorum ≤ b) (hteam : a + b ≤ s19JitMembers + common) : 1 ≤ common := by
  have h6 : s19JitQuorum + s19JitQuorum ≤ s19JitMembers + common :=
    Nat.le_trans (Nat.add_le_add ha hb) hteam
  cases common with
  | zero => exact absurd h6 (by decide)
  | succ k => exact Nat.succ_pos k

def ata19InvestigationText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 19(1) (investigation period and second proviso)"
    pdfFile := ataPdf
    pdfPage := 36
    verbatim := "shall complete the investigation in respect of cases triable by the court within thirty working days. | Provided further that, where investigation is not completed within a period of thirty days from the date of recording of the first information report under section 154 of the Code, the investigating officer or the JIT shall, within three days after expiration of such period, forward to the Court through the Public Prosecutor, an interim report under section 173 of the Code, stating therein the result of investigation made until then and the Court shall commence the trial on the basis of such interim report,unless, for reasons to be recorded, the Court decides that the trial may not so commence." }

/-- s. 19(1): the investigation is completed within thirty WORKING days. -/
def s19InvestigationWorkingDays : Nat := 30

abbrev s19InvestigationInTime (workingDays : Nat) : Prop :=
  workingDays ≤ s19InvestigationWorkingDays

/-- s. 19(1), second proviso: the period after which an interim report falls due is thirty DAYS
from the first information report — the proviso does not repeat the word "working". -/
def s19InterimTriggerDays : Nat := 30

/-- s. 19(1), second proviso: days after that period within which the interim report goes up. -/
def s19InterimReportDays : Nat := 3

/-- s. 19(1), second proviso: an interim report is due when the investigation was not completed
within thirty days of the first information report (`none` = still not completed). -/
def s19InterimReportDue (completedOnDay : Option Nat) : Bool :=
  match completedOnDay with
  | some d => decide (s19InterimTriggerDays < d)
  | none => true

/-- s. 19(1), second proviso: the interim report is forwarded in time, counting days from the
first information report. The window is "within three days after expiration of such period":
it opens only after day 30 has expired, so days 31, 32 and 33 are in the window and a report on
or before day 30 is NOT the post-expiry interim report. -/
abbrev s19InterimReportInTime (forwardedOnDay : Nat) : Prop :=
  s19InterimTriggerDays < forwardedOnDay ∧
  forwardedOnDay ≤ s19InterimTriggerDays + s19InterimReportDays

theorem s19_investigation_boundaries :
    s19InvestigationInTime 30 ∧ ¬ s19InvestigationInTime 31 ∧
    s19InterimReportDue (some 30) = false ∧ s19InterimReportDue (some 31) = true ∧
    s19InterimReportDue none = true ∧
    ¬ s19InterimReportInTime 30 ∧ s19InterimReportInTime 31 ∧
    s19InterimReportInTime 33 ∧ ¬ s19InterimReportInTime 34 := by
  decide

def ata19TrialText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 19(7)–(8)"
    pdfFile := ataPdf
    pdfPage := 37
    verbatim := "(7) The Court shall, on taking cognizance of a case, proceed with the trial from day-to-day and shall decide the case within seven days, failing which the matter shall be brought to the notice of the Chief Justice of the High Court concerned for appropriate directions, keeping in view the facts and circumstances of the case. | (8) An anti-terrorism Court shall not give more than two adjournments during the trial of the case and that also imposition of exemplary costs. If the defence counsel does not appear after two consecutive adjournments, the Court may appoint a State Counsel with at least seven years standing in criminal matters for the defence of the accused from the panel of advocates maintained by the Court for the purpose in consultation with the Government and shall proceed with the trial of the case." }

/-- s. 19(7): days from cognizance within which the Court decides the case. -/
def s19TrialDays : Nat := 7

/-- s. 19(7): the consequence of missing the seven days is a report to the Chief Justice of the
High Court for directions (`decidedOnDay = none`: still undecided on day `daysSinceCognizance`). -/
def s19ChiefJusticeToBeNotified (decidedOnDay : Option Nat) (daysSinceCognizance : Nat) : Bool :=
  match decidedOnDay with
  | some d => decide (s19TrialDays < d)
  | none => decide (s19TrialDays < daysSinceCognizance)

/-- s. 19(8): adjournments the Court may give during the trial. -/
def s19MaxAdjournments : Nat := 2

/-- s. 19(8): the COUNT check only — a further adjournment keeps the total within two. The
sub-section also attaches exemplary costs to any adjournment ("and that also imposition of
exemplary costs"), which is not modelled. -/
abbrev s19AdjournmentCountWithinCap (alreadyGiven : Nat) : Prop :=
  alreadyGiven < s19MaxAdjournments

/-- s. 19(8): the COUNT and STANDING checks only — defence counsel has not appeared after two
consecutive adjournments, and the State Counsel has at least seven years' standing in criminal
matters. The sub-section further requires the State Counsel to come from the panel of advocates
maintained by the Court in consultation with the Government; that panel membership is not
modelled. -/
abbrev s19StateCounselCountAndStandingMet
    (consecutiveAdjournmentsWithoutCounsel standingYears : Nat) : Prop :=
  2 ≤ consecutiveAdjournmentsWithoutCounsel ∧ 7 ≤ standingYears

/-- **s. 19(7):** a case decided on or before the seventh day is never reported. -/
theorem s19_timely_decision_not_reported (d today : Nat) (h : d ≤ 7) :
    s19ChiefJusticeToBeNotified (some d) today = false :=
  decide_eq_false (Nat.not_lt.mpr h)

theorem s19_trial_boundaries :
    s19ChiefJusticeToBeNotified (some 7) 20 = false ∧
    s19ChiefJusticeToBeNotified (some 8) 20 = true ∧
    s19ChiefJusticeToBeNotified none 7 = false ∧ s19ChiefJusticeToBeNotified none 8 = true ∧
    s19AdjournmentCountWithinCap 1 ∧ ¬ s19AdjournmentCountWithinCap 2 ∧
    s19StateCounselCountAndStandingMet 2 7 ∧ ¬ s19StateCounselCountAndStandingMet 2 6 ∧
    ¬ s19StateCounselCountAndStandingMet 1 7 := by
  decide

/-! ### Section 21E — remand -/

def ata21EText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 21E(1)–(2)"
    pdfFile := ataPdf
    pdfPage := 46
    verbatim := "(1) Where a person is detained for investigation, the Investigating Officer, within twenty-four hours of the arrest, excluding the time necessary for the journey from the place of arrest to the Court, shall produce the accused before the Court, and may apply for remand of the accused to police custody | for which the maximum period allowed may be not less than fifteen days and not more than thirty days | not exceeding twenty-four hours may be obtained from the nearest Magistrate for the purpose of producing the accused before the Court within that period. | shall be allowed, unless it can be shown by the Investigating Officer, to the satisfaction of the Court that further evidence may be available and the Court is satisfied that no bodily harm has been or will be caused to the accused; Provided that the total period of such remand shall not exceed ninety days." }

/-- s. 21E(1): hours from arrest, excluding the journey to the Court, for production. -/
def s21EProductionHours : Nat := 24

/-- s. 21E(1) proviso: longest temporary custody order obtainable from the nearest Magistrate. -/
def s21ETemporaryCustodyHours : Nat := 24

/-- s. 21E(1) proviso: a temporary order for custody obtained from the nearest Magistrate. All
hours are on the production clock: hours since arrest, excluding the journey time to the Court. -/
structure S21ETemporaryOrder where
  /-- The accused cannot within twenty-four hours be produced before the Court — the condition on
  which the proviso is available at all. -/
  ordinaryProductionImpossible : Bool
  /-- When the Magistrate's order was made. -/
  issuedAtHour : Nat
  /-- The period of the order, which must be "not exceeding twenty-four hours". -/
  periodHours : Nat
  deriving Repr

/-- s. 21E(1) with its proviso. Production within twenty-four hours net of journey time is always
in time. Beyond that, a temporary order helps only if the proviso was available (ordinary
production within twenty-four hours impossible), the order was obtained within those twenty-four
hours (model reading of when it may be sought), it is for at most twenty-four hours, and the
accused is produced WITHIN THAT ORDER'S OWN PERIOD ("within that period") — by
`issuedAtHour + periodHours`, not automatically by 24 + 24 hours. Forty-eight hours is only the
theoretical outer ceiling (`s21E_production_within_forty_eight_hours`). -/
abbrev s21EProducedInTime (hoursSinceArrest journeyHours : Nat)
    (temporaryOrder : Option S21ETemporaryOrder) : Prop :=
  match temporaryOrder with
  | none => hoursSinceArrest - journeyHours ≤ s21EProductionHours
  | some o =>
    hoursSinceArrest - journeyHours ≤ s21EProductionHours ∨
    (o.ordinaryProductionImpossible = true ∧ o.issuedAtHour ≤ s21EProductionHours ∧
      o.periodHours ≤ s21ETemporaryCustodyHours ∧
      hoursSinceArrest - journeyHours ≤ o.issuedAtHour + o.periodHours)

/-- s. 21E(1): "for which the maximum period allowed may be not less than fifteen days and not
more than thirty days at one time". Grammatically the fifteen-to-thirty band qualifies the
MAXIMUM period allowed at one time, so the text does not plainly forbid an order shorter than
fifteen days. Two readings are therefore modelled:

* `s21ERemandsValidCapReading` — each order is for at most thirty days;
* `s21ERemandsValidLiteralMinimum` — each order is ALSO for at least fifteen days, reading the
  band as a per-order floor as well (a literal-minimum interpretation, not a settled one).

Both require the ninety-day total of the sub-section (2) proviso and the sub-section (2) showing
for any extension beyond the first order. -/
def s21ERemandMinDays : Nat := 15

def s21ERemandMaxDays : Nat := 30

/-- s. 21E(2) proviso: longest total remand, in days. -/
def s21ETotalRemandDays : Nat := 90

/-- s. 21E(1)–(2), cap reading: each order at most thirty days, total at most ninety. -/
abbrev s21ERemandsValidCapReading (grantsDays : List Nat) (extensionGroundsShown : Bool) : Prop :=
  Each (fun d => d ≤ s21ERemandMaxDays) grantsDays ∧
  total grantsDays ≤ s21ETotalRemandDays ∧
  (1 < grantsDays.length → extensionGroundsShown = true)

/-- s. 21E(1)–(2), literal-minimum reading: each order fifteen to thirty days, total at most
ninety. -/
abbrev s21ERemandsValidLiteralMinimum (grantsDays : List Nat) (extensionGroundsShown : Bool) :
    Prop :=
  Each (fun d => s21ERemandMinDays ≤ d ∧ d ≤ s21ERemandMaxDays) grantsDays ∧
  total grantsDays ≤ s21ETotalRemandDays ∧
  (1 < grantsDays.length → extensionGroundsShown = true)

/-- The literal-minimum reading is the stricter one. -/
theorem s21E_literal_minimum_implies_cap_reading {grantsDays : List Nat} {shown : Bool}
    (h : s21ERemandsValidLiteralMinimum grantsDays shown) :
    s21ERemandsValidCapReading grantsDays shown :=
  ⟨each_imp (fun _ hd => hd.2) grantsDays h.1, h.2.1, h.2.2⟩

/-- **s. 21E(1) proviso, outer ceiling:** even with a temporary order, production is within
forty-eight hours net of journey time. -/
theorem s21E_production_within_forty_eight_hours {hoursSinceArrest journeyHours : Nat}
    {o : S21ETemporaryOrder} (h : s21EProducedInTime hoursSinceArrest journeyHours (some o)) :
    hoursSinceArrest - journeyHours ≤ 48 := by
  cases h with
  | inl h24 => exact Nat.le_trans h24 (by decide)
  | inr ht => exact Nat.le_trans ht.2.2.2 (Nat.add_le_add ht.2.1 ht.2.2.1)

/-- **s. 21E(1) proviso, the order's own period governs:** once twenty-four hours have passed,
production is in time only up to the end of the temporary order actually made. -/
theorem s21E_temporary_order_own_period {hoursSinceArrest journeyHours : Nat}
    {o : S21ETemporaryOrder} (h : s21EProducedInTime hoursSinceArrest journeyHours (some o))
    (hlate : s21EProductionHours < hoursSinceArrest - journeyHours) :
    hoursSinceArrest - journeyHours ≤ o.issuedAtHour + o.periodHours := by
  cases h with
  | inl h24 => exact absurd h24 (Nat.not_le_of_gt hlate)
  | inr ht => exact ht.2.2.2

/-- **s. 21E, literal-minimum reading only:** because each order is then for at least fifteen
days and the total is at most ninety, there can be at most six remand orders. Under the cap
reading there is no such bound (see `s21E_boundaries`: seven ten-day orders). -/
theorem s21E_at_most_six_remands_literal_minimum_reading {grantsDays : List Nat} {shown : Bool}
    (h : s21ERemandsValidLiteralMinimum grantsDays shown) : grantsDays.length ≤ 6 := by
  have hlo : Each (fun d => 15 ≤ d) grantsDays := each_imp (fun _ hd => hd.1) grantsDays h.1
  have h90 : grantsDays.length * 15 ≤ 90 := Nat.le_trans (length_mul_le_total grantsDays hlo) h.2.1
  by_cases hlen : grantsDays.length ≤ 6
  · exact hlen
  · have h7 : 7 ≤ grantsDays.length := Nat.lt_of_not_ge hlen
    exact absurd (Nat.le_trans (Nat.mul_le_mul_right 15 h7) h90) (by decide)

/-- **s. 21E, under either reading:** because each order is for at most thirty days, the full
ninety days of remand takes at least three orders — and so at least two extensions on the
sub-section (2) showing. -/
theorem s21E_full_ninety_days_needs_three_remands {grantsDays : List Nat} {shown : Bool}
    (h : s21ERemandsValidCapReading grantsDays shown) (hfull : total grantsDays = 90) :
    3 ≤ grantsDays.length ∧ shown = true := by
  have hhi : Each (fun d => d ≤ 30) grantsDays := h.1
  have h90 : 90 ≤ grantsDays.length * 30 := by
    rw [← hfull]; exact total_le_length_mul grantsDays hhi
  have h3 : 3 ≤ grantsDays.length := by
    by_cases hlen : 3 ≤ grantsDays.length
    · exact hlen
    · have h2 : grantsDays.length ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlen)
      exact absurd (Nat.le_trans h90 (Nat.mul_le_mul_right 30 h2)) (by decide)
  exact ⟨h3, h.2.2 (Nat.lt_of_lt_of_le (by decide) h3)⟩

/-- Boundaries. Remand: both readings agree on thirty-day orders and the ninety-day total; only
the literal-minimum reading rejects a fourteen-day order or seven ten-day orders. Production: an
order made at hour 20 for twenty-four hours requires production by hour 44 (hour 45 is late
although under 48); an order made at hour 18 for twelve hours requires production by hour 30;
an order over twenty-four hours, one obtained after hour 24, or one obtained where ordinary
production was possible does not extend the clock. -/
theorem s21E_boundaries :
    s21ERemandsValidLiteralMinimum [30, 30, 30] true ∧
    ¬ s21ERemandsValidLiteralMinimum [30, 30, 30] false ∧
    ¬ s21ERemandsValidLiteralMinimum [30, 30, 30, 15] true ∧
    ¬ s21ERemandsValidLiteralMinimum [31] false ∧
    ¬ s21ERemandsValidLiteralMinimum [14] false ∧ s21ERemandsValidLiteralMinimum [15] false ∧
    s21ERemandsValidLiteralMinimum [15, 15, 15, 15, 15, 15] true ∧
    s21ERemandsValidCapReading [14] false ∧ ¬ s21ERemandsValidCapReading [31] false ∧
    ¬ s21ERemandsValidCapReading [30, 30, 30, 15] true ∧
    s21ERemandsValidCapReading (List.replicate 7 10) true ∧
    ¬ s21ERemandsValidLiteralMinimum (List.replicate 7 10) true ∧
    s21EProducedInTime 30 6 none ∧ ¬ s21EProducedInTime 31 6 none ∧
    s21EProducedInTime 48 0 (some ⟨true, 24, 24⟩) ∧
    s21EProducedInTime 44 0 (some ⟨true, 20, 24⟩) ∧
    ¬ s21EProducedInTime 45 0 (some ⟨true, 20, 24⟩) ∧
    s21EProducedInTime 30 0 (some ⟨true, 18, 12⟩) ∧
    ¬ s21EProducedInTime 31 0 (some ⟨true, 18, 12⟩) ∧
    ¬ s21EProducedInTime 48 0 (some ⟨true, 24, 25⟩) ∧
    ¬ s21EProducedInTime 40 0 (some ⟨true, 25, 20⟩) ∧
    ¬ s21EProducedInTime 30 0 (some ⟨false, 20, 24⟩) ∧
    s21EProducedInTime 20 0 (some ⟨false, 20, 24⟩) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### Section 25 — appeal -/

def ata25Text : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 25(2)–(4A)"
    pdfFile := ataPdf
    pdfPage := 49
    verbatim := "and the record of the trial shall be transmitted to the High Court within three days of the decision. | (3) An appeal under sub-section (1) may be preferred by a person sentenced by | within fifteen days of the passing of the sentence. | file an appeal against an order of acquittal or a sentence passed by an Anti-terrorism Court within thirty days of such order. | (4A) Any person who is a victim or legal heir of a victim and is aggrieved by the order of acquittal passed by an Anti-terrorism Court, may, within thirty days, file an appeal in a High Court against such order." }

def ata25HearingText : StatutoryText :=
  { act := "Anti-Terrorism Act, 1997 (XXVII of 1997)"
    citation := "Section 25(4B), (5), (9) and (10)"
    pdfFile := ataPdf
    pdfPage := 50
    verbatim := "the complainant may within thirty days present such an appeal to the High Court. | (5) An appeal under this section shall be heard and decided by a High Court within seven working days. | (9) For the purposes of hearing appeals under this section each High Court shall establish a Special Bench of Benches consisting of not less than two Judges. (10) While hearing an appeal, the Bench shall not grant more than two consecutive adjournments." }

inductive S25Appellant where
  | personSentenced
  | governmentLawOfficer
  | victimOrLegalHeir
  | complainantWithSpecialLeave
  deriving DecidableEq, Repr

/-- s. 25(3), (4), (4A), (4B): days within which each appellant appeals to the High Court. -/
def s25AppealDays : S25Appellant → Nat
  | .personSentenced => 15
  | .governmentLawOfficer => 30
  | .victimOrLegalHeir => 30
  | .complainantWithSpecialLeave => 30

abbrev s25AppealInTime (who : S25Appellant) (days : Nat) : Prop :=
  days ≤ s25AppealDays who

/-- s. 25(2): days within which the trial record goes to the High Court. -/
def s25RecordTransmissionDays : Nat := 3

/-- s. 25(5): WORKING days within which the High Court hears and decides the appeal. -/
def s25DecisionWorkingDays : Nat := 7

/-- s. 25(9): smallest Special Bench. -/
def s25MinimumBenchJudges : Nat := 2

/-- s. 25(10): consecutive adjournments the Bench may grant. -/
def s25MaxConsecutiveAdjournments : Nat := 2

abbrev s25BenchValid (judges : Nat) : Prop := s25MinimumBenchJudges ≤ judges

abbrev s25ConsecutiveAdjournmentPermitted (alreadyGrantedConsecutively : Nat) : Prop :=
  alreadyGrantedConsecutively < s25MaxConsecutiveAdjournments

/-- **s. 25 asymmetry:** the person sentenced has fifteen days, exactly half the thirty days
given to every appellant against an acquittal or sentence on the prosecution side. -/
theorem s25_person_sentenced_has_half_the_time (who : S25Appellant)
    (h : who ≠ .personSentenced) :
    s25AppealDays who = 2 * s25AppealDays .personSentenced := by
  cases who with
  | personSentenced => exact absurd rfl h
  | governmentLawOfficer => rfl
  | victimOrLegalHeir => rfl
  | complainantWithSpecialLeave => rfl

/-- **s. 25:** any day-count in time for the person sentenced is in time for every appellant. -/
theorem s25_time_for_person_sentenced_is_time_for_all {days : Nat}
    (h : s25AppealInTime .personSentenced days) (who : S25Appellant) :
    s25AppealInTime who days := by
  cases who with
  | personSentenced => exact h
  | governmentLawOfficer => exact Nat.le_trans h (by decide)
  | victimOrLegalHeir => exact Nat.le_trans h (by decide)
  | complainantWithSpecialLeave => exact Nat.le_trans h (by decide)

theorem s25_boundaries :
    s25AppealInTime .personSentenced 15 ∧ ¬ s25AppealInTime .personSentenced 16 ∧
    s25AppealInTime .governmentLawOfficer 16 ∧ s25AppealInTime .governmentLawOfficer 30 ∧
    ¬ s25AppealInTime .governmentLawOfficer 31 ∧ ¬ s25AppealInTime .victimOrLegalHeir 31 ∧
    ¬ s25AppealInTime .complainantWithSpecialLeave 31 ∧
    s25BenchValid 2 ∧ ¬ s25BenchValid 1 ∧
    s25ConsecutiveAdjournmentPermitted 1 ∧ ¬ s25ConsecutiveAdjournmentPermitted 2 := by
  decide

/-- **ss. 19(7) and 25(5):** the trial clock and the appeal clock are both seven, but the trial
clock counts days and the appeal clock counts working days; the record reaches the High Court
within three days, well inside the fifteen days the person sentenced has to appeal. -/
theorem ata_trial_and_appeal_clocks :
    s19TrialDays = 7 ∧ s25DecisionWorkingDays = 7 ∧
    s25RecordTransmissionDays < s25AppealDays .personSentenced := by
  decide

end Statutes.CoopsInsolvencyAndADR
