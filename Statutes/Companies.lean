import Statutes.Source

/-! # Companies Act, 2017 (Act XIX of 2017)
Formalization of core quantitative governance rules from the official Pakistan Code PDF:
1. Section 2(1)(66) & (46) — special resolution (`≥ 3/4`, 21 days' notice) vs ordinary resolution
2. Section 14 & 154 — minimum members / directors by company class
3. Sections 132, 133, 135 — AGM deadlines, EGM requisition (`1/10`, 21 / 90 days), quorum
4. Section 286 — oppression / mismanagement petition (`≥ 10%`)
5. Section 159(5) — cumulative voting and the seat-guarantee threshold
   `s * (N + 1) > k * T` (for divisible `k ∣ s * N`), with a matching
   tightness (hostile-splitting) theorem.

Every formalized rule sits beside its verbatim `StatutoryText`. All theorems are
kernel-checked with zero axioms. -/

namespace Statutes.Companies

private def companiesPdf : String :=
  "pdfs/administrator89de324eeaa53c96ff701820d2e007e4-08869e594650.pdf"

/-! ### Axiom-free Boolean / `Nat` helpers -/

theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

theorem z_lt_of_mul_lt_mul_left {a b k : Nat} (h : k * a < k * b) : a < b := by
  by_cases hab : b ≤ a
  · exact absurd (Nat.mul_le_mul_left k hab) (Nat.not_le_of_gt h)
  · exact Nat.lt_of_not_ge hab

theorem z_lt_of_mul_lt_mul_right {a b k : Nat} (h : a * k < b * k) : a < b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k] at h
  exact z_lt_of_mul_lt_mul_left h

theorem z_mul_lt_mul_right {a b k : Nat} (hk : 0 < k) (h : a < b) : a * k < b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact z_mul_lt_mul_left hk h

/-! ## 1. Special vs ordinary resolution -/

def sec2OrdinaryResolutionText : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 2(1)(46) “ordinary resolution”"
    pdfFile := companiesPdf
    pdfPage := 36
    verbatim := "“ordinary resolution” means a resolution passed by a simple majority of such members of the company entitled to vote as are present in person or by proxy or exercise the option to vote through postal ballot" }

def sec2SpecialResolutionText : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 2(1)(66) “special resolution”"
    pdfFile := companiesPdf
    pdfPage := 39
    verbatim := "“special resolution” means a resolution which has been passed by a majority of not less than three-fourths of such members of the company entitled to vote as are present in person or byproxy or vote through postal ballot at a general meeting of which not less than twenty-one days’ notice specifying the intention to propose the resolution as a special resolution has been duly given: | Provided that if all the members entitled to attend and vote at any such meeting so agree, a resolution may be proposed and passed as a special resolution at a meeting of which less than twenty-one days notice has been given;" }

/-- Days of notice required for a special resolution. -/
def specialResolutionNoticeDays : Nat := 21

/-- Ordinary resolution (s. 2(1)(46)): simple majority (`2·yes > totalPresent`) of the
members present in person, by proxy, or voting via postal ballot (`totalPresent ≥ yes`).
When `abstentions = 0`, `totalPresent = yes + no` reduces to `yes > no`. -/
def ordinaryResolutionPasses (yes totalPresent : Nat) : Bool :=
  decide (0 < totalPresent) && decide (totalPresent < 2 * yes)

/-- Special resolution majority (s. 2(1)(66)): at least three-fourths (`4·yes ≥ 3·totalPresent`)
of the members present and entitled to vote (`0 < totalPresent`). -/
def specialMajority (yes totalPresent : Nat) : Bool :=
  decide (0 < totalPresent) && decide (3 * totalPresent ≤ 4 * yes)

/-- Full special-resolution test: `≥ 3/4` majority of members present and (21 days' notice,
or unanimous consent to short notice). -/
def specialResolutionPasses (yes totalPresent noticeDays : Nat) (allAgreeShortNotice : Bool) : Bool :=
  specialMajority yes totalPresent &&
    (decide (specialResolutionNoticeDays ≤ noticeDays) || allAgreeShortNotice)

theorem special_majority_iff (yes no : Nat) (hv : 0 < yes + no) :
    specialMajority yes (yes + no) = true ↔ 3 * no ≤ yes := by
  dsimp only [specialMajority]
  rw [decide_eq_true hv, Bool.true_and]
  have h1 : 3 * (yes + no) = 3 * yes + 3 * no := Nat.mul_add 3 yes no
  have h2 : 4 * yes = 3 * yes + yes := Nat.succ_mul 3 yes
  rw [h1, h2]
  constructor
  · intro h
    have h0 := of_decide_eq_true h
    rw [Nat.add_comm (3 * yes) (3 * no), Nat.add_comm (3 * yes) yes] at h0
    exact z_le_of_add_le_add_right h0
  · intro h
    exact decide_eq_true (Nat.add_le_add_left h _)

theorem zero_present_fails_both_resolutions :
    specialMajority 0 0 = false ∧ ordinaryResolutionPasses 0 0 = false := by
  decide +kernel

/-- Any special-resolution majority (`≥ 3/4` of `totalPresent > 0`) is automatically an
ordinary-resolution simple majority (`> 1/2` of `totalPresent`). -/
theorem special_majority_implies_ordinary (yes totalPresent : Nat)
    (h : specialMajority yes totalPresent = true) :
    ordinaryResolutionPasses yes totalPresent = true := by
  dsimp only [specialMajority] at h
  have hpos : 0 < totalPresent := of_decide_eq_true (z_and_left h)
  have h34 : 3 * totalPresent ≤ 4 * yes := of_decide_eq_true (z_and_right h)
  dsimp only [ordinaryResolutionPasses]
  rw [decide_eq_true hpos, Bool.true_and]
  apply decide_eq_true
  have hlt : 2 * totalPresent < 3 * totalPresent := by
    have e : 3 * totalPresent = 2 * totalPresent + totalPresent := Nat.succ_mul 2 totalPresent
    rw [e]
    exact Nat.lt_add_of_pos_right hpos
  have h24 : 2 * totalPresent < 4 * yes := Nat.lt_of_lt_of_le hlt h34
  have h4 : 4 * yes = 2 * (2 * yes) := z_mul_assoc 2 2 yes
  rw [h4] at h24
  exact z_lt_of_mul_lt_mul_left h24

theorem special_resolution_needs_notice (yes totalPresent noticeDays : Nat)
    (h : specialResolutionPasses yes totalPresent noticeDays false = true) :
    specialResolutionNoticeDays ≤ noticeDays := by
  dsimp only [specialResolutionPasses] at h
  rw [Bool.or_false] at h
  have h' := z_and_right h
  exact of_decide_eq_true h'

theorem special_resolution_short_notice_unanimous (yes totalPresent noticeDays : Nat)
    (hm : specialMajority yes totalPresent = true) :
    specialResolutionPasses yes totalPresent noticeDays true = true := by
  dsimp only [specialResolutionPasses]
  rw [hm, Bool.or_true]
  rfl

/-! ## 2. Minimum members (s. 14) and minimum directors (s. 154) -/

inductive CompanyClass where
  | singleMember
  | privateOther
  | publicUnlisted
  | publicListed
  deriving DecidableEq, Repr

def sec14Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 14(1)(a)–(c)"
    pdfFile := companiesPdf
    pdfPage := 48
    verbatim := "(a) three or more persons associated for any lawful purpose may, by subscribing their names to a memorandum of association and complying with the requirements of this Act in respect of registration, form a public company; or | (b) two or more persons so associated may in the like manner form a private company; or | (c) one person may form a single member company" }

/-- Minimum number of subscribers (members) required to form a company of the class. -/
def minMembers : CompanyClass → Nat
  | .singleMember   => 1
  | .privateOther   => 2
  | .publicUnlisted => 3
  | .publicListed   => 3

def sec154Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 154(1)"
    pdfFile := companiesPdf
    pdfPage := 116
    verbatim := "(a) a single member company shall have at least one director; | (b) every other private company shall have not less than two directors; | (c) a public company other than a listed company shall have not less than three directors; and | (d) a listed company shall have not less than seven directors:" }

def minDirectors : CompanyClass → Nat
  | .singleMember   => 1
  | .privateOther   => 2
  | .publicUnlisted => 3
  | .publicListed   => 7

def boardSizeCompliant (c : CompanyClass) (directors : Nat) : Bool :=
  decide (minDirectors c ≤ directors)

theorem min_members_values :
    minMembers .singleMember = 1 ∧ minMembers .privateOther = 2 ∧
    minMembers .publicUnlisted = 3 ∧ minMembers .publicListed = 3 := by
  decide +kernel

theorem min_directors_values :
    minDirectors .singleMember = 1 ∧ minDirectors .privateOther = 2 ∧
    minDirectors .publicUnlisted = 3 ∧ minDirectors .publicListed = 7 := by
  decide +kernel

theorem six_directors_not_enough_for_listed : boardSizeCompliant .publicListed 6 = false := by
  decide +kernel

theorem seven_directors_suffice_for_listed : boardSizeCompliant .publicListed 7 = true := by
  decide +kernel

/-- Minimum board size never decreases along the class ladder single ≤ private ≤ unlisted ≤ listed. -/
theorem min_directors_monotone :
    minDirectors .singleMember ≤ minDirectors .privateOther ∧
    minDirectors .privateOther ≤ minDirectors .publicUnlisted ∧
    minDirectors .publicUnlisted ≤ minDirectors .publicListed := by
  decide +kernel

/-! ## 3. AGM (s. 132), EGM requisition (s. 133), quorum (s. 135) -/

def sec132Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 132(1), (3)"
    pdfFile := companiesPdf
    pdfPage := 105
    verbatim := "Every company, shall hold, an annual general meeting within sixteen months from the date of its incorporation and thereafter once in every calendar year within a period of one hundred and twenty days following the close of its financial year: | Provided that, in the case of a listed company, the Commission, and, in any other case, the registrar, may for any special reason extend the time within which any annual general meeting, shall be held by a period not exceeding thirty days. | (3) The notice of an annual general meeting shall be sent to the members and every person who is entitled to receive notice of general meetings at least twenty-one days before the date fixed for the meeting:" }

def firstAgmMonths : Nat := 16
def agmDaysAfterFinancialYear : Nat := 120
def agmMaxExtensionDays : Nat := 30
def agmNoticeDays : Nat := 21

/-- Latest permissible AGM day after financial-year close (with any extension `ext ≤ 30`).
Note: per s. 132(4), section 132 does not apply to a single-member company. -/
def agmLatestDay (ext : Nat) : Nat :=
  agmDaysAfterFinancialYear + min ext agmMaxExtensionDays

theorem agm_latest_day_bounded (ext : Nat) : agmLatestDay ext ≤ 150 := by
  dsimp only [agmLatestDay, agmDaysAfterFinancialYear, agmMaxExtensionDays]
  exact Nat.add_le_add_left (z_min_le_right ext 30) 120

theorem agm_latest_day_max : agmLatestDay 30 = 150 := by
  decide +kernel

def sec133Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 133(3), (5)"
    pdfFile := companiesPdf
    pdfPage := 106
    verbatim := "(3) The board shall, at the requisition made by the members— | (a) in case of a company having share capital, representing not less than one-tenth of the total voting power as on the date of deposit of requisition; | (5) If the board does not proceed within twenty-one days from the date of the requisition being so deposited to cause a meeting to be called, the requisitionists, may themselves call the meeting, but in either case any meeting so called shall be held within ninety days from the date of the deposit of the requisition." }

def egmBoardDeadlineDays : Nat := 21
def egmHoldWithinDays : Nat := 90

/-- Requisitionists hold at least one-tenth of total voting power (`10·req ≥ total`). -/
def requisitionValid (reqPower totalPower : Nat) : Bool :=
  decide (totalPower ≤ 10 * reqPower)

/-- Requisitionists who hold a valid s. 133(3) requisition (`≥ 1/10` voting power) may call
the meeting themselves once the board has not proceeded within 21 days of deposit (with any
meeting so called to be held within 90 days of deposit under s. 133(5)). -/
def requisitionistsMayCall (reqPower totalPower daysSinceDeposit : Nat) (boardProceeded : Bool) : Bool :=
  requisitionValid reqPower totalPower &&
    decide (egmBoardDeadlineDays < daysSinceDeposit) && !boardProceeded

theorem requisition_exact_tenth (req : Nat) : requisitionValid req (10 * req) = true := by
  dsimp only [requisitionValid]
  exact decide_eq_true (Nat.le_refl _)

theorem requisition_below_tenth_invalid (req total : Nat) (h : 10 * req < total) :
    requisitionValid req total = false := by
  dsimp only [requisitionValid]
  exact decide_eq_false (Nat.not_le_of_gt h)

theorem requisitionists_wait_21_days (req total d : Nat) (h : d ≤ 21) :
    requisitionistsMayCall req total d false = false := by
  dsimp only [requisitionistsMayCall, egmBoardDeadlineDays]
  rw [decide_eq_false (Nat.not_lt_of_ge h)]
  cases requisitionValid req total <;> rfl

theorem requisitionists_may_call_after_21_days (req total d : Nat)
    (hvalid : requisitionValid req total = true) (h : 21 < d) :
    requisitionistsMayCall req total d false = true := by
  dsimp only [requisitionistsMayCall, egmBoardDeadlineDays]
  rw [hvalid, decide_eq_true h]
  rfl

def sec135Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 135(1)(a)"
    pdfFile := companiesPdf
    pdfPage := 108
    verbatim := "(a) in the case of a public listed company, unless the articles provide for a larger number, not less than ten members present personally, or through video-link who represent not less than twenty-five percent of the total voting power, either of their own account or as proxies;" }

def sec135OtherText : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 135(1)(b)"
    pdfFile := companiesPdf
    pdfPage := 109
    verbatim := "(b) in the case of any other company having share capital, unless the articles provide for a larger number, two members present personally, or through video-link who represent not less than twenty-five percent of the total voting power, either of their own account or as proxies;" }

/-- Statutory-minimum quorum (articles may require more; adjourned meetings are governed
separately by the s. 135(1) proviso) for a company with share capital: listed needs ≥ 10
members, others ≥ 2, collectively representing ≥ 25% (`4·presentPower ≥ totalPower`). -/
def quorumMet (listed : Bool) (membersPresent presentPower totalPower : Nat) : Bool :=
  decide ((if listed then 10 else 2) ≤ membersPresent) && decide (totalPower ≤ 4 * presentPower)

theorem listed_quorum_implies_other_quorum (m p t : Nat)
    (h : quorumMet true m p t = true) : quorumMet false m p t = true := by
  dsimp only [quorumMet] at h ⊢
  have h1 := z_and_left h
  have h2 := z_and_right h
  have h1' : 10 ≤ m := of_decide_eq_true h1
  rw [h2, Bool.and_true]
  exact decide_eq_true (Nat.le_trans (by decide : 2 ≤ 10) h1')

/-- Exactly one quarter of the voting power (`t` of `4t`) with two members is a quorum. -/
theorem quorum_two_members_quarter_unlisted (t : Nat) :
    quorumMet false 2 t (4 * t) = true := by
  dsimp only [quorumMet]
  rw [decide_eq_true (Nat.le_refl (4 * t))]
  rfl

/-! ## 4. Section 286 — oppression / mismanagement petition -/

def sec286Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 286(1)"
    pdfFile := companiesPdf
    pdfPage := 195
    verbatim := "If any member or members holding not less than ten percent of the issued share capital of a company, or a creditor or creditors having interest equivalent in amount to not less than ten percent of the paid up capital of the company, complains, or complain" }

/-- Member standing: holds at least 10 % of issued share capital (`10·held ≥ issued`). -/
def petitionStanding (held issued : Nat) : Bool :=
  decide (issued ≤ 10 * held)

theorem petition_exact_ten_percent (h : Nat) : petitionStanding h (10 * h) = true := by
  dsimp only [petitionStanding]
  exact decide_eq_true (Nat.le_refl _)

theorem petition_below_ten_percent (held issued : Nat) (h : 10 * held < issued) :
    petitionStanding held issued = false := by
  dsimp only [petitionStanding]
  exact decide_eq_false (Nat.not_le_of_gt h)

/-! ## 5. Section 159(5) — cumulative voting -/

def sec159Sub5Text : StatutoryText :=
  { act := "Companies Act, 2017 (XIX of 2017)"
    citation := "Section 159(5)(a)–(b)"
    pdfFile := companiesPdf
    pdfPage := 118
    verbatim := "(a) a member shall have such number of votes as is equal to the product of the number of voting shares or securities held by him and the number of directors to be elected; | (b) a member may give all his votes to a single candidate or divide them between more than one of the candidates in such manner as he may choose;" }

/-- Votes of a member holding `shares` when `seats` directors are to be elected. -/
def cumulativeVotes (shares seats : Nat) : Nat := shares * seats

/-- Sum of a list of candidate tallies. -/
def tallySum : List Nat → Nat
  | []      => 0
  | a :: l  => a + tallySum l

/-- Number of candidates whose tally is at least `v`. -/
def countAtLeast (v : Nat) : List Nat → Nat
  | []      => 0
  | a :: l  => (if v ≤ a then 1 else 0) + countAtLeast v l

theorem count_mul_le_sum (v : Nat) (l : List Nat) : countAtLeast v l * v ≤ tallySum l := by
  induction l with
  | nil => exact Nat.le_of_eq (Nat.zero_mul v)
  | cons a l ih =>
    dsimp only [countAtLeast, tallySum]
    by_cases h : v ≤ a
    · rw [if_pos h, z_add_mul, Nat.one_mul]
      exact Nat.add_le_add h ih
    · rw [if_neg h, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- **Seat guarantee (sufficiency).** Bloc holds `s` shares, rivals hold `o`, `N` seats, and
`k + r = N + 1`. If the bloc puts `v` votes on each of `k` candidates (`k·v ≤ s·N`, feasible by
s. 159(5)(a)–(b)) and `o·N < r·v`, then fewer than `r` rival candidates reach `v`, i.e.
`rivals-at-or-above-v + k ≤ N`: all `k` bloc candidates are elected even if every tie is lost. -/
theorem cumulative_seat_guarantee (s o N k r v : Nat) (hkr : k + r = N + 1)
    (_hfeas : k * v ≤ s * N) (rivals : List Nat) (hsum : tallySum rivals ≤ o * N)
    (hwin : o * N < r * v) : countAtLeast v rivals + k ≤ N := by
  have h1 : countAtLeast v rivals < r := by
    by_cases h : r ≤ countAtLeast v rivals
    · have h2 : r * v ≤ countAtLeast v rivals * v := Nat.mul_le_mul_right v h
      have h3 := Nat.le_trans h2 (count_mul_le_sum v rivals)
      exact absurd (Nat.lt_of_lt_of_le hwin (Nat.le_trans h3 hsum)) (Nat.lt_irrefl _)
    · exact Nat.lt_of_not_ge h
  have h4 : countAtLeast v rivals + k < r + k := Nat.add_lt_add_right h1 k
  rw [Nat.add_comm r k, hkr] at h4
  exact Nat.le_of_lt_succ h4

/-- **Exact threshold.** If `k > 0`, `N > 0`, `k + r = N + 1` and `k·v = s·N`, then
`o·N < r·v ↔ k·o < r·s`. -/
theorem winning_margin_iff (s o N k r v : Nat) (hkr : k + r = N + 1) (hk : 0 < k) (hN : 0 < N)
    (hv : k * v = s * N) : o * N < r * v ↔ k * o < r * s := by
  have e1 : k * (r * v) = (r * s) * N := by
    rw [← z_mul_assoc, Nat.mul_comm k r, z_mul_assoc, hv, ← z_mul_assoc]
  have e2 : k * (o * N) = (k * o) * N := by rw [← z_mul_assoc]
  have _ := hkr
  constructor
  · intro h
    have h' := z_mul_lt_mul_left hk h
    rw [e1, e2] at h'
    exact z_lt_of_mul_lt_mul_right h'
  · intro h
    have h' := z_mul_lt_mul_right hN h
    rw [← e1, ← e2] at h'
    exact z_lt_of_mul_lt_mul_left h'

/-- **Headline threshold.** With `T = s + o` total voting shares and `k + r = N + 1`:
`k·o < r·s  ↔  k·T < s·(N+1)`. -/
theorem threshold_forms (s o N k r : Nat) (hkr : k + r = N + 1) :
    k * o < r * s ↔ k * (s + o) < s * (N + 1) := by
  have e1 : s * (N + 1) = k * s + r * s := by
    rw [← hkr, Nat.mul_comm s, z_add_mul]
  rw [Nat.mul_add, e1]
  exact (Nat.add_lt_add_iff_left).symm

/-- **Seat guarantee at the exact threshold** `s·(N+1) > k·T` (`T = s + o`): when `k ∣ s·N`
(votes split evenly, `v = s·N/k`), the bloc is guaranteed `k` of the `N` seats against any
rival distribution. -/
theorem cumulative_seat_guarantee_threshold (s o N k r v : Nat) (hkr : k + r = N + 1)
    (hk : 0 < k) (hN : 0 < N) (hv : k * v = s * N)
    (hT : k * (s + o) < s * (N + 1)) (rivals : List Nat)
    (hsum : tallySum rivals ≤ o * N) : countAtLeast v rivals + k ≤ N := by
  have h1 : k * o < r * s := (threshold_forms s o N k r hkr).2 hT
  have h2 : o * N < r * v := (winning_margin_iff s o N k r v hkr hk hN hv).2 h1
  exact cumulative_seat_guarantee s o N k r v hkr (Nat.le_of_eq hv) rivals hsum h2

/-- **Tightness (hostile splitting).** If `s·(N+1) ≤ k·T` (`T = s + o`) then for any weakest
bloc tally `m` among `k` bloc candidates (`k·m ≤ s·N`), the rivals can field `r = N+1−k`
candidates each with tally `m` (total `r·m ≤ o·N`), so the weakest bloc candidate is tied by
`N` others and the `k` seats are not guaranteed. -/
theorem cumulative_threshold_tight (s o N k r m : Nat) (hkr : k + r = N + 1) (hk : 0 < k)
    (hle : k * (s + o) ≥ s * (N + 1)) (hm : k * m ≤ s * N) : r * m ≤ o * N := by
  have h1 : ¬ (k * (s + o) < s * (N + 1)) := Nat.not_lt_of_ge hle
  have h2 : ¬ (k * o < r * s) := fun h => h1 ((threshold_forms s o N k r hkr).1 h)
  have h3 : r * s ≤ k * o := Nat.le_of_not_gt h2
  have h4 : k * (r * m) ≤ k * (o * N) := by
    have a1 : k * (r * m) = r * (k * m) := by
      rw [← z_mul_assoc, Nat.mul_comm k r, z_mul_assoc]
    have a2 : r * (k * m) ≤ r * (s * N) := Nat.mul_le_mul_left r hm
    have a3 : r * (s * N) = (r * s) * N := (z_mul_assoc r s N).symm
    have a4 : (r * s) * N ≤ (k * o) * N := Nat.mul_le_mul_right N h3
    have a5 : (k * o) * N = k * (o * N) := z_mul_assoc k o N
    rw [a1]
    rw [a3] at a2
    rw [a5] at a4
    exact Nat.le_trans a2 a4
  exact Nat.le_of_mul_le_mul_left h4 hk

end Statutes.Companies
