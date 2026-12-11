import Statutes.Source

/-! # Intellectual Property — Copyright, Patents, and Trade Marks: Duration, Expiry, Renewal
Formalization of the exact statutory terms of protection in Pakistan's three core
intellectual property statutes, taken from the official Pakistan Code PDFs:

1. **Copyright Ordinance, 1962** — ss. 18–23 (fifty-year terms counted from the beginning of
   the calendar year next following death / publication / creation), s. 24(2) (twenty-five-year
   broadcast right), s. 24A(3) (fifty years from the *end* of the fixation year).
2. **Patents Ordinance, 2000** — s. 31 (twenty years from the filing date), s. 32 (lapse for
   unpaid renewal fee, extension of at most six months), s. 40 (patent of addition),
   s. 45 (restoration within eighteen months; six-month intervening-rights window).
3. **Trade Marks Ordinance, 2001** — s. 34 (ten-year registration, renewable for further
   ten-year periods), s. 35 (renewal runs from the previous expiry; grace period of not less
   than six months; removal on non-renewal), s. 92G (international registration).

## Time model
Time is a month index `m : Nat` counted from January of year `0`; calendar year `y`
occupies the months `12 * y + k` for `k < 12`. Every protection right is modelled by the
first month in which it no longer subsists (its *end*); the right subsists at `m` iff
`m < end`. Day-level precision within a month is abstracted away. No division is used, so
every theorem stays axiom-free.

Every formalized rule sits beside its verbatim `StatutoryText`. All theorems are
kernel-checked with zero axioms. -/

namespace Statutes.IntellectualProperty

private def copyrightPdf : String :=
  "pdfs/administratorc8dc84cf91fcedf0a4a00fc2710945a1-4838ac0543b7.pdf"

private def patentsPdf : String :=
  "pdfs/administrator6b30eb225e07601de7078671e1cc7022-8df390499287.pdf"

private def tradeMarksPdf : String :=
  "pdfs/administratora4ef8d40e3d97faef49343d2242e0c3a-f34cbe1caf4e.pdf"

/-! ## 0. Calendar-year term arithmetic -/

/-- Month index of the beginning of calendar year `y`. -/
def yearStart (y : Nat) : Nat := 12 * y

/-- End month of a right that "shall subsist until `N` years from the beginning of the calendar
year next following the year" `E`: the first month of calendar year `E + 1 + N`. -/
def calendarTermEnd (E N : Nat) : Nat := yearStart (E + 1 + N)

theorem calendarTermEnd_eq (E N : Nat) :
    calendarTermEnd E N = 12 * E + 12 + 12 * N := by
  dsimp only [calendarTermEnd, yearStart]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]

/-- **Exact calendar-year expiry:** a right of `N` years counted from the beginning of the
calendar year next following year `E` subsists in every month of calendar years up to and
including `E + N`, and in no month of any later calendar year. -/
theorem calendar_term_subsists_iff (E N y k : Nat) (hk : k < 12) :
    12 * y + k < calendarTermEnd E N ↔ y ≤ E + N := by
  have hEnd : calendarTermEnd E N = 12 * (E + N + 1) := by
    dsimp only [calendarTermEnd, yearStart]
    rw [Nat.add_right_comm E 1 N]
  rw [hEnd]
  constructor
  · intro hlt
    by_cases hy : y ≤ E + N
    · exact hy
    · have hge : E + N + 1 ≤ y := Nat.lt_of_not_ge hy
      have h12 : 12 * (E + N + 1) ≤ 12 * y + k :=
        Nat.le_trans (Nat.mul_le_mul_left 12 hge) (Nat.le_add_right (12 * y) k)
      exact absurd hlt (Nat.not_lt_of_ge h12)
  · intro hy
    have h1 : 12 * y + k < 12 * (y + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left hk (12 * y)
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 12 (Nat.add_le_add_right hy 1))

/-- **Effective length of a calendar-year term:** for a triggering event in month `k < 12` of
calendar year `E`, an `N`-year calendar term lasts strictly more than `N` full years and at
most `N + 1` years from the event itself. -/
theorem calendar_term_length_bounds (E N k : Nat) (hk : k < 12) :
    12 * E + k + 12 * N < calendarTermEnd E N ∧
    calendarTermEnd E N ≤ 12 * E + k + 12 * (N + 1) := by
  rw [calendarTermEnd_eq]
  constructor
  · exact Nat.add_lt_add_right (Nat.add_lt_add_left hk (12 * E)) (12 * N)
  · rw [Nat.mul_succ, Nat.add_assoc (12 * E) 12 (12 * N), Nat.add_comm 12 (12 * N)]
    exact Nat.add_le_add_right (Nat.le_add_right (12 * E) k) (12 * N + 12)

/-- **Monotonicity:** a later triggering year and a longer term never shorten protection. -/
theorem calendar_term_end_mono {E E' N N' : Nat} (hE : E ≤ E') (hN : N ≤ N') :
    calendarTermEnd E N ≤ calendarTermEnd E' N' :=
  Nat.mul_le_mul_left 12 (Nat.add_le_add (Nat.add_le_add_right hE 1) hN)

/-- **Strict monotonicity in the term:** a strictly longer statutory term strictly outlasts. -/
theorem calendar_term_end_strict {N N' : Nat} (E : Nat) (hN : N < N') :
    calendarTermEnd E N < calendarTermEnd E N' :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hN (E + 1)) (by decide)

/-- Additivity: extending an `N`-year calendar term by `M` more years adds exactly `12 * M`
months. -/
theorem calendar_term_end_add (E N M : Nat) :
    calendarTermEnd E N + 12 * M = calendarTermEnd E (N + M) := by
  dsimp only [calendarTermEnd, yearStart]
  rw [← Nat.mul_add, Nat.add_assoc (E + 1) N M]

/-! ## 1. Copyright Ordinance, 1962 — ss. 18–23 (Fifty-Year Terms) -/

def sec18Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 18 and Explanation"
    pdfFile := copyrightPdf
    pdfPage := 18
    verbatim := "18. Term of copyright in published literary, dramatic, musical and artistic works.__ Except as otherwise hereinafter provided, copyright shall subsist in any literary, dramatic, musical or artistic work (other than a photograph) published within the life time of the author until fifty years from the beginning of the calendar year next following the year in which the author dies. Explanation.__ In this section, the reference to the author shall, in the case of a work of joint authorship, be construed as a reference to the author who dies last." }

def sec19Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 19(1)"
    pdfFile := copyrightPdf
    pdfPage := 18
    verbatim := "copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the work is first published or, where an adaptation of the work is published in any earlier year, from the beginning of the calendar year next following that year." }

def sec20Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 20(1)–(3)"
    pdfFile := copyrightPdf
    pdfPage := 18
    verbatim := "20. Term of copyright in cinematographic works, records and photographs.__ (1) In the case of a cinematographic work, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the work is published. (2) In the case of a record, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the record is published. (3) In the case of a photograph, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the photograph is published." }

def sec21Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 21(1) and Proviso"
    pdfFile := copyrightPdf
    pdfPage := 18
    verbatim := "21. Term of copyright in anonymous and pseudonymous work.__ (1) In the case of a literary, dramatic, musical or artistic work (other than a Photograph), which is published anonymously or pseudonymously, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the work is first published: Provided that where the identity of the author is disclosed before the expiry of the said period, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the author dies." }

def sec22Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 22(1)–(2)"
    pdfFile := copyrightPdf
    pdfPage := 19
    verbatim := "(1) Copyright in a Government work shall, where Government is the first owner of the copyright therein, subsist until fifty years from the beginning of the calendar year next following the year in which the work is first published. (2) In the case of a work of an international organization to which the provisions of section 53 apply, copyright shall subsist until fifty years from the beginning of the calendar year next following the year in which the work is first published." }

def sec23Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 23(1)–(2)"
    pdfFile := copyrightPdf
    pdfPage := 19
    verbatim := "23. Term of copyright in unpublished work.__ (1) If a work, whose author’s identity is known, is not published posthumously within fifty years after the death of the author, such work shall fall into the public domain after fifty years from the beginning of the calendar year next following the year in which the author dies. (2) If a work, whose author’s identity is not known, is not published within fifty years of its creation, such work shall fall into the public domain after fifty years from the beginning of the calendar year next following the year in which the work is created." }

/-- The uniform copyright term of ss. 18–23: fifty years. -/
def copyrightTermYears : Nat := 50

/-- The year of death of the author who dies last (s. 18 Explanation; joint authorship). -/
def lastDeath : Nat → List Nat → Nat
  | d, []       => d
  | d, e :: es  => max d (lastDeath e es)

/-- Copyright works classified by the section that fixes their term (all years are calendar
years; `disclosure` in s. 21 is the month of disclosure together with the author's death year). -/
inductive CopyrightWork where
  /-- s. 18: published within the author's lifetime; death years of all joint authors. -/
  | publishedInLifetime (authorDeath : Nat) (coAuthorDeaths : List Nat)
  /-- s. 19: posthumous work; first publication and any earlier adaptation publication. -/
  | posthumous (firstPublication : Nat) (adaptationPublication : Option Nat)
  /-- s. 20(1). -/
  | cinematographic (publication : Nat)
  /-- s. 20(2). -/
  | record (publication : Nat)
  /-- s. 20(3). -/
  | photograph (publication : Nat)
  /-- s. 21: anonymous/pseudonymous; optional `(disclosureMonth, authorDeathYear)`. -/
  | anonymous (firstPublication : Nat) (disclosure : Option (Nat × Nat))
  /-- s. 22(1). -/
  | government (firstPublication : Nat)
  /-- s. 22(2). -/
  | internationalOrganization (firstPublication : Nat)
  /-- s. 23(1): unpublished, author known. -/
  | unpublishedKnownAuthor (authorDeath : Nat)
  /-- s. 23(2): unpublished, author unknown. -/
  | unpublishedUnknownAuthor (creation : Nat)
  deriving Repr

/-- s. 19(1): the publication year that starts the clock — the earlier adaptation year if any. -/
def posthumousTrigger (firstPublication : Nat) : Option Nat → Nat
  | none   => firstPublication
  | some a => min a firstPublication

/-- s. 21(1) and Proviso: publication year, unless the author's identity is disclosed before the
expiry of the publication-based period, in which case the author's death year. -/
def anonymousTrigger (firstPublication : Nat) : Option (Nat × Nat) → Nat
  | none => firstPublication
  | some (disclosureMonth, death) =>
      if disclosureMonth < calendarTermEnd firstPublication copyrightTermYears then death
      else firstPublication

/-- The calendar year from whose following year the fifty-year term is counted. -/
def copyrightTrigger : CopyrightWork → Nat
  | .publishedInLifetime d ds       => lastDeath d ds
  | .posthumous p a                 => posthumousTrigger p a
  | .cinematographic p              => p
  | .record p                       => p
  | .photograph p                   => p
  | .anonymous p disc               => anonymousTrigger p disc
  | .government p                   => p
  | .internationalOrganization p    => p
  | .unpublishedKnownAuthor d       => d
  | .unpublishedUnknownAuthor c     => c

/-- First month in which the copyright no longer subsists. -/
def copyrightEnd (w : CopyrightWork) : Nat :=
  calendarTermEnd (copyrightTrigger w) copyrightTermYears

/-- **Exact copyright expiry (ss. 18–23):** for every category of work, copyright subsists in
every month of calendar years up to and including `trigger + 50`, and lapses on 1 January of
`trigger + 51`. -/
theorem copyright_subsists_iff (w : CopyrightWork) (y k : Nat) (hk : k < 12) :
    12 * y + k < copyrightEnd w ↔ y ≤ copyrightTrigger w + 50 :=
  calendar_term_subsists_iff (copyrightTrigger w) 50 y k hk

/-- s. 18 Explanation: each joint author's death year is at most the last death year. -/
theorem lastDeath_ge_mem (d : Nat) (ds : List Nat) : ∀ e, e ∈ d :: ds → e ≤ lastDeath d ds := by
  induction ds generalizing d with
  | nil =>
    intro e he
    cases he with
    | head => exact Nat.le_refl _
    | tail _ h => cases h
  | cons x xs ih =>
    intro e he
    cases he with
    | head => exact z_le_max_left _ (lastDeath x xs)
    | tail _ h => exact Nat.le_trans (ih x e h) (z_le_max_right d (lastDeath x xs))

/-- **s. 18 Joint Authorship:** copyright in a jointly authored work outlasts the
life-plus-fifty term computed for *any* individual joint author. -/
theorem s18_joint_authorship_outlasts_each_author (d : Nat) (ds : List Nat) (e : Nat)
    (he : e ∈ d :: ds) :
    calendarTermEnd e 50 ≤ copyrightEnd (.publishedInLifetime d ds) :=
  calendar_term_end_mono (lastDeath_ge_mem d ds e he) (Nat.le_refl 50)

/-- **s. 18 vs. publication-based terms:** for a work published within the author's lifetime
(publication year `≤` death year), the life-plus-fifty term is never shorter than the
publication-plus-fifty term of s. 20 / s. 22. -/
theorem s18_life_term_ge_publication_term (pub death : Nat) (h : pub ≤ death) :
    copyrightEnd (.government pub) ≤ copyrightEnd (.publishedInLifetime death []) :=
  calendar_term_end_mono h (Nat.le_refl 50)

/-- **s. 19 Earlier adaptation:** publication of an adaptation in an earlier year can only
bring the expiry of a posthumous work forward, never postpone it. -/
theorem s19_earlier_adaptation_never_extends (p : Nat) (a : Option Nat) :
    copyrightEnd (.posthumous p a) ≤ copyrightEnd (.posthumous p none) := by
  cases a with
  | none => exact Nat.le_refl _
  | some a => exact calendar_term_end_mono (z_min_le_right a p) (Nat.le_refl 50)

/-- **s. 21 Proviso — disclosure after expiry is ineffective:** if the author's identity is
disclosed only after the publication-based term has run out, the term stays publication-based. -/
theorem s21_late_disclosure_ineffective (p disclosureMonth death : Nat)
    (hlate : calendarTermEnd p 50 ≤ disclosureMonth) :
    copyrightEnd (.anonymous p (some (disclosureMonth, death))) =
    copyrightEnd (.anonymous p none) := by
  dsimp only [copyrightEnd, copyrightTrigger, anonymousTrigger, copyrightTermYears]
  rw [if_neg (Nat.not_lt_of_ge hlate)]

/-- **s. 21 Proviso — timely disclosure switches to life-plus-fifty, in either direction:**
read literally, disclosure before expiry re-anchors the term to the author's death year. This
extends protection when the author outlives publication, but *shortens* it when the author had
died before the anonymous publication (e.g. published 2000, author died 1990, disclosed 2001:
expiry moves from 1 January 2051 to 1 January 2041). -/
theorem s21_disclosure_can_extend_or_shorten :
    copyrightEnd (.anonymous 2000 (some (12 * 2001, 2030))) = yearStart 2081 ∧
    copyrightEnd (.anonymous 2000 none) = yearStart 2051 ∧
    copyrightEnd (.anonymous 2000 (some (12 * 2001, 1990))) = yearStart 2041 := by
  decide +kernel

/-- **s. 20(3) Photographs are publication-based:** a photograph's copyright depends only on
its publication year, never on the photographer's life (photographs are excluded from s. 18). -/
theorem s20_photograph_term (p y k : Nat) (hk : k < 12) :
    12 * y + k < copyrightEnd (.photograph p) ↔ y ≤ p + 50 :=
  copyright_subsists_iff (.photograph p) y k hk

/-! ## 2. Copyright Ordinance, 1962 — s. 24(2) Broadcasts and s. 24A(3) Performers/Phonograms -/

def sec24Text : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 24(1)–(2)"
    pdfFile := copyrightPdf
    pdfPage := 20
    verbatim := "24. Rights of broadcasting organizations.__ (1) Broadcasting organizations shall enjoy the right to authorize__ (a) the rebroadcasting of their broadcasts; (b) the fixation of their broadcasts; and (c) the copying of fixations made of their broadcasts. (2) This right shall subsist until twenty-five years from the beginning of the calendar year next following the year in which the broadcast took place." }

def sec24ATermText : StatutoryText :=
  { act := "Copyright Ordinance, 1962 (XXXIV of 1962)"
    citation := "Section 24A(3) (inserted by Ordinance LIII of 2000)"
    pdfFile := copyrightPdf
    pdfPage := 20
    verbatim := "(3) The rights specified in sub-sections (1) and (2) shall subsist for a period of fifty years computed from the end of the calendar year in which fixation was made or performance took place." }

def broadcastTermYears : Nat := 25

/-- s. 24(2): end month of the broadcasting right for a broadcast in calendar year `b`. -/
def broadcastEnd (b : Nat) : Nat := calendarTermEnd b broadcastTermYears

/-- s. 24A(3): end month of performers' / phonogram producers' rights — fifty years computed
from the *end* of the calendar year `f` of fixation or performance. -/
def performerEnd (f : Nat) : Nat := yearStart (f + 1) + 12 * 50

/-- **s. 24A(3) ≡ s. 20 arithmetic:** "fifty years computed from the end of the calendar year"
yields exactly the same expiry as "fifty years from the beginning of the calendar year next
following", e.g. as for a record under s. 20(2). -/
theorem s24A_end_of_year_equals_next_year_start (f : Nat) :
    performerEnd f = copyrightEnd (.record f) := by
  dsimp only [performerEnd, copyrightEnd, copyrightTrigger, calendarTermEnd, yearStart,
    copyrightTermYears]
  rw [← Nat.mul_add]

/-- **Broadcast vs. Copyright (exact gap):** for the same calendar year, the fifty-year
copyright outlasts the twenty-five-year broadcasting right by exactly 25 years (300 months). -/
theorem s24_broadcast_plus_25y_eq_copyright (y : Nat) :
    broadcastEnd y + 12 * 25 = copyrightEnd (.cinematographic y) :=
  calendar_term_end_add y 25 25

/-! ## 3. Patents Ordinance, 2000 — ss. 31, 32, 40, 45 -/

def sec31Text : StatutoryText :=
  { act := "Patents Ordinance, 2000 (LXI of 2000)"
    citation := "Section 31"
    pdfFile := patentsPdf
    pdfPage := 24
    verbatim := "31. Term of patent. The term of a patent under this Ordinance shall be twenty years from the filing date." }

def patentTermYears : Nat := 20

/-- s. 31: end month of a patent filed in month `f` (twenty years from the filing date). -/
def patentEnd (f : Nat) : Nat := f + 12 * patentTermYears

def sec32Text : StatutoryText :=
  { act := "Patents Ordinance, 2000 (LXI of 2000)"
    citation := "Section 32(1)–(2)"
    pdfFile := patentsPdf
    pdfPage := 25
    verbatim := "32. Grant of patents to be subjected to certain conditions.—(1) Notwithstanding anything in section 31, a patent shall cease to have effect on the expiration of a period for the payment of any renewal fee if that fee is not paid within the prescribed period or within the period as extended under this section. (2) The period prescribed for the payment of any renewal fee shall be extended to such period not being more than six months if the request is made to the Controller and the renewal fee and the prescribed additional fee is paid before the expiration of the extended period." }

/-- s. 32(2): the renewal-fee extension is capped at six months. -/
def patentFeeExtensionCap : Nat := 6

/-- s. 32(1)–(2): `due + min ext 6` is the **latest permissible late-payment deadline** for a
renewal fee due at month `due`, given a requested extension of `ext` months (capped at six).
If the fee goes unpaid, ss. 45(3)(a) and 45(5) date the cessation of effect to the end of the
prescribed period `due`, not to `due + 6`; the extended date is the last month in which the fee
(with the additional fee) can still be paid so as to avoid cessation. -/
def feeLapseMonth (due ext : Nat) : Nat := due + min ext patentFeeExtensionCap

/-- Month in which the patent ceases: the s. 31 term end, or earlier fee lapse under s. 32. -/
def patentCesser (f : Nat) : Option Nat → Nat
  | none   => patentEnd f
  | some c => min (patentEnd f) c

/-- **s. 31 exact term:** a patent filed in month `f` is in force exactly in months `< f + 240`. -/
theorem s31_patent_term_240_months (f : Nat) : patentEnd f = f + 240 := rfl

/-- **s. 32 "Notwithstanding anything in section 31" cuts one way only:** no renewal-fee
history can keep a patent in force past twenty years from filing. -/
theorem s32_fees_never_extend_term (f : Nat) (lapse : Option Nat) :
    patentCesser f lapse ≤ patentEnd f := by
  cases lapse with
  | none => exact Nat.le_refl _
  | some c => exact z_min_le_left (patentEnd f) c

/-- **s. 32(2) cap:** however long an extension is requested, an unpaid renewal fee causes
lapse no later than six months after the prescribed period. -/
theorem s32_extension_at_most_six_months (due ext : Nat) :
    feeLapseMonth due ext ≤ due + 6 :=
  Nat.add_le_add_left (z_min_le_right ext patentFeeExtensionCap) due

def sec40Text : StatutoryText :=
  { act := "Patents Ordinance, 2000 (LXI of 2000)"
    citation := "Section 40(1)"
    pdfFile := patentsPdf
    pdfPage := 28
    verbatim := "40. Term of patents of addition.—(1) A patent of addition shall be granted for a term equal to that of the patent for the main invention, or so much thereof as is unexpired, and shall remain in force during that term or until the previous cesser of the patent for the main invention and no longer:" }

/-- s. 40(1) and Proviso (b): a patent of addition ends with the patent for the main invention,
unless, on revocation of the main patent, the court or Controller orders that it continues as an
independent patent for the remainder of the term of the patent for the main invention
(`independentOrderOnRevocation = true`), in which case it runs up to `patentEnd mainFiling`. -/
def additionCesser (mainFiling : Nat) (mainLapse : Option Nat)
    (independentOrderOnRevocation : Bool) : Nat :=
  if independentOrderOnRevocation then patentEnd mainFiling
  else patentCesser mainFiling mainLapse

/-- **s. 40(1) Patent of addition:** a patent of addition filed in any month `a ≥ f` never runs
for more than twenty years from its own filing and never exceeds the main patent's 20-year
statutory term (and ends with the main patent unless converted to an independent patent on
revocation under s. 40(1) Proviso (b)). -/
theorem s40_addition_bounded (f a : Nat) (lapse : Option Nat) (ind : Bool) (h : f ≤ a) :
    additionCesser f lapse ind ≤ patentEnd f ∧ additionCesser f lapse ind ≤ patentEnd a := by
  have hle : patentEnd f ≤ patentEnd a := Nat.add_le_add_right h _
  cases ind with
  | true =>
    exact ⟨Nat.le_refl _, hle⟩
  | false =>
    exact ⟨s32_fees_never_extend_term f lapse,
      Nat.le_trans (s32_fees_never_extend_term f lapse) hle⟩

def sec45Sub1Text : StatutoryText :=
  { act := "Patents Ordinance, 2000 (LXI of 2000)"
    citation := "Section 45(1)"
    pdfFile := patentsPdf
    pdfPage := 30
    verbatim := "45. Restoration of lapsed patents.—(1) Where a patent has ceased to have effect by reason of a failure to pay any renewal fee within the prescribed period, an application for the restoration of the patent may be made to the Controller under this section within eighteen months from the date on which the patent ceased to have effect." }

def sec45Sub5Text : StatutoryText :=
  { act := "Patents Ordinance, 2000 (LXI of 2000)"
    citation := "Section 45(5)"
    pdfFile := patentsPdf
    pdfPage := 31
    verbatim := "(5) Where an order is made under this section and, between the end of the period of six months beginning with the date when the patent concerned ceased to have effect and the date of the application under this section, any person has begun in good faith to use the patented invention has made effective and serious preparations to make use of the invention, he shall, after the order comes into force, have the right to make use of the invention and the said use shall not amount to an infringement of the patent concerned." }

/-- s. 45(1): last month (exclusive) for applying to restore a patent that ceased at month `c`. -/
def restorationDeadline (c : Nat) : Nat := c + 18

/-- s. 45(5): month from which good-faith third-party use earns intervening rights. -/
def interveningRightsStart (c : Nat) : Nat := c + 6

/-- **s. 45 Restoration windows:** the eighteen-month restoration window strictly contains the
six-month s. 45(5) safe period, leaving exactly twelve months in which a timely restoration
still carries third-party intervening rights; and a restored patent (lapse erased) still
expires exactly twenty years after filing. -/
theorem s45_restoration_windows (c f : Nat) :
    interveningRightsStart c < restorationDeadline c ∧
    interveningRightsStart c + 12 = restorationDeadline c ∧
    patentCesser f none = f + 240 :=
  ⟨Nat.add_lt_add_left (by decide) c, Nat.add_assoc c 6 12, rfl⟩

/-! ## 4. Trade Marks Ordinance, 2001 — ss. 34, 35, 92G -/

def sec34Text : StatutoryText :=
  { act := "Trade Marks Ordinance, 2001 (XIX of 2001)"
    citation := "Section 34(1)–(2)"
    pdfFile := tradeMarksPdf
    pdfPage := 31
    verbatim := "34. Duration and renewal of registration.___ (1) A trade mark shall be registered for a period of ten years from the date of registration. (2) The Registration may be renewed under section 35 for a further period of ten years." }

def sec35Text : StatutoryText :=
  { act := "Trade Marks Ordinance, 2001 (XIX of 2001)"
    citation := "Section 35(3)–(4), (6)"
    pdfFile := tradeMarksPdf
    pdfPage := 31
    verbatim := "(3) A request for renewal shall he made, along with the renewal fee, before the expiry of the registration as may be prescribed, failing which the request may be made and the renewal fee paid within such further period of not less than six months as may be prescribed in which case an additional renewal fee shall be paid within that period. (4) Renewal shall take effect from the expiry of the previous registration. | (6) If the registration is not renewed in accordance with the provisions of this section, the Registrar shall remove the trade mark from the Register:" }

def trademarkTermYears : Nat := 10

/-- s. 35(3): statutory floor on the prescribed late-renewal grace period, in months. -/
def trademarkGraceFloor : Nat := 6

/-- s. 34(1): end month of the initial registration made in month `r`. -/
def trademarkInitialEnd (r : Nat) : Nat := r + 12 * trademarkTermYears

/-- s. 35(3)–(4), (6): process a sequence of renewal-request months against the running expiry
`exp`, under a prescribed grace period of `g` months. A request is timely iff it is made before
expiry or within the grace period (`q < exp + g`); each timely renewal adds ten years *from the
previous expiry* (s. 35(4)); the first untimely request leaves the mark removed (s. 35(6)). -/
def trademarkRenew (g : Nat) : Nat → List Nat → Nat
  | exp, []      => exp
  | exp, q :: qs => if q < exp + g then trademarkRenew g (exp + 12 * trademarkTermYears) qs else exp

/-- Every request in the sequence is timely relative to the running expiry. -/
def AllTimely (g : Nat) : Nat → List Nat → Prop
  | _, []        => True
  | exp, q :: qs => q < exp + g ∧ AllTimely g (exp + 12 * trademarkTermYears) qs

/-- **s. 34(2) / s. 35(4) Exact renewal arithmetic:** `n` timely renewals extend the
registration by exactly `n` further periods of ten years (120 months each). -/
theorem s35_timely_renewals_exact (g exp : Nat) (qs : List Nat) (h : AllTimely g exp qs) :
    trademarkRenew g exp qs = exp + 120 * qs.length := by
  induction qs generalizing exp with
  | nil => rfl
  | cons q qs ih =>
    have hq : q < exp + g := h.1
    dsimp only [trademarkRenew]
    rw [if_pos hq, ih (exp + 12 * trademarkTermYears) h.2]
    show exp + 120 + 120 * qs.length = exp + 120 * (qs.length + 1)
    rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 120 (120 * qs.length)]

/-- **s. 35(4) Late renewal is not penalised in duration:** a renewal made anywhere in the
window (before expiry, or late within the grace period) runs from the previous expiry, so the
resulting expiry is the same whatever the request month. -/
theorem s35_renewal_runs_from_expiry (g exp q q' : Nat) (hq : q < exp + g) (hq' : q' < exp + g) :
    trademarkRenew g exp [q] = trademarkRenew g exp [q'] := by
  dsimp only [trademarkRenew]
  rw [if_pos hq, if_pos hq']

/-- **s. 35(3) Six-month floor:** a request within six months after expiry is timely under any
lawfully prescribed grace period (which must be `≥ 6` months). -/
theorem s35_six_month_floor_timely (g exp q : Nat) (hg : trademarkGraceFloor ≤ g)
    (hq : q < exp + 6) : q < exp + g :=
  Nat.lt_of_lt_of_le hq (Nat.add_le_add_left hg exp)

/-- **s. 35(6) Removal is final within the renewal mechanism:** once a request falls outside
the window, the mark is removed at its current expiry and no later request revives it (only
the Registrar's discretionary restoration under the proviso could). -/
theorem s35_untimely_request_removes (g exp q : Nat) (qs : List Nat) (hq : exp + g ≤ q) :
    trademarkRenew g exp (q :: qs) = exp := by
  dsimp only [trademarkRenew]
  rw [if_neg (Nat.not_lt_of_ge hq)]

/-- Renewal requests made in the month before each successive expiry. -/
def onTimeRequests : Nat → Nat → List Nat
  | _, 0       => []
  | exp, n + 1 => (exp - 1) :: onTimeRequests (exp + 12 * trademarkTermYears) n

theorem onTimeRequests_timely (g n : Nat) :
    ∀ exp, 0 < exp → AllTimely g exp (onTimeRequests exp n) := by
  induction n with
  | zero => intro exp _; exact True.intro
  | succ n ih =>
    intro exp hexp
    exact ⟨Nat.lt_of_lt_of_le (Nat.sub_lt hexp (by decide)) (Nat.le_add_right exp g),
           ih (exp + 12 * trademarkTermYears) (Nat.lt_of_lt_of_le hexp (Nat.le_add_right exp _))⟩

theorem onTimeRequests_length (n : Nat) : ∀ exp, (onTimeRequests exp n).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro exp; exact congrArg Nat.succ (ih (exp + 12 * trademarkTermYears))

/-- **Trade marks are renewable without limit (ss. 34(2), 35):** for any registration month `r`,
any prescribed grace period `g` and any horizon month `H`, there is a sequence of timely
renewal requests (each made before expiry) that keeps the registration in force beyond `H`.
(Under s. 35(5), after the first renewal the Registrar may require evidence of use in Pakistan;
that evidential condition is not modelled here.) -/
theorem trademark_renewable_beyond_any_horizon (r g H : Nat) :
    ∃ qs, AllTimely g (trademarkInitialEnd r) qs ∧
      H < trademarkRenew g (trademarkInitialEnd r) qs := by
  have hpos : 0 < trademarkInitialEnd r :=
    Nat.lt_of_lt_of_le (by decide : 0 < 120) (Nat.le_add_left 120 r)
  refine ⟨onTimeRequests (trademarkInitialEnd r) H, onTimeRequests_timely g H _ hpos, ?_⟩
  rw [s35_timely_renewals_exact g _ _ (onTimeRequests_timely g H _ hpos),
    onTimeRequests_length H]
  have hH : H ≤ 120 * H := by
    have h1 : 1 * H ≤ 120 * H := Nat.mul_le_mul_right H (by decide)
    rw [Nat.one_mul] at h1
    exact h1
  have h2 : 0 + H < trademarkInitialEnd r + 120 * H := Nat.add_lt_add_of_lt_of_le hpos hH
  rw [Nat.zero_add] at h2
  exact h2

def sec92GText : StatutoryText :=
  { act := "Trade Marks Ordinance, 2001 (XIX of 2001)"
    citation := "Section 92G(1)–(2)"
    pdfFile := tradeMarksPdf
    pdfPage := 62
    verbatim := "92G. Duration and renewal of international registration.___ (1) The international registration of a trade mark at the international bureau shall be for a period of ten years and may be renewed for a period of ten years from the expiry of the preceding period. (2) Subject to payment of a surcharge prescribed by the rules, a grace period of six months shall be allowed for renewal of the international registration." }

/-- s. 92G(2): international-registration grace period, in months. -/
def internationalGraceMonths : Nat := 6

/-- **s. 92G vs. s. 34–35:** an international registration has the same ten-year term and
renewal step as a domestic one, and its fixed six-month grace period is exactly the domestic
statutory floor — so the domestic renewal arithmetic applies to it verbatim. -/
theorem s92G_matches_domestic (exp : Nat) (qs : List Nat)
    (h : AllTimely internationalGraceMonths exp qs) :
    internationalGraceMonths = trademarkGraceFloor ∧
    trademarkRenew internationalGraceMonths exp qs = exp + 120 * qs.length :=
  ⟨rfl, s35_timely_renewals_exact _ exp qs h⟩

/-! ## 5. Cross-Statute Comparisons -/

/-- **Statutory term ladder (in years):** trade mark (10, per period) < patent (20) <
broadcast (25) < copyright (50). -/
theorem ip_term_years_strict_order :
    trademarkTermYears < patentTermYears ∧
    patentTermYears < broadcastTermYears ∧
    broadcastTermYears < copyrightTermYears ∧
    2 * trademarkTermYears = patentTermYears ∧
    2 * broadcastTermYears = copyrightTermYears := by
  decide +kernel

/-- **Exact month-level comparison for a common triggering event.** Let an event occur in
month `t = 12 * Y + k` (`k < 12`): a patent is filed, a broadcast takes place, and a work
(e.g. a cinematographic work) is published. Then
* the initial trade-mark period ends exactly 120 months before the patent;
* the broadcasting right outlasts the patent by at least 61 and at most 72 months;
* the copyright outlasts the broadcasting right by exactly 300 months. -/
theorem ip_common_event_strict_ladder (Y k : Nat) (hk : k < 12) :
    trademarkInitialEnd (12 * Y + k) + 120 = patentEnd (12 * Y + k) ∧
    patentEnd (12 * Y + k) + 61 ≤ broadcastEnd Y ∧
    broadcastEnd Y ≤ patentEnd (12 * Y + k) + 72 ∧
    broadcastEnd Y + 300 = copyrightEnd (.cinematographic Y) := by
  have hB : broadcastEnd Y = 12 * Y + 312 := by
    dsimp only [broadcastEnd, broadcastTermYears]
    rw [calendarTermEnd_eq, Nat.add_assoc]
  have hP : patentEnd (12 * Y + k) = 12 * Y + (k + 240) := Nat.add_assoc (12 * Y) k 240
  refine ⟨Nat.add_assoc (12 * Y + k) 120 120, ?_, ?_, s24_broadcast_plus_25y_eq_copyright Y⟩
  · rw [hB, hP, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_of_lt_succ hk) (240 + 61)) (12 * Y)
  · rw [hB, hP, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_add_left 312 k) (12 * Y)

/-- **One renewal matches a patent; two exceed it:** for a trade mark registered in the month a
patent is filed, one timely renewal makes the registration end exactly when the patent
expires, and a second timely renewal outlasts the patent by ten years. -/
theorem trademark_two_renewals_outlast_patent (t g q₁ q₂ : Nat)
    (h₁ : q₁ < trademarkInitialEnd t + g) (h₂ : q₂ < trademarkInitialEnd t + 120 + g) :
    trademarkRenew g (trademarkInitialEnd t) [q₁] = patentEnd t ∧
    trademarkRenew g (trademarkInitialEnd t) [q₁, q₂] = patentEnd t + 120 := by
  constructor
  · rw [s35_timely_renewals_exact g _ [q₁] ⟨h₁, True.intro⟩]
    exact Nat.add_assoc t 120 120
  · rw [s35_timely_renewals_exact g _ [q₁, q₂] ⟨h₁, h₂, True.intro⟩]
    show t + 120 + 240 = t + 240 + 120
    rw [Nat.add_assoc]

/-- **Perpetual vs. finite protection:** for every horizon `H` a timely-renewed trade mark is
still registered after `H`, whereas — whatever the fee history, the category of work, or the
year of broadcast — every patent, copyright and broadcasting right has ceased by its fixed
statutory end month and does not subsist at any month on or after it. -/
theorem ip_only_trademarks_perpetual :
    (∀ r g H, ∃ qs, AllTimely g (trademarkInitialEnd r) qs ∧
        H < trademarkRenew g (trademarkInitialEnd r) qs) ∧
    (∀ f lapse m, patentEnd f ≤ m → ¬ m < patentCesser f lapse) ∧
    (∀ w m, copyrightEnd w ≤ m → ¬ m < copyrightEnd w) ∧
    (∀ b m, broadcastEnd b ≤ m → ¬ m < broadcastEnd b) :=
  ⟨trademark_renewable_beyond_any_horizon,
   fun f lapse _ hm hlt =>
     Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt
       (s32_fees_never_extend_term f lapse)) hm),
   fun _ _ hm hlt => Nat.not_lt_of_ge hm hlt,
   fun _ _ hm hlt => Nat.not_lt_of_ge hm hlt⟩

end Statutes.IntellectualProperty
