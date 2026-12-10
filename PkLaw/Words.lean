/-! Character-level checks against quoted source text, not OCR or legal interpretation. -/

namespace PkLaw.Words

def leads : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && leads xs ys

def occurs (needle : List Char) : List Char → Bool
  | [] => leads needle []
  | c :: cs => leads needle (c :: cs) || occurs needle cs

/-- PDF text boundaries include common ASCII and Unicode whitespace. -/
def isBoundaryWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 0x0b || n == 0x0c || n == 0x85 || n == 0xa0 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x3000

private def atBoundary (needles : List (List Char)) : Bool → List Char → Bool
  | b, [] => b && needles.any (fun needle => leads needle [])
  | b, c :: cs =>
    (b && needles.any (fun needle => leads needle (c :: cs))) ||
    atBoundary needles (isBoundaryWhitespace c) cs

private def printsSubForm (d : List Char) (text : List Char) : Bool :=
  occurs ('(' :: d ++ [')']) text ||
  occurs ('(' :: d ++ [' ']) text ||
  atBoundary [d ++ [')']] true text

private def swapAscii (c : Char) : Option Char :=
  let n := c.toNat
  if 97 ≤ n && n ≤ 122 then some c.toUpper
  else if 65 ≤ n && n ≤ 90 then some c.toLower else none

/-- Check parenthesized, half-parenthesized, and bare designation forms.
For a single ASCII letter, check both cases. -/
def printsSubDesig (d text : String) : Bool :=
  let ds := d.toList
  let ts := text.toList
  printsSubForm ds ts ||
    match ds with
    | [c] =>
      match swapAscii c with
      | some other => printsSubForm [other] ts
      | none => false
    | _ => false

private def sectionHeadingForms (xs : List Char) : List (List Char) :=
  [xs ++ ['.'], '(' :: xs ++ [')', '.'], '[' :: xs ++ ['.'],
    '[' :: xs ++ [' ', '.'], '[' :: '(' :: xs ++ [')', '.'],
    '*' :: xs ++ ['.'], '.' :: xs ++ ['.'], xs ++ [':'],
    xs ++ ['(', '1', ')', '.']]

/-- Check plain, parenthesized, bracketed, spaced-bracket, dotted, colon,
glued-subsection, and asterisk-prefixed section headings at the start of the
text or after whitespace. -/
def printsSecDesig (lab text : String) : Bool :=
  atBoundary (sectionHeadingForms lab.toList) true text.toList

def saysOmittedOrRepealed (text : String) : Bool :=
  let ts := text.toList
  ["Omitted", "omitted", "Repealed", "repealed", "* * *"].any (fun s => occurs s.toList ts)

structure TextCert where
  site : String
  missingDesig : String
  kind : String
  quote : String
  deriving DecidableEq, Repr, Inhabited

/-- Check that the quoted text does not print the claimed designation.
An unrecognized kind is not a certificate. -/
def TextCert.absent (c : TextCert) : Bool :=
  if c.kind == "section" || c.kind == "sec" then
    !printsSecDesig c.missingDesig c.quote
  else if c.kind == "sub" || c.kind == "subdivision" then
    !printsSubDesig c.missingDesig c.quote
  else false

/-- The needle has a contiguous occurrence in the text. -/
inductive OccursIn (needle : List Char) : List Char → Prop
  | here (tail : List Char) : OccursIn needle (needle ++ tail)
  | later {tail : List Char} (c : Char) : OccursIn needle tail → OccursIn needle (c :: tail)

/-- The needle occurs at the start of the text or directly after whitespace
(`atStart` records whether the current position is a boundary). -/
inductive StartsAtBoundary (needle : List Char) : Bool → List Char → Prop
  | here (tail : List Char) : StartsAtBoundary needle true (needle ++ tail)
  | later {atStart : Bool} {tail : List Char} (c : Char) :
      StartsAtBoundary needle (isBoundaryWhitespace c) tail →
      StartsAtBoundary needle atStart (c :: tail)

private theorem or_if_left {a b : Bool} (h : a = true) : (a || b) = true := by
  cases h
  rfl

private theorem or_if_right {a b : Bool} (h : b = true) : (a || b) = true := by
  cases h
  cases a <;> rfl

theorem leads_append (needle tail : List Char) : leads needle (needle ++ tail) = true := by
  induction needle with
  | nil => rfl
  | cons c cs ih =>
    change (c == c && leads cs (cs ++ tail)) = true
    rw [beq_iff_eq.mpr (rfl : c = c), ih]
    rfl

theorem occurs_of_occursIn {needle text : List Char} (h : OccursIn needle text) :
    occurs needle text = true := by
  induction h with
  | here tail =>
    have hl := leads_append needle tail
    cases hp : needle ++ tail with
    | nil => rw [hp] at hl; exact hl
    | cons c cs =>
      rw [hp] at hl
      rw [occurs]
      exact or_if_left hl
  | later c h ih =>
    rw [occurs]
    exact or_if_right ih

theorem occurs_false_imp_absent {needle text : List Char} (h : occurs needle text = false) :
    ¬ OccursIn needle text :=
  fun hp => Bool.noConfusion (h.symm.trans (occurs_of_occursIn hp))

private theorem any_pattern {x : α} {p : α → Bool} {xs : List α}
    (hm : x ∈ xs) (hp : p x = true) : xs.any p = true := by
  induction hm with
  | head => rw [List.any]; exact or_if_left hp
  | tail y _ ih => rw [List.any]; exact or_if_right ih

private theorem atBoundary_of_witness {form : List Char} {forms : List (List Char)}
    {atStart : Bool} {text : List Char} (hm : form ∈ forms)
    (h : StartsAtBoundary form atStart text) : atBoundary forms atStart text = true := by
  induction h with
  | here tail =>
    have hp := any_pattern (p := fun f => leads f (form ++ tail)) hm (leads_append form tail)
    cases ht : form ++ tail with
    | nil => rw [ht] at hp; exact hp
    | cons c cs =>
      rw [ht] at hp
      rw [atBoundary]
      exact or_if_left hp
  | later c h ih =>
    rw [atBoundary]
    exact or_if_right ih

/-- A heading in one of the accepted section formats appears in the quote. -/
def PrintedSecDesig (lab text : String) : Prop :=
  ∃ form, form ∈ sectionHeadingForms lab.toList ∧ StartsAtBoundary form true text.toList

private def PrintedSubForm (d text : List Char) : Prop :=
  OccursIn ('(' :: d ++ [')']) text ∨
  OccursIn ('(' :: d ++ [' ']) text ∨
  StartsAtBoundary (d ++ [')']) true text

/-- A subdivision designation appears in one of the accepted forms, with
both cases accepted for a single ASCII letter. -/
def PrintedSubDesig (d text : String) : Prop :=
  PrintedSubForm d.toList text.toList ∨ ∃ c v,
    d.toList = [c] ∧ swapAscii c = some v ∧ PrintedSubForm [v] text.toList

private theorem printsSubForm_of_witness {d text : List Char} (h : PrintedSubForm d text) :
    printsSubForm d text = true := by
  unfold printsSubForm
  rcases h with h | h | h
  · exact or_if_left (or_if_left (occurs_of_occursIn h))
  · exact or_if_left (or_if_right (occurs_of_occursIn h))
  · exact or_if_right (atBoundary_of_witness (.head _) h)

theorem printsSecDesig_false_imp_absent {lab text : String} (h : printsSecDesig lab text = false) :
    ¬ PrintedSecDesig lab text := by
  rintro ⟨_, hmem, hpos⟩
  exact Bool.noConfusion (h.symm.trans (atBoundary_of_witness hmem hpos))

theorem printsSubDesig_false_imp_absent {d text : String} (h : printsSubDesig d text = false) :
    ¬ PrintedSubDesig d text := by
  unfold printsSubDesig at h
  rintro (hform | ⟨c, v, hd, hc, hform⟩)
  · exact Bool.noConfusion (h.symm.trans (or_if_left (printsSubForm_of_witness hform)))
  · rw [hd] at h
    dsimp only at h
    rw [hc] at h
    exact Bool.noConfusion (h.symm.trans (or_if_right (printsSubForm_of_witness hform)))

end PkLaw.Words
