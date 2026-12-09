/-! Kernel-reducible membership and uniqueness checks for generated law data. -/

namespace PkLaw.Trees

private def listCmp : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x.toNat < y.toNat then .lt
    else if y.toNat < x.toNat then .gt
    else listCmp xs ys

/-- Lexicographic order by Unicode code point, reducible in the kernel. -/
def strCmp (x y : String) : Ordering := listCmp x.toList y.toList

private theorem char_eq_of_nat {x y : Char} (h : x.toNat = y.toNat) : x = y :=
  Char.ext (UInt32.toNat.inj h)

private theorem char_eq_of_not_lt {x y : Char} (hx : ¬ x.toNat < y.toNat)
    (hy : ¬ y.toNat < x.toNat) : x = y :=
  char_eq_of_nat (Nat.le_antisymm (Nat.le_of_not_lt hy) (Nat.le_of_not_lt hx))

private theorem listCmp_eq {xs ys : List Char} (h : listCmp xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      rw [listCmp] at h
      split at h
      · exact Ordering.noConfusion h
      next hx =>
        split at h
        · exact Ordering.noConfusion h
        next hy =>
          cases char_eq_of_not_lt hx hy
          exact congrArg (x :: ·) (ih h)

theorem eq_of_strCmp_eq {x y : String} (h : strCmp x y = .eq) : x = y :=
  String.ext (listCmp_eq h)

private theorem listCmp_swap (xs ys : List Char) :
    listCmp ys xs = (listCmp xs ys).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [listCmp, listCmp]
      rcases (Nat.decLt x.toNat y.toNat).em with h | h
      · rw [if_pos h, if_neg (fun h' => Nat.lt_irrefl _ (Nat.lt_trans h h')), if_pos h]
        rfl
      · rw [if_neg h]
        rcases (Nat.decLt y.toNat x.toNat).em with h' | h'
        · rw [if_pos h', if_pos h', if_neg h]; rfl
        · rw [if_neg h', if_neg h', if_neg h]
          exact ih ys

private theorem listCmp_cons_lt {x y : Char} {xs ys : List Char} :
    listCmp (x :: xs) (y :: ys) = .lt ↔
    x.toNat < y.toNat ∨ (x = y ∧ listCmp xs ys = .lt) := by
  rw [listCmp]
  refine ⟨?_, ?_⟩
  · intro h
    split at h
    next hx => exact Or.inl hx
    next hx =>
      split at h
      · exact Ordering.noConfusion h
      next hy => exact Or.inr ⟨char_eq_of_not_lt hx hy, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · rw [if_pos h]
    · rw [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
      exact h

private theorem listCmp_lt_trans {xs ys zs : List Char}
    (hxy : listCmp xs ys = .lt) (hyz : listCmp ys zs = .lt) : listCmp xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
    cases zs with
    | cons => rfl
    | nil => cases ys <;> exact Ordering.noConfusion hyz
  | cons x xs ih =>
    cases ys with
    | nil => exact Ordering.noConfusion hxy
    | cons y ys =>
      cases zs with
      | nil => exact Ordering.noConfusion hyz
      | cons z zs =>
        apply listCmp_cons_lt.mpr
        rcases listCmp_cons_lt.mp hxy with h₁ | ⟨rfl, h₁⟩
        · rcases listCmp_cons_lt.mp hyz with h₂ | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans h₁ h₂)
          · exact Or.inl h₁
        · rcases listCmp_cons_lt.mp hyz with h₂ | ⟨rfl, h₂⟩
          · exact Or.inl h₂
          · exact Or.inr ⟨rfl, ih h₁ h₂⟩

private theorem strCmp_lt_trans {x y z : String} (hxy : strCmp x y = .lt)
    (hyz : strCmp y z = .lt) : strCmp x z = .lt := listCmp_lt_trans hxy hyz

private theorem strCmp_of_gt {x y : String} (h : strCmp x y = .gt) : strCmp y x = .lt := by
  show listCmp y.toList x.toList = .lt
  rw [listCmp_swap]
  exact congrArg Ordering.swap h

private theorem strCmp_self (x : String) : strCmp x x = .eq := by
  unfold strCmp
  induction x.toList with
  | nil => rfl
  | cons c cs ih =>
    rw [listCmp, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
    exact ih

inductive StrTree where
  | leaf
  | node (val : String) (left right : StrTree)
  deriving Inhabited, Repr

namespace StrTree

private theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  all_goals first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

private theorem mem_append_cases {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons y xs ih =>
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h =>
      rcases ih h with h | h
      · exact Or.inl (.tail _ h)
      · exact Or.inr h

def contains (t : StrTree) (k : String) : Bool :=
  match t with
  | .leaf => false
  | .node v left right =>
    match strCmp k v with
    | .lt => left.contains k
    | .eq => true
    | .gt => right.contains k

def toList : StrTree → List String
  | .leaf => []
  | .node v l r => l.toList ++ v :: r.toList

def height : StrTree → Nat
  | .leaf => 0
  | .node _ l r => (max l.height r.height) + 1

private def upperOK (x : String) : Option String → Bool
  | none => true
  | some y => strCmp x y == .lt

private def lowerOK (x : String) : Option String → Bool
  | none => true
  | some y => strCmp y x == .lt

/-- Check strict ordering, including any supplied exclusive bounds. -/
def isBST (t : StrTree) (lo hi : Option String := none) : Bool :=
  match t with
  | .leaf => true
  | .node v l r => (lowerOK v lo && upperOK v hi) &&
    (l.isBST lo (some v) && r.isBST (some v) hi)

private def takeBalanced : Nat → Nat → List String → StrTree × List String
  | 0, _, xs | _, 0, xs => (.leaf, xs)
  | fuel + 1, n + 1, xs =>
    let leftN := n / 2
    let (l, rest) := takeBalanced fuel leftN xs
    match rest with
    | [] => (l, [])
    | v :: ys =>
      let (r, tail) := takeBalanced fuel (n - leftN) ys
      (.node v l r, tail)

/-- Build a balanced tree in one in-order pass after counting the keys.
Input must already be sorted and distinct for the resulting tree to be a BST. -/
def ofSorted (xs : List String) : StrTree :=
  (takeBalanced xs.length xs.length xs).1

theorem contains_true_imp_mem (t : StrTree) (k : String) (h : t.contains k = true) :
    k ∈ t.toList := by
  induction t with
  | leaf => exact Bool.noConfusion h
  | node v l r ihl ihr =>
    rw [contains] at h
    cases hc : strCmp k v with
    | lt => rw [hc] at h; exact List.mem_append_left _ (ihl h)
    | eq => cases eq_of_strCmp_eq hc; exact List.mem_append_right _ (.head _)
    | gt => rw [hc] at h; exact List.mem_append_right _ (.tail _ (ihr h))

private theorem bounds_of_mem (t : StrTree) (lo hi : Option String) (k : String)
    (h : t.isBST lo hi = true) (hm : k ∈ t.toList) :
    (∀ a, lo = some a → strCmp a k = .lt) ∧ (∀ b, hi = some b → strCmp k b = .lt) := by
  induction t generalizing lo hi with
  | leaf => exact nomatch hm
  | node v l r ihl ihr =>
    rw [isBST] at h
    have hc := and_true h
    have hb := and_true hc.1
    have ht := and_true hc.2
    have hlo : ∀ a, lo = some a → strCmp a v = .lt := by
      intro a e
      cases e
      exact beq_iff_eq.mp hb.1
    have hhi : ∀ b, hi = some b → strCmp v b = .lt := by
      intro b e
      cases e
      exact beq_iff_eq.mp hb.2
    rcases mem_append_cases hm with hm | hm
    · obtain ⟨hl, hv⟩ := ihl lo (some v) ht.1 hm
      exact ⟨hl, fun b e => strCmp_lt_trans (hv v rfl) (hhi b e)⟩
    · cases hm with
      | head => exact ⟨hlo, hhi⟩
      | tail _ hm =>
        obtain ⟨hv, hr⟩ := ihr (some v) hi ht.2 hm
        exact ⟨fun a e => strCmp_lt_trans (hlo a e) (hv v rfl), hr⟩

private theorem contains_false_bounded (t : StrTree) (k : String) :
    ∀ lo hi, t.isBST lo hi = true → t.contains k = false → k ∉ t.toList := by
  induction t with
  | leaf => exact fun _ _ _ _ h => nomatch h
  | node v l r ihl ihr =>
    intro lo hi hs hn hm
    rw [isBST] at hs
    have ht := and_true (and_true hs).2
    rw [contains] at hn
    cases hc : strCmp k v with
    | eq => rw [hc] at hn; exact Bool.noConfusion hn
    | lt =>
      rw [hc] at hn
      rcases mem_append_cases hm with hm | hm
      · exact ihl lo (some v) ht.1 hn hm
      · cases hm with
        | head => exact Ordering.noConfusion ((strCmp_self k).symm.trans hc)
        | tail _ hm =>
          have hr := (bounds_of_mem r (some v) hi k ht.2 hm).1 v rfl
          have hloop := strCmp_lt_trans hc hr
          exact Ordering.noConfusion ((strCmp_self k).symm.trans hloop)
    | gt =>
      rw [hc] at hn
      rcases mem_append_cases hm with hm | hm
      · have hl := (bounds_of_mem l lo (some v) k ht.1 hm).2 v rfl
        exact Ordering.noConfusion (hl.symm.trans hc)
      · cases hm with
        | head => exact Ordering.noConfusion ((strCmp_self k).symm.trans hc)
        | tail _ hm => exact ihr (some v) hi ht.2 hn hm

theorem contains_false_imp_not_mem (t : StrTree) (h : t.isBST = true) (k : String)
    (hn : t.contains k = false) : k ∉ t.toList :=
  contains_false_bounded t k none none h hn

theorem contains_iff_mem_toList (t : StrTree) (h : t.isBST = true) (k : String) :
    t.contains k = true ↔ k ∈ t.toList :=
  ⟨contains_true_imp_mem t k, fun hm =>
    match hc : t.contains k with
    | true => rfl
    | false => False.elim (contains_false_imp_not_mem t h k hc hm)⟩

end StrTree

-- Fixed-width Unicode code-point keys give the seen-set a bounded
-- depth per character and avoid both collisions and input-order skew.
private def encodeChar : Nat → Nat → Nat → List Bool → List Bool
  | 0, _, _, tail => tail
  | n + 1, lo, x, tail =>
    let pivot := lo + 2 ^ n
    if x < pivot then false :: encodeChar n lo x tail
    else true :: encodeChar n pivot x tail

private def encodeChars : List Char → List Bool
  | [] => []
  | c :: cs => encodeChar 21 0 c.toNat (encodeChars cs)

private inductive Seen where
  | leaf
  | node (present : Bool) (zero one : Seen)

private def Seen.has (t : Seen) (key : List Bool) : Bool :=
  match t with
  | .leaf => false
  | .node present zero one =>
    match key with
    | [] => present
    | false :: tail => Seen.has zero tail
    | true :: tail => Seen.has one tail
termination_by structural t

private def Seen.add : List Bool → Seen → Seen
  | [], .leaf => .node true .leaf .leaf
  | [], .node _ zero one => .node true zero one
  | false :: key, .leaf => .node false (Seen.add key .leaf) .leaf
  | true :: key, .leaf => .node false .leaf (Seen.add key .leaf)
  | false :: key, .node present zero one => .node present (Seen.add key zero) one
  | true :: key, .node present zero one => .node present zero (Seen.add key one)

private def duplicatesFrom (seen : Seen) : List String → List String
  | [] => []
  | x :: xs =>
    let key := encodeChars x.toList
    if seen.has key then x :: duplicatesFrom seen xs
    else duplicatesFrom (seen.add key) xs

private theorem encodeChar_eq {n lo x y : Nat} {xs ys : List Bool}
    (hxlo : lo ≤ x) (hxhi : x < lo + 2 ^ n) (hylo : lo ≤ y) (hyhi : y < lo + 2 ^ n)
    (h : encodeChar n lo x xs = encodeChar n lo y ys) : x = y ∧ xs = ys := by
  induction n generalizing lo with
  | zero =>
    have hx := Nat.le_antisymm (Nat.lt_succ_iff.mp hxhi) hxlo
    have hy := Nat.le_antisymm (Nat.lt_succ_iff.mp hyhi) hylo
    exact ⟨hx.trans hy.symm, h⟩
  | succ n ih =>
    rw [encodeChar, encodeChar] at h
    rcases (Nat.decLt x (lo + 2 ^ n)).em with hx | hx
    · rw [if_pos hx] at h
      rcases (Nat.decLt y (lo + 2 ^ n)).em with hy | hy
      · rw [if_pos hy] at h
        exact ih hxlo hx hylo hy (List.cons.inj h).2
      · rw [if_neg hy] at h
        exact Bool.noConfusion (List.cons.inj h).1
    · rw [if_neg hx] at h
      rcases (Nat.decLt y (lo + 2 ^ n)).em with hy | hy
      · rw [if_pos hy] at h
        exact Bool.noConfusion (List.cons.inj h).1
      · rw [if_neg hy] at h
        rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at hxhi hyhi
        exact ih (Nat.le_of_not_lt hx) hxhi (Nat.le_of_not_lt hy) hyhi (List.cons.inj h).2

private theorem char_lt_width (c : Char) : c.toNat < 2 ^ 21 := by
  rcases c.valid with h | ⟨_, h⟩
  · exact Nat.lt_trans h (show 0xd800 < 2 ^ 21 by decide)
  · exact Nat.lt_trans h (show 0x110000 < 2 ^ 21 by decide)

private theorem encodeChars_inj {xs ys : List Char} (h : encodeChars xs = encodeChars ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons =>
      rw [encodeChars, encodeChars, encodeChar] at h
      split at h <;> exact List.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [encodeChars, encodeChars, encodeChar] at h
      split at h <;> exact List.noConfusion h
    | cons y ys =>
      obtain ⟨hc, ht⟩ := encodeChar_eq (n := 21) (lo := 0)
        (Nat.zero_le _) (char_lt_width x) (Nat.zero_le _) (char_lt_width y) h
      cases char_eq_of_nat hc
      exact congrArg (x :: ·) (ih ht)

private theorem Seen.has_add_self (key : List Bool) (t : Seen) :
    (t.add key).has key = true := by
  induction key generalizing t with
  | nil => cases t <;> rfl
  | cons b bs ih =>
    cases b <;> cases t <;> exact ih _

private theorem Seen.has_add_ne (key query : List Bool) (t : Seen) (hne : query ≠ key) :
    (t.add key).has query = t.has query := by
  induction key generalizing query t with
  | nil =>
    cases query with
    | nil => exact False.elim (hne rfl)
    | cons q qs => cases q <;> cases t <;> rfl
  | cons b bs ih =>
    cases query with
    | nil => cases b <;> cases t <;> rfl
    | cons q qs =>
      cases b <;> cases q <;> cases t
      all_goals first | exact rfl | exact ih _ _ (fun e => hne (congrArg (_ :: ·) e))

private def seenKey (t : Seen) (x : String) : Bool := t.has (encodeChars x.toList)

private theorem seen_add_self (t : Seen) (x : String) :
    seenKey (t.add (encodeChars x.toList)) x = true :=
  Seen.has_add_self _ _

private theorem seen_add_ne (t : Seen) {x y : String} (hne : y ≠ x) :
    seenKey (t.add (encodeChars x.toList)) y = seenKey t y :=
  Seen.has_add_ne _ _ _ (fun h => hne (String.ext (encodeChars_inj h)))

/-- Two distinct positions in the list carry the given key. -/
inductive Repeated (x : α) : List α → Prop
  | here {xs} : x ∈ xs → Repeated x (x :: xs)
  | later {y xs} : Repeated x xs → Repeated x (y :: xs)

private theorem mem_duplicatesFrom (seen : Seen) (xs : List String) (key : String) :
    key ∈ duplicatesFrom seen xs ↔
      (key ∈ xs ∧ seenKey seen key = true) ∨ Repeated key xs := by
  induction xs generalizing seen with
  | nil =>
    constructor
    · intro h; exact nomatch h
    · rintro (⟨h, _⟩ | h) <;> exact nomatch h
  | cons x xs ih =>
    rw [duplicatesFrom]
    change key ∈ (if seenKey seen x then x :: duplicatesFrom seen xs
      else duplicatesFrom (seen.add (encodeChars x.toList)) xs) ↔ _
    cases he : seenKey seen x
    · rw [if_neg Bool.false_ne_true]
      refine ⟨?_, ?_⟩
      · intro h
        rcases (ih _).mp h with ⟨hm, hseen⟩ | rep
        · rcases (inferInstance : Decidable (key = x)).em with e | ne
          · cases e; exact Or.inr (.here hm)
          · rw [seen_add_ne seen ne] at hseen
            exact Or.inl ⟨.tail _ hm, hseen⟩
        · exact Or.inr (.later rep)
      · rintro (⟨hm, hseen⟩ | rep)
        · cases hm with
          | head => exact Bool.noConfusion (he.symm.trans hseen)
          | tail _ hm =>
            apply (ih _).mpr
            rcases (inferInstance : Decidable (key = x)).em with e | ne
            · cases e; exact Or.inl ⟨hm, seen_add_self seen key⟩
            · exact Or.inl ⟨hm, (seen_add_ne seen ne).trans hseen⟩
        · apply (ih _).mpr
          cases rep with
          | here hm => exact Or.inl ⟨hm, seen_add_self seen key⟩
          | later rep => exact Or.inr rep
    · rw [if_pos rfl]
      refine ⟨?_, ?_⟩
      · intro hm
        cases hm with
        | head => exact Or.inl ⟨.head _, he⟩
        | tail _ hm =>
          rcases (ih _).mp hm with ⟨hm, hseen⟩ | rep
          · exact Or.inl ⟨.tail _ hm, hseen⟩
          · exact Or.inr (.later rep)
      · rintro (⟨hm, hseen⟩ | rep)
        · cases hm with
          | head => exact .head _
          | tail _ hm => exact .tail _ ((ih _).mpr (Or.inl ⟨hm, hseen⟩))
        · cases rep with
          | here _ => exact .head _
          | later rep => exact .tail _ ((ih _).mpr (Or.inr rep))

private theorem mem_trieDuplicates_iff (xs : List String) (key : String) :
    key ∈ duplicatesFrom .leaf xs ↔ Repeated key xs :=
  ⟨fun h => match (mem_duplicatesFrom .leaf xs key).mp h with
    | .inl ⟨_, he⟩ => Bool.noConfusion he
    | .inr h => h,
   fun h => (mem_duplicatesFrom .leaf xs key).mpr (.inr h)⟩

namespace KeyCheck

/-- A BST of natural-number fingerprints. Collisions cause certificate failure,
not a false uniqueness proof. -/
inductive Tree where
  | leaf
  | node : Tree → Nat → Tree → Tree

def Tree.Mem (y : Nat) : Tree → Prop
  | .leaf => False
  | .node l k r => Tree.Mem y l ∨ y = k ∨ Tree.Mem y r

def Tree.Ord : Tree → Prop
  | .leaf => True
  | .node l k r =>
    (∀ y, Tree.Mem y l → y < k) ∧ (∀ y, Tree.Mem y r → ¬ y < k) ∧ Tree.Ord l ∧ Tree.Ord r

def insert? (x : Nat) : Tree → Option Tree
  | .leaf => some (.node .leaf x .leaf)
  | .node l k r =>
    if x < k then
      match insert? x l with
      | some l' => some (.node l' k r)
      | none => none
    else if k < x then
      match insert? x r with
      | some r' => some (.node l k r')
      | none => none
    else none

/-- Scramble a polynomial fingerprint to keep sorted runs shallow. -/
def code (s : String) : Nat :=
  (s.toList.foldl (fun acc c => (acc * 257 + c.toNat) % 2305843009213693951) 0
    * 2177342782468422681) % 2305843009213693951

def buildBy (key : α → Nat) : Tree → List α → Bool
  | _, [] => true
  | t, x :: xs =>
    match insert? (key x) t with
    | none => false
    | some t' => buildBy key t' xs

def build : Tree → List String → Bool := buildBy code

private theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b :=
  fun e => Nat.lt_irrefl b (e ▸ h)

theorem insert?_spec (x : Nat) : ∀ (t t' : Tree), Tree.Ord t → insert? x t = some t' →
    ¬ Tree.Mem x t ∧ (∀ y, Tree.Mem y t' ↔ y = x ∨ Tree.Mem y t) ∧ Tree.Ord t' := by
  intro t
  induction t with
  | leaf =>
    intro t' _ h
    rw [insert?] at h
    cases Option.some.inj h
    refine ⟨fun hm => hm, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
    · rcases hm with hm | hm | hm
      · exact False.elim hm
      · exact Or.inl hm
      · exact False.elim hm
    · rcases hm with hm | hm
      · exact Or.inr (Or.inl hm)
      · exact False.elim hm
    · exact ⟨fun _ hm => False.elim hm, fun _ hm => False.elim hm, True.intro, True.intro⟩
  | node l k r ihl ihr =>
    intro t' hord h
    obtain ⟨hl, hr, ol, orr⟩ := hord
    rw [insert?] at h
    rcases Nat.decLt x k |>.em with hlt | hlt
    · rw [if_pos hlt] at h
      cases hi : insert? x l with
      | none =>
        rw [hi] at h
        exact Option.noConfusion h
      | some l' =>
        rw [hi] at h
        cases Option.some.inj h
        obtain ⟨nl, ml, ol'⟩ := ihl l' ol hi
        refine ⟨fun hm => ?_, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
        · rcases hm with hm | hm | hm
          · exact nl hm
          · exact ne_of_lt' hlt hm
          · exact hr x hm hlt
        · rcases hm with hm | hm | hm
          · rcases (ml y).1 hm with e | hm
            · exact Or.inl e
            · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Or.inl hm))
          · exact Or.inr (Or.inr (Or.inr hm))
        · rcases hm with e | hm | hm | hm
          · exact Or.inl ((ml y).2 (Or.inl e))
          · exact Or.inl ((ml y).2 (Or.inr hm))
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr hm)
        · refine ⟨fun y hy => ?_, hr, ol', orr⟩
          rcases (ml y).1 hy with e | hy
          · cases e
            exact hlt
          · exact hl y hy
    rw [if_neg hlt] at h
    rcases Nat.decLt k x |>.em with hgt | hgt
    · rw [if_pos hgt] at h
      cases hi : insert? x r with
      | none =>
        rw [hi] at h
        exact Option.noConfusion h
      | some r' =>
        rw [hi] at h
        cases Option.some.inj h
        obtain ⟨nr, mr, or'⟩ := ihr r' orr hi
        refine ⟨fun hm => ?_, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
        · rcases hm with hm | hm | hm
          · exact hlt (hl x hm)
          · exact ne_of_lt' hgt hm.symm
          · exact nr hm
        · rcases hm with hm | hm | hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Or.inl hm))
          · rcases (mr y).1 hm with e | hm
            · exact Or.inl e
            · exact Or.inr (Or.inr (Or.inr hm))
        · rcases hm with e | hm | hm | hm
          · exact Or.inr (Or.inr ((mr y).2 (Or.inl e)))
          · exact Or.inl hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr ((mr y).2 (Or.inr hm)))
        · refine ⟨hl, fun y hy => ?_, ol, or'⟩
          rcases (mr y).1 hy with e | hy
          · cases e
            exact hlt
          · exact hr y hy
    · rw [if_neg hgt] at h
      exact Option.noConfusion h

theorem buildBy_spec (key : α → Nat) : ∀ (xs : List α) (t : Tree), Tree.Ord t →
    buildBy key t xs = true → (∀ z, z ∈ xs → ¬ Tree.Mem (key z) t) ∧ xs.Nodup := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _
    exact ⟨fun _ hz => (nomatch hz), List.Pairwise.nil⟩
  | cons x xs ih =>
    intro t ht h
    rw [buildBy] at h
    cases hi : insert? (key x) t with
    | none =>
      rw [hi] at h
      exact Bool.noConfusion h
    | some t1 =>
      rw [hi] at h
      obtain ⟨nx, m1, o1⟩ := insert?_spec (key x) t t1 ht hi
      obtain ⟨n1, nd⟩ := ih t1 o1 h
      refine ⟨fun z hz => ?_, List.Pairwise.cons (fun z hz e => ?_) nd⟩
      · cases hz with
        | head => exact nx
        | tail _ hz => exact fun hm => n1 z hz ((m1 (key z)).2 (Or.inr hm))
      · cases e
        exact n1 x hz ((m1 (key x)).2 (Or.inl rfl))

theorem nodup_of_buildBy (key : α → Nat) (xs : List α)
    (h : buildBy key .leaf xs = true) : xs.Nodup :=
  (buildBy_spec key xs .leaf True.intro h).2

theorem build_spec (xs : List String) (t : Tree) (ht : t.Ord) (h : build t xs = true) :
    (∀ z, z ∈ xs → ¬ Tree.Mem (code z) t) ∧ xs.Nodup :=
  buildBy_spec code xs t ht h

theorem nodup_of_build (xs : List String) (h : build .leaf xs = true) : xs.Nodup :=
  nodup_of_buildBy code xs h

end KeyCheck

private inductive HashSeen where
  | empty
  | node (hash : Nat) (value : String) (left right : HashSeen)

private def hashCmp (x y : Nat) : Ordering :=
  if x < y then .lt else if y < x then .gt else .eq

private theorem hashCmp_eq {x y : Nat} (h : hashCmp x y = .eq) : x = y := by
  unfold hashCmp at h
  split at h
  · exact Ordering.noConfusion h
  next hx =>
    split at h
    · exact Ordering.noConfusion h
    next hy => exact Nat.le_antisymm (Nat.le_of_not_lt hy) (Nat.le_of_not_lt hx)

private theorem hashCmp_self (x : Nat) : hashCmp x x = .eq := by
  unfold hashCmp
  rw [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]

private def HashSeen.get (t : HashSeen) (query : Nat) : Option String :=
  match t with
  | .empty => none
  | .node hash value l r =>
    match hashCmp query hash with
    | .lt => HashSeen.get l query
    | .gt => HashSeen.get r query
    | .eq => some value

private def HashSeen.put (t : HashSeen) (key : Nat) (value : String) : HashSeen :=
  match t with
  | .empty => .node key value .empty .empty
  | .node hash old l r =>
    match hashCmp key hash with
    | .lt => .node hash old (HashSeen.put l key value) r
    | .gt => .node hash old l (HashSeen.put r key value)
    | .eq => .node hash value l r

private theorem HashSeen.get_put_self (t : HashSeen) (key : Nat) (value : String) :
    (t.put key value).get key = some value := by
  induction t with
  | empty => rw [HashSeen.put, HashSeen.get, hashCmp_self]
  | node hash old l r ihl ihr =>
    rw [HashSeen.put]
    cases he : hashCmp key hash with
    | lt => dsimp only; rw [HashSeen.get, he]; exact ihl
    | eq => dsimp only; rw [HashSeen.get, he]
    | gt => dsimp only; rw [HashSeen.get, he]; exact ihr

private theorem HashSeen.get_put_ne (t : HashSeen) (key query : Nat) (value : String)
    (hne : query ≠ key) : (t.put key value).get query = t.get query := by
  induction t with
  | empty =>
    rw [HashSeen.put, HashSeen.get, HashSeen.get]
    cases eq : hashCmp query key
    · rfl
    · exact False.elim (hne (hashCmp_eq eq))
    · rfl
  | node hash old l r ihl ihr =>
    rw [HashSeen.put, HashSeen.get]
    cases hk : hashCmp key hash <;> cases hq : hashCmp query hash
    all_goals dsimp only; rw [HashSeen.get, hq]
    all_goals first
      | exact rfl
      | exact ihl
      | exact ihr
      | exact False.elim (hne ((hashCmp_eq hq).trans (hashCmp_eq hk).symm))

/-- Outer `none` reports that the search exceeded its depth budget. -/
private def HashSeen.getWithin (t : HashSeen) (query : Nat) : Nat → Option (Option String)
  | 0 => none
  | n + 1 =>
    match t with
    | .empty => some none
    | .node hash value l r =>
      match hashCmp query hash with
      | .lt => HashSeen.getWithin l query n
      | .gt => HashSeen.getWithin r query n
      | .eq => some (some value)

private theorem HashSeen.getWithin_spec {t : HashSeen} {query n} {out : Option String}
    (h : t.getWithin query n = some out) : t.get query = out := by
  induction n generalizing t with
  | zero => rw [HashSeen.getWithin] at h; exact Option.noConfusion h
  | succ n ih =>
    cases t with
    | empty => exact Option.some.inj h
    | node hash value l r =>
      rw [HashSeen.getWithin] at h
      rw [HashSeen.get]
      cases he : hashCmp query hash
      · rw [he] at h; exact ih h
      · rw [he] at h; exact Option.some.inj h
      · rw [he] at h; exact ih h

private def HashSeen.hasKey (t : HashSeen) (key : String) : Bool :=
  match t.get (KeyCheck.code key) with
  | none => false
  | some old => old == key

private theorem HashSeen.has_after_put (t : HashSeen) (x y : String)
    (he : t.get (KeyCheck.code x) = none) :
    (t.put (KeyCheck.code x) x).hasKey y = ((x == y) || t.hasKey y) := by
  unfold HashSeen.hasKey
  rcases (inferInstance : Decidable (KeyCheck.code y = KeyCheck.code x)).em with eq | ne
  · rw [eq, HashSeen.get_put_self, he]
    change (x == y) = ((x == y) || false)
    cases x == y <;> rfl
  · rw [HashSeen.get_put_ne t _ _ x ne]
    have hf : (x == y) = false := by
      cases hb : x == y
      · rfl
      · exact False.elim (ne (congrArg KeyCheck.code (beq_iff_eq.mp hb).symm))
    rw [hf]
    rfl

private def hashDuplicatesFrom (t : HashSeen) : List String → Option (List String)
  | [] => some []
  | x :: xs =>
    let hash := KeyCheck.code x
    match t.getWithin hash 48 with
    | none => none
    | some none => hashDuplicatesFrom (t.put hash x) xs
    | some (some old) =>
      if old == x then (hashDuplicatesFrom t xs).map (x :: ·) else none

private theorem hashDuplicates_spec (t : HashSeen) (seen : Seen) (xs out : List String)
    (inv : ∀ x, t.hasKey x = seenKey seen x) (h : hashDuplicatesFrom t xs = some out) :
    duplicatesFrom seen xs = out := by
  induction xs generalizing t seen out with
  | nil => exact Option.some.inj h
  | cons x xs ih =>
    rw [hashDuplicatesFrom] at h
    rw [duplicatesFrom]
    change (if seenKey seen x then x :: duplicatesFrom seen xs
      else duplicatesFrom (seen.add (encodeChars x.toList)) xs) = out
    split at h
    · exact Option.noConfusion h
    next hf =>
      have hp := HashSeen.getWithin_spec hf
      have hseen : seenKey seen x = false := by
        rw [← inv, HashSeen.hasKey, hp]
      rw [if_neg (fun e => Bool.noConfusion (hseen.symm.trans e))]
      apply ih _ _ _ _ h
      intro y
      rw [HashSeen.has_after_put t x y hp, inv]
      rcases (inferInstance : Decidable (x = y)).em with eq | ne
      · cases eq
        rw [beq_iff_eq.mpr (rfl : x = x), seen_add_self]
        rfl
      · have hb : (x == y) = false := by
          cases hc : x == y
          · rfl
          · exact False.elim (ne (beq_iff_eq.mp hc))
        rw [hb, seen_add_ne seen (fun e => ne e.symm)]
        rfl
    next old hf =>
      have hp := HashSeen.getWithin_spec hf
      split at h
      next he =>
        have hseen : seenKey seen x = true := by
          rw [← inv, HashSeen.hasKey, hp]
          exact he
        rw [if_pos hseen]
        cases hg : hashDuplicatesFrom t xs with
        | none => rw [hg] at h; exact Option.noConfusion h
        | some rest =>
          rw [hg] at h
          exact (congrArg (x :: ·) (ih t seen rest inv hg)).trans (Option.some.inj h)
      · exact Option.noConfusion h

/-- Emit every occurrence after its first occurrence, in source order.
Full strings disambiguate repeats. If fingerprints collide or the fingerprint
tree hits its depth bound, use the exact Unicode trie instead. -/
def findDuplicates (xs : List String) : List String :=
  match hashDuplicatesFrom .empty xs with
  | some dup => dup
  | none => duplicatesFrom .leaf xs

private theorem findDuplicates_eq_trie (xs : List String) :
    findDuplicates xs = duplicatesFrom .leaf xs := by
  unfold findDuplicates
  cases h : hashDuplicatesFrom .empty xs with
  | none => rfl
  | some out => exact (hashDuplicates_spec _ _ xs out (fun _ => rfl) h).symm

theorem mem_findDuplicates_iff (xs : List String) (key : String) :
    key ∈ findDuplicates xs ↔ Repeated key xs := by
  rw [findDuplicates_eq_trie]
  exact mem_trieDuplicates_iff xs key

theorem findDuplicates_sound {xs : List String} {key : String}
    (h : key ∈ findDuplicates xs) : Repeated key xs :=
  (mem_findDuplicates_iff xs key).mp h

theorem nodup_of_findDuplicates_nil (xs : List String) (h : findDuplicates xs = []) :
    xs.Nodup := by
  have hn : ∀ key, ¬ Repeated key xs := fun key rep =>
    noMembership (h ▸ (mem_findDuplicates_iff xs key).mpr rep)
  clear h
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun y hy e => by cases e; exact hn x (.here hy))
      (ih (fun y rep => hn y (.later rep)))
where
  noMembership {x : String} : x ∈ ([] : List String) → False := fun h => nomatch h

end PkLaw.Trees
