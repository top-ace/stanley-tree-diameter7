import D7.PeelRecover

/-!
# The largest variable of a rooted cut polynomial

Each record has a nonempty open block and positive closed block sizes.
Exactly one record has no closed block. These facts and the number of
records are preserved by the actual graft operation on finite tables.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def Fits (n : ℕ) (x : Record) : Prop := x.extra + 1 + x.closed.sum = n ∧ Positive x.closed

def fullMark (x : Record) : ℤ := if x.closed = 0 then 1 else 0

structure TreeSize (n : ℕ) (s : Table) : Prop where
  pos : 0 < n
  fits : ∀ x ∈ s, Fits n x
  full : (s.map fullMark).sum = 1
  number : s.length = 2^(n-1)

lemma fits_join {m n : ℕ} {x y : Record} (hx : Fits m x) (hy : Fits n y) :
    Fits (m+n) (join x y) := by
  obtain ⟨h,p⟩ := hx
  obtain ⟨k,q⟩ := hy
  constructor
  · simp only [join, Multiset.sum_add]
    omega
  intro i hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact p i hi
  exact q i hi

lemma fits_drop {m n : ℕ} {x y : Record} (hx : Fits m x) (hy : Fits n y) :
    Fits (m+n) (dropEdge x y) := by
  obtain ⟨h,p⟩ := hx
  obtain ⟨k,q⟩ := hy
  constructor
  · simp only [dropEdge,close, Multiset.sum_add,Multiset.sum_cons]
    omega
  intro i hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact p i hi
  rcases Multiset.mem_cons.mp hi with rfl|hi
  · exact Nat.succ_pos _
  exact q i hi

lemma full_step (x y : Record) :
    fullMark (join x y) + fullMark (dropEdge x y) = fullMark x * fullMark y := by
  have a : x.closed + y.closed = 0 ↔ x.closed = 0 ∧ y.closed = 0 := by
    rw [← Multiset.card_eq_zero, Multiset.card_add, Nat.add_eq_zero_iff,
      Multiset.card_eq_zero, Multiset.card_eq_zero]
  have b : x.closed + close y ≠ 0 := by
    rw [Ne, ← Multiset.card_eq_zero, Multiset.card_add,close,Multiset.card_cons]
    omega
  change (if x.closed + y.closed = 0 then 1 else (0:ℤ)) +
    (if x.closed + close y = 0 then 1 else 0) = _
  rw [ite_eq_right b, add_zero]
  simp only [a]
  by_cases p : x.closed = 0 <;> by_cases q : y.closed = 0 <;> simp [fullMark,p,q]

lemma tree_leaf : TreeSize 1 leaf := by
  constructor
  · decide
  · simp [leaf,Fits,Positive]
  · simp [leaf,fullMark]
  · rfl

lemma tree_graft {m n : ℕ} {s t : Table} (hs : TreeSize m s) (ht : TreeSize n t) :
    TreeSize (m+n) (graft s t) := by
  constructor
  · exact Nat.add_pos_left hs.pos _
  · intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact fits_join (hs.fits _ hx) (ht.fits _ hy)
    exact fits_drop (hs.fits _ hx) (ht.fits _ hy)
  · simp only [graft,Graph.sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,full_step,List.sum_map_mul_left,List.sum_map_mul_right,hs.full,ht.full,one_mul]
  · have e : m+n-1 = (m-1)+((n-1)+1) := by have := hs.pos; have := ht.pos; omega
    simp only [graft,List.length_flatMap,List.length_cons,List.length_nil,
      List.map_const',List.sum_const_nat,hs.number,ht.number,e,pow_add,pow_one]

lemma tree_sprout {α : Type} (f : α → Table) (size : α → ℕ)
    (h : ∀ a, TreeSize (size a) (f a)) (l : List α) :
    TreeSize (1+(l.map size).sum) (sprout f l) := by
  induction l with
  | nil => exact tree_leaf
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,add_comm (size a),← add_assoc]
    exact tree_graft ih (h a)

lemma tree_child (p : ℕ) : TreeSize (1+p) (childStar p) := by
  have e := tree_sprout (α:=Unit) (rooted 0) (fun _ => 1) (fun _ => tree_leaf)
    (Multiset.toList (Trunk.star p))
  simp only [List.map_const', List.sum_const_nat, Multiset.length_toList, Trunk.star,
    Multiset.card_replicate, mul_one] at e
  exact e

def starOrder (z : Trunk.Star) := 1+z.card
def rootOrder (s : Trunk.Side) := 1 + ((posStars s).map starOrder).sum

lemma tree_rooted_one (z : Trunk.Star) : TreeSize (starOrder z) (rooted 1 z) := by
  have e := tree_child z.card
  rw [childStar,star_card] at e
  exact e

lemma tree_root (s : Trunk.Side) : TreeSize (rootOrder s) (rootTable s) := by
  have e := tree_sprout (α:=Trunk.Star) (rooted 1) starOrder tree_rooted_one (posStars s).toList
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList] at e
  exact e

end D7.Zero
