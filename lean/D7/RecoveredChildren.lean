import D7.IsolatedRecover

/-! # Returning the first-difference argument to the child pool -/
noncomputable section
namespace D7.Seat
open Trunk Deck

lemma take_positive (s : Side) :
    (bright s).filter (fun a => a.2≠0)=Trunk.positive s := by
  rw [bright,Multiset.filter_map,Multiset.filter_filter,Trunk.positive,children,Multiset.filter_filter]
  apply congrArg (Multiset.map tag)
  apply Multiset.filter_congr
  intro b _
  exact and_comm

variable {s t u v : Side}

theorem child_eq (a : Fixed s u) (b : Fixed t v) (e : all s t=all u v) :
    allChildren s t=allChildren u v := by
  apply Trunk.combine (by rw [a.2,b.2])
  have z := congrArg (Multiset.filter (fun p : Tag => p.2≠0)) e
  rw [all,all,Multiset.filter_add,Multiset.filter_add,take_positive,take_positive,
    take_positive,take_positive] at z
  exact z

theorem isolated_children (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v))
    (es : Zero.neighbours s=Zero.neighbours u) (et : Zero.neighbours t=Zero.neighbours v) :
    allChildren s t=allChildren u v := by
  rw [←bright_types,←bright_types] at es et
  obtain ⟨x,y⟩ := isolated m a b h r data es et
  exact child_eq a b (by rw [all,all,x,y])

theorem sparse_children (a : Fixed s u) (b : Fixed t v)
    (data : Good (all s t) (all u v)) (few : Sparse (all s t)) :
    allChildren s t=allChildren u v := child_eq a b (sparse_equal data few)

def byRoot (A : Bag) (h : ℕ) := A.filter fun a => a.1=h

lemma slice_root (A : Bag) (i h : ℕ) : byRoot (slice i A) h=slice i (byRoot A h) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice,byRoot]
  | cons a A ih =>
    by_cases k : a.1=h <;>
      simp [byRoot,slice,pick,Multiset.filter_map,k] at ih ⊢ <;> exact ih

lemma roots_equal {A B : Bag} (e : ∀ h, byRoot A h=byRoot B h) : A=B := by
  apply Multiset.ext.mpr
  intro a
  have t := congrArg (Multiset.count a) (e a.1)
  simpa [byRoot] using t

lemma byRoot_add (A B : Bag) (h : ℕ) :
    byRoot (A+B) h=byRoot A h+byRoot B h := Multiset.filter_add ..

def Resolved (s t u v : Side) := ∀ h,
  byRoot (bright s) h=byRoot (bright u) h ∨ byRoot (bright t) h=byRoot (bright v) h

theorem separate_children (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v)) (ok : Resolved s t u v) :
    allChildren s t=allChildren u v := by
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have z := first_regular (j:=k) m a b r q data
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [all,all,Deck.plus,Deck.plus] at z
      have e : slice k (bright s)=slice k (bright u) := by
        apply roots_equal
        intro h
        have w := congrArg (fun W => byRoot W h) z
        change byRoot _ h=byRoot _ h at w
        rw [byRoot_add,byRoot_add,slice_root,slice_root,slice_root,slice_root] at w
        rw [slice_root,slice_root]
        rcases ok h with l|l
        · rw [l]
        rw [l] at w
        exact add_right_cancel w
      rw [e] at z
      exact ⟨e,add_left_cancel z⟩
  apply child_eq a b
  rw [all,all,Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)]

end D7.Seat
