import D7.PositiveDeck
import D7.ZeroSplitData

/-! # All incidence relations for subrow differences -/
noncomputable section
namespace D7.Deck
open Trunk

def bright (s : Side) : Bag := (s.filter fun b => label b≠0).map tag

def edges (A : Bag) : Multiset (Kind × ℕ) :=
  A.bind fun a => a.2.map (Prod.mk (childType a))

def incidence (A : Bag) : Multiset (ℕ × ℕ) :=
  A.bind fun a => a.2.map (Prod.mk a.1)

def Good (A B : Bag) := A.map childType=B.map childType ∧ edges A=edges B

lemma bright_types (s : Side) : (bright s).map childType=Zero.neighbours s := by
  rw [bright,Multiset.map_map,Zero.neighbours]

lemma edges_add (A B : Bag) : edges (A+B)=edges A+edges B := by simp [edges]

lemma incidence_add (A B : Bag) : incidence (A+B)=incidence A+incidence B := by
  simp [incidence]

lemma cons_rows (i : ℕ) (W : Multiset Row) :
    (W.map (Multiset.cons i)).sum = W.card • ({i}:Row) + W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.card_cons,Multiset.sum_cons,
      succ_nsmul,←Multiset.singleton_add]
    ac_rfl

lemma total_pick (k : ℕ) (c : Row) :
    (c.powersetCard (k+1)).sum = (c.card-1).choose k • c := by
  induction c using Multiset.induction_on generalizing k with
  | empty =>
    rw [Multiset.powersetCard_eq_empty _ (by simp)]
    simp
  | cons i c ih =>
    cases k with
    | zero =>
      rw [one_pick]
      simp
    | succ k =>
      rw [Multiset.powersetCard_cons,Multiset.sum_add,cons_rows,Multiset.card_powersetCard,
        ih (k+1),ih k,Multiset.card_cons,Nat.add_sub_cancel,←Multiset.singleton_add,
        nsmul_add]
      by_cases h : c=0
      · simp [h]
      have he : c.card.choose (k+1)=(c.card-1).choose k+(c.card-1).choose (k+1) := by
        have hl := Multiset.card_pos.mpr h
        conv => lhs; lhs; rw [←Nat.sub_add_cancel hl]
        rw [Nat.choose_succ_succ]
      conv => rhs; rhs; lhs; rw [he]
      rw [add_nsmul]
      ac_rfl

def select (k : ℕ) (v : Kind × ℕ) :=
  (v.1.1-1).choose k • ({(v.1.2,v.2)} : Multiset (ℕ × ℕ))

lemma copy_map {α β : Type} (n : ℕ) (f : α → β) (s : Multiset α) :
    n • s.map f=s.bind fun a => n • ({f a}:Multiset β) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,←Multiset.singleton_add,nsmul_add,ih,Multiset.cons_bind]

lemma incidence_pick (k : ℕ) (a : Tag) :
    incidence (pick (k+1) a)=(a.2.map (Prod.mk (childType a))).bind (select k) := by
  have f (s : Multiset Row) :
      incidence (s.map (Prod.mk a.1))=s.sum.map (Prod.mk a.1) := by
    induction s using Multiset.induction_on with
    | empty => simp [incidence]
    | cons c s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,←ih]
      simp [incidence]
  rw [pick,f,total_pick]
  simp only [Multiset.map_nsmul,Multiset.bind_map,select,childType]
  exact copy_map _ _ _

lemma selected (k : ℕ) (A : Bag) :
    incidence (slice (k+1) A)=(edges A).bind (select k) := by
  induction A using Multiset.induction_on with
  | empty => simp [incidence,slice,edges]
  | cons a A ih =>
    rw [one,incidence_add,incidence_pick,ih]
    simp [edges]

theorem Good.all_incidence {A B : Bag} (e : Good A B) (k : ℕ) :
    incidence (slice (k+1) A)=incidence (slice (k+1) B) := by
  rw [selected,selected,e.2]

theorem Good.low {A B : Bag} (e : Good A B) : Below 2 A B := by
  intro k hk
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · have r := congrArg (Multiset.map (fun i : Kind => (i.2,(0:Row)))) e.1
    rw [Multiset.map_map,Multiset.map_map] at r
    rw [slice_zero,slice_zero]
    exact r
  have r := congrArg (Multiset.map (fun v : Kind × ℕ => (v.1.2,({v.2}:Row)))) e.2
  rw [edges,edges,Multiset.map_bind,Multiset.map_bind] at r
  simp only [Multiset.map_map] at r
  rw [slice_one,slice_one]
  exact r

end D7.Deck
