import D7.PositiveIncidence
import D7.RowRecShort

/-! # The positive-branch input, with precise multiplicity conventions -/
noncomputable section
namespace D7.Deck
open Trunk

def bucket (A : Bag) (t : Kind) : Multiset Row :=
  (A.filter fun a => childType a=t).map Prod.snd

def typed (A : Bag) (t : Kind) := (bucket A t).sum

lemma edge_fibre (A : Bag) (t : Kind) :
    ((edges A).filter fun a => a.1=t).map Prod.snd=typed A t := by
  induction A using Multiset.induction_on with
  | empty => simp [typed,bucket,edges]
  | cons a A ih =>
    rw [←Multiset.singleton_add,edges_add,Multiset.filter_add,Multiset.map_add,ih]
    have e : edges {a}=a.2.map (Prod.mk (childType a)) := by simp [edges]
    rw [e,Multiset.filter_map]
    by_cases h : childType a=t <;> simp [h,typed,bucket,Multiset.map_map]

lemma count_fibre (S : Multiset (Kind × ℕ)) (t : Kind) (l : ℕ) :
    (((S.filter fun a => a.1=t).map Prod.snd).count l)=S.count (t,l) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨r,i⟩ := a
    by_cases hr : r=t
    · subst r
      simp [Multiset.count_cons,ih]
    simp [hr,Ne.symm hr,ih]

theorem good_iff (A B : Bag) :
    Good A B ↔ A.map childType=B.map childType ∧ ∀ t, typed A t=typed B t := by
  constructor
  · exact fun e => ⟨e.1,fun t => by rw [←edge_fibre,←edge_fibre,e.2]⟩
  rintro ⟨h,z⟩
  refine ⟨h,Multiset.ext.mpr ?_⟩
  rintro ⟨t,l⟩
  rw [←count_fibre,←count_fibre,edge_fibre,edge_fibre,z]

lemma bucket_card (A : Bag) (t : Kind) : (bucket A t).card=(A.map childType).count t := by
  rw [bucket,Multiset.card_map,Multiset.count_eq_card_filter_eq,Multiset.filter_map,
    Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  exact fun _ _ => eq_comm

lemma row_type {A : Bag} {t : Kind} {c : Row} (h : c∈bucket A t) : c.card=t.1 := by
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  exact congrArg Prod.fst (Multiset.mem_filter.mp ha).2

lemma bucket_filter (A : Bag) (t : Kind) :
    (bucket A t).map (Prod.mk t.2) = A.filter fun a => childType a=t := by
  rw [bucket,Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  apply Multiset.map_congr rfl
  intro a ha
  exact Prod.ext (congrArg Prod.snd (Multiset.mem_filter.mp ha).2.symm) rfl

lemma buckets_injective {A B : Bag} (h : ∀ t, bucket A t=bucket B t) : A=B := by
  apply Multiset.ext.mpr
  intro a
  have r := bucket_filter A (childType a)
  rw [h,bucket_filter] at r
  have f := congrArg (Multiset.count a) r
  simpa using f.symm

def Sparse (A : Bag) := ∀ t : Kind, 2≤t.1 → (A.map childType).count t≤1

lemma sparse_equal {A B : Bag} (e : Good A B) (s : Sparse A) : A=B := by
  apply buckets_injective
  intro t
  have k : (bucket A t).card=(bucket B t).card := by rw [bucket_card,bucket_card,e.1]
  have h : (bucket A t).sum=(bucket B t).sum := ((good_iff _ _).mp e).2 t
  by_cases zero : t.1=0
  · have c (W : Bag) : bucket W t=Multiset.replicate (bucket W t).card 0 := by
      apply Multiset.eq_replicate_card.mpr
      exact fun _ he => Multiset.card_eq_zero.mp ((row_type he).trans zero)
    exact (c A).trans (by rw [k]; exact (c B).symm)
  by_cases one : t.1=1
  · have f (W : Bag) := RowRec.singles_sum (bucket W t) (fun _ he => (row_type he).trans one)
    rw [←f A,←f B,h]
  have l := s t (by omega)
  rw [←bucket_card] at l
  by_cases empty : (bucket A t).card=0
  · rw [Multiset.card_eq_zero.mp empty,Multiset.card_eq_zero.mp (k.symm.trans empty)]
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show (bucket A t).card=1 by omega)
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp (show (bucket B t).card=1 by omega)
  rw [ha,hb,Multiset.sum_singleton,Multiset.sum_singleton] at h
  rw [ha,hb,h]

end D7.Deck
