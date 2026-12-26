import D7.Comparison
import Mathlib.Data.Multiset.Powerset

/-!
# Positive branches via finite subrow counts

Order j lists all j-element selections from each terminal row, with
their own root. This is the divided-power (binomial) basis. It counts
different occurrences of an equal label separately. The transform is
triangular with diagonal one, including the rows of length zero.
-/
noncomputable section
namespace D7.Deck
open Trunk

abbrev Bag := Multiset Tag

def pick (j : ℕ) (a : Tag) := (a.2.powersetCard j).map (Prod.mk a.1)
def slice (j : ℕ) (A : Bag) := A.bind (pick j)
def Below (j : ℕ) (A B : Bag) := ∀ k, k<j → slice k A=slice k B
def First (j : ℕ) (A B : Bag) := Below j A B ∧ slice j A≠slice j B

variable {A B : Bag} {a b : Tag} {j : ℕ}

lemma plus (j : ℕ) (A B : Bag) : slice j (A+B)=slice j A+slice j B := by simp [slice]

lemma one (j : ℕ) (a : Tag) (A : Bag) : slice j (a ::ₘ A)=pick j a+slice j A := by
  simp [slice]

lemma picked (h : a ∈ slice j A) : ∃ b ∈ A, a.1=b.1 ∧ a.2≤b.2 ∧ a.2.card=j := by
  obtain ⟨b,hb,k⟩ := Multiset.mem_bind.mp h
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp k
  exact ⟨b,hb,rfl,Multiset.mem_powersetCard.mp hr⟩

lemma highest (a : Tag) : pick a.2.card a={a} := by simp [pick]

lemma self_mem (h : a ∈ A) : a ∈ slice a.2.card A :=
  Multiset.mem_bind.mpr ⟨a,h,by rw [highest];simp⟩

lemma maximal (A : Bag) (h : A≠0) : ∃ a ∈ A, ∀ b ∈ A, b.2.card≤a.2.card := by
  classical
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨a,ha,top⟩ := Finset.exists_max_image A.toFinset (fun v => v.2.card)
    ⟨b,Multiset.mem_toFinset.mpr hb⟩
  exact ⟨a,Multiset.mem_toFinset.mp ha, fun b hb => top b (Multiset.mem_toFinset.mpr hb)⟩

lemma member (a : Tag) (h : a∈A) (top : ∀ b ∈ A, b.2.card≤a.2.card)
    (e : ∀ j, slice j A=slice j B) : a∈B := by
  have t := self_mem h
  rw [e] at t
  obtain ⟨b,hb,eq,le,_⟩ := picked t
  have u := self_mem hb
  rw [←e] at u
  obtain ⟨c,hc,_,l,_⟩ := picked u
  have q := (Multiset.card_le_card l).trans (top c hc)
  exact (Prod.ext eq (Multiset.eq_of_le_of_card_le le q) : a=b).symm ▸ hb

theorem injective (e : ∀ j, slice j A=slice j B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases h : A=0
    · subst A
      by_contra ne
      obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm ne)
      have k := self_mem hb
      rw [←e] at k
      simp [slice] at k
    obtain ⟨a,ha,ht⟩ := maximal A h
    have hb := member a ha ht e
    obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
    apply congrArg (Multiset.cons a)
    apply ih A' (Multiset.lt_cons_self _ _)
    intro k
    have f := e k
    rw [one,one] at f
    exact add_left_cancel f

theorem first_exists (ne : A≠B) : ∃ k, First k A B := by
  classical
  have ex : ∃ k, slice k A≠slice k B := by
    by_contra! h
    exact ne (injective h)
  exact ⟨Nat.find ex,fun k h => not_ne_iff.mp (Nat.find_min ex h),Nat.find_spec ex⟩

lemma slice_zero (A : Bag) : slice 0 A=A.map (fun a => (a.1,0)) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih => rw [one,ih]; simp [pick]

lemma one_pick (c : Row) : c.powersetCard 1=c.map (fun i => ({i}:Row)) := by
  induction c using Multiset.induction_on with
  | empty => rw [Multiset.powersetCard_eq_empty 1 (by simp), Multiset.map_zero]
  | cons i c ih =>
    rw [show 1=0+1 from rfl,Multiset.powersetCard_cons,ih]
    simp
    rw [add_comm,Multiset.singleton_add]

lemma slice_one (A : Bag) :
    slice 1 A=A.bind (fun a => a.2.map (fun i => (a.1,{i}))) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih => rw [one,ih]; simp [pick,one_pick, Multiset.map_map]

end D7.Deck
