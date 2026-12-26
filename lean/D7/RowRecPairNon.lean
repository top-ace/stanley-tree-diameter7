import D7.RowRecRank

/-!
# Nonvanishing for the product of two actual layer differences

Choose one row independently in each signed support. Every other
pair has strictly larger exponent. The coefficient of the preferred
pair is the product of its two multiplicity differences and the two
signed factorials.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer atVec)

def tagDiff {R : Type} [AddCommGroup R] (A B : Bag) (f : Tag → R) :=
  (A.map f).sum-(B.map f).sum

def pairEntry (a b : Tag) := pairR 0 a.1 b.1 a.2 b.2

def twoMarks (A B U V : Bag) :=
  tagDiff A B (fun a => tagDiff U V (pairEntry a))

variable {A B U V : Bag} {j l : ℕ}

lemma tagDiff_apply {R T : Type} [AddCommGroup R] [AddCommGroup T] (e : R →+ T)
    (A B : Bag) (f : Tag → R) : e (tagDiff A B f)=tagDiff A B (fun a => e (f a)) := by
  rw [tagDiff,map_sub,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

lemma tagDiff_one (a : Tag) (f : Tag → ℚ)
    (e : ∀ b∈changing A B, b≠a → f b=0) :
    tagDiff A B f = ((A.count a:ℚ)-B.count a)*f a := by
  have eq : tagDiff A B f=tagDiff (A-B) (B-A) f := by
    rw [tagDiff,tagDiff]
    have left : (A.map f).sum=((A-B).map f).sum+((A∩B).map f).sum := by
      rw [←Multiset.sum_add,←Multiset.map_add,Multiset.sub_add_inter]
    have right : (B.map f).sum=((B-A).map f).sum+((A∩B).map f).sum := by
      rw [Multiset.inter_comm A,←Multiset.sum_add,←Multiset.map_add,Multiset.sub_add_inter]
    rw [left,right,add_sub_add_right_eq_sub]
  have l : ((A-B).map f).sum=(A-B).count a • f a := by
    apply Multiset.sum_map_eq_nsmul_single a
    intro b ne hb
    exact e b (changing_mem.mpr (Multiset.mem_sub.mp hb).ne') ne
  have r : ((B-A).map f).sum=(B-A).count a • f a := by
    apply Multiset.sum_map_eq_nsmul_single a
    intro b ne hb
    exact e b (changing_mem.mpr (Multiset.mem_sub.mp hb).ne) ne
  rw [eq,tagDiff,l,r,Multiset.count_sub,Multiset.count_sub,nsmul_eq_mul,nsmul_eq_mul]
  rcases le_total (A.count a) (B.count a) with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]
    ring
  rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]
  ring

lemma joint_first (a b c d : Tag) (x : Pole.Regular j a) (y : Pole.Regular l b)
    (z : Pole.Regular j c) (t : Pole.Regular l d)
    (lc : c≠a → toLex (ranking a)<toLex (ranking c))
    (ld : d≠b → toLex (ranking b)<toLex (ranking d)) (other : c≠a ∨ d≠b) :
    toLex (jointRank a b)<toLex (jointRank c d) := by
  have h₁ (k : c≠a) := ranking_lift x z b y.1 (lc k)
  have h₂ (k : d≠b) : toLex (jointRank c b)<toLex (jointRank c d) := by
    rw [jointRank_swap c b,jointRank_swap c d]
    exact ranking_lift y t c z.1 (ld k)
  by_cases h : c=a
  · rw [←h]
    exact h₂ (other.resolve_left (not_not.mpr h))
  by_cases e : d=b
  · rw [e]
    exact h₁ h
  exact (h₁ h).trans (h₂ e)

theorem twoMarks_ne (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V)
    (left : A≠B) (right : U≠V) : twoMarks A B U V≠0 := by
  obtain ⟨x,hx,h⟩ := first_rank a b left
  obtain ⟨y,hy,k⟩ := first_rank u v right
  have ax := active_regular a b hx
  have by' := active_regular u v hy
  let Q := atVec (jointRank x y)
  have other (c d : Tag) (hc : c∈changing A B) (hd : d∈changing U V) (ne : c≠x ∨ d≠y) :
      Q (pairEntry c d)=0 := by
    have ct := active_regular a b hc
    have dt := active_regular u v hd
    exact (pair_front ct.1 dt.1 ct.2.1 dt.2.1).2 _
      (joint_first x y c d ax by' ct dt (h c hc) (k d hd) ne)
  have nz : Q (pairEntry x y)≠0 := by
    exact (pair_front ax.1 by'.1 ax.2.1 by'.2.1).1.trans_ne
      (mul_ne_zero (singletonFactor_ne _) (singletonFactor_ne _))
  have outer (c : Tag) (hc : c∈changing A B) (ne : c≠x) :
      Q (tagDiff U V (pairEntry c))=0 := by
    rw [tagDiff_apply,tagDiff_one y _ (fun d hd _ => other c d hc hd (.inl ne)),
      other c y hc hy (.inl ne),mul_zero]
  intro eq
  have e := congrArg Q eq
  rw [twoMarks,tagDiff_apply,tagDiff_one x _ outer,tagDiff_apply,
    tagDiff_one y _ (fun d hd ne => other x d hx hd (.inr ne)),map_zero] at e
  have xne : (A.count x:ℚ)≠B.count x := Nat.cast_injective.ne (changing_mem.mp hx)
  have yne : (U.count y:ℚ)≠V.count y := Nat.cast_injective.ne (changing_mem.mp hy)
  exact mul_ne_zero (sub_ne_zero.mpr xne) (mul_ne_zero (sub_ne_zero.mpr yne) nz) e

end D7.RowRec
