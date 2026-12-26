import D7.OrientLabels
import D7.StateDegrees

/-!
# Symmetric incidence from edge degrees

Each terminal contributes its edge to the parent and one edge per
original leaf. The latter disappear against every positive test pair.
-/
noncomputable section
namespace D7.Inc
open D7.State (ends EdgeList)
open RowRec

def leg (d l : ℕ) : EdgeList :=
  if l=0 then 0 else ends d l ::ₘ Multiset.replicate l (ends l 0)

def legs (d : ℕ) (c : Row) := (c.map (leg d)).sum
def table (A : Side) := (A.map fun c => legs c.card c).sum

def both (p i : ℕ) (E : EdgeList) := E.count (p,i) + E.count (i,p)

lemma both_add (p i : ℕ) (E F : EdgeList) : both p i (E+F)=both p i E + both p i F := by
  simp only [both,Multiset.count_add]
  omega

lemma both_one (p i d l : ℕ) : both p i {ends d l} =
    (if d=p ∧ l=i then 1 else 0) + (if d=i ∧ l=p then 1 else 0) := by
  by_cases h : d≤l
  · simp [both,Multiset.count_singleton,ends,h,eq_comm]
  simp [both,Multiset.count_singleton,ends,h,eq_comm,and_comm,add_comm]

lemma both_leg {p i : ℕ} (hp : 0<p) (hi : 0 < i) (d l : ℕ) :
    both p i (leg d l)=
    (if d=p ∧ l=i then 1 else 0) + (if d=i ∧ l=p then 1 else 0) := by
  have hz (n : ℕ) : both p i (Multiset.replicate n (ends l 0))=0 := by
    induction n with
    | zero => simp [both]
    | succ n ih =>
      rw [Multiset.replicate_succ,←Multiset.singleton_add,both_add,ih,both_one]
      simp [hp.ne,hi.ne]
  by_cases h : l=0
  · simp [h,leg,both,hp.ne,hi.ne]
  rw [leg,ite_eq_right h,←Multiset.singleton_add,both_add,hz,add_zero,both_one]

lemma both_legs {p i : ℕ} (hp : 0<p) (hi : 0 < i) (d : ℕ) (c : Row) :
    both p i (legs d c)=(if p=d then c.count i else 0)+(if i=d then c.count p else 0) := by
  induction c using Multiset.induction_on with
  | empty => simp [both,legs]
  | cons l c ih =>
    rw [legs,Multiset.map_cons,Multiset.sum_cons,both_add,both_leg hp hi,←legs,ih,
      Multiset.count_cons,Multiset.count_cons]
    simp only [eq_comm (a:=d),eq_comm (a:=l)]
    split_ifs <;> omega

lemma table_add (A B : Side) : table (A+B)=table A+table B := by
  simp [table]

lemma freq_add (A B : Side) (p i : ℕ) : freq (A+B) p i=freq A p i + freq B p i := by
  simp [freq,group]

lemma both_eq {p i : ℕ} (hp : 0<p) (hi : 0 < i) (A : Side) :
    both p i (table A)=freq A p i + freq A i p := by
  induction A using Multiset.induction_on with
  | empty => simp [both,table,freq,group]
  | cons a A ih =>
    rw [table,Multiset.map_cons,Multiset.sum_cons,both_add,both_legs hp hi,←table,ih]
    by_cases h : p=a.card <;> by_cases k : i=a.card <;>
      simp [freq,group,h,k] <;> omega

theorem from_table {A B : Side} (e : A.map N=B.map N)
    (hz : ∀ p, freq A p 0=freq B p 0) (h : table A=table B) :
    ∀ p, (group A p).sum=(group B p).sum := by
  apply orient e hz
  intro p i hp hi
  rw [←both_eq hp hi,←both_eq hp hi,h]

end D7.Inc
