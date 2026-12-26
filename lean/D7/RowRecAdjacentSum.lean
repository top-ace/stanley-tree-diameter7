import D7.RowRecAdjacentPure

/-!
# Resolving the two totals

The sum of the normalized records and the merged total are respectively
the unweighted and width-weighted sums of the same two groups.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open State (collapsed)
open Quiet (Records)

variable {a b p : ℕ} {A B : Side}

def AdjacentSizes (p : ℕ) (A : Side) :=
  ∀ c ∈ A, c.card=p ∨ c.card=p+1

def atWidth (a b p : ℕ) (A : Side) := (group A p).map (collapsed a b)

lemma AdjacentSizes.split (e : AdjacentSizes p A) : group A p+group A (p+1)=A := by
  induction A using Multiset.induction_on with
  | empty => simp [group]
  | cons c A ih =>
    have h := ih (fun d hd => e d (Multiset.mem_cons_of_mem hd))
    rcases e c (Multiset.mem_cons_self ..) with a|a
    · simpa [group,←a,Multiset.cons_add] using congrArg (c ::ₘ ·) h
    simpa [group,a,Multiset.add_cons] using congrArg (c ::ₘ ·) h

lemma group_size (A : Side) (p : ℕ) : ∀ c ∈ group A p, c.card=p :=
  fun _ hc => (Multiset.mem_filter.mp hc).2.symm

lemma merge_form_add (a b : ℕ) (c d : Row) : form curve (merge a b (c+d)) =
    form curve (merge a b c)+form curve (merge a b d) := by
  simp [merge,form]

lemma merge_form_total (a b : ℕ) (A : Side) :
    form curve (merge a b A.sum)=((A.map (merge a b)).map (form curve)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [merge,form]
  | cons c A ih =>
    rw [Multiset.sum_cons,merge_form_add,ih,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons]

lemma width_sum (a b : ℕ) (A : Side) (hp : 0<p) :
    form curve (merge a b (group A p).sum)=C (p:ℚ)*(atWidth a b p A).sum := by
  rw [merge_form_total,Quiet.merged_polys a b hp (group_size A p),Multiset.sum_map_mul_left,
    Multiset.map_id',atWidth]

lemma AdjacentSizes.weighted (e : AdjacentSizes p A) (hp : 0<p) (a b : ℕ) :
    form curve (merge a b A.sum) =
      C (p:ℚ)*(atWidth a b p A).sum+C ((p+1:ℕ):ℚ)*(atWidth a b (p+1) A).sum := by
  conv => lhs;rw [←e.split,Multiset.sum_add]
  rw [merge_form_add,width_sum a b A hp,width_sum a b A (Nat.succ_pos _)]

lemma adjacent_union (e : Records a b A B) (f : AdjacentSizes p A) (g : AdjacentSizes p B) :
    atWidth a b p A+atWidth a b (p+1) A=atWidth a b p B+atWidth a b (p+1) B := by
  unfold atWidth
  rw [←Multiset.map_add,←Multiset.map_add,f.split,g.split,e.ratios]

lemma adjacent_total (e : Records a b A B) (f : AdjacentSizes p A)
    (g : AdjacentSizes p B) (hp : 0<p) :
    (atWidth a b (p+1) A).sum=(atWidth a b (p+1) B).sum := by
  have l := congrArg Multiset.sum (adjacent_union e f g)
  rw [Multiset.sum_add,Multiset.sum_add] at l
  have h := f.weighted hp a b
  rw [e.total,g.weighted hp,Nat.cast_succ,map_add,map_one] at h
  linear_combination -h-C (p:ℚ)*l

end D7.RowRec
