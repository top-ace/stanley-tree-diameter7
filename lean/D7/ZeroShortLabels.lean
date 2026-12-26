import D7.ZeroShortCoefficient
import D7.PureExpanded

/-!
# Aggregate identities when a centre is not a branching row

Removing the padding zeros from the degree-indexed totals gives the
sum of the centre terminals and all child terminals, with arbitrary
weights on the sizes. This identity survives an unmarked centre even
when its size also occurs on the opposite side.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (z : K)

def unpadded (r : Row) := (r.map fun i => if i=0 then 0 else z^i).sum

def summedRows (f : ℕ → K) (A : Multiset Row) :=
  (A.map fun c => f c.card * unpadded z c).sum

lemma unpadded_add (c d : Row) : unpadded z (c+d) = unpadded z c + unpadded z d := by
  simp [unpadded]

lemma unpadded_sum (A : Multiset Row) : (A.map (unpadded z)).sum = unpadded z A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [unpadded]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,unpadded_add]

lemma unpadded_positive {c : Row} (h : ∀ i ∈ c, 0 < i) :
    unpadded z c = labelSum z c := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i hi
  exact ite_eq_right (h i hi).ne'

lemma unpadded_centre (s : Trunk.Side) :
    unpadded z (State.centralRow s) = labelSum z (direct s) := by
  rw [State.centralRow,unpadded_add,unpadded_positive z (fun i hi => State.direct_pos s hi)]
  simp [unpadded]

lemma summed_group (A : Multiset Row) (f : ℕ → K) (p : ℕ) :
    summedRows z f (RowRec.group A p) = f p * unpadded z (RowRec.group A p).sum := by
  rw [summedRows,← unpadded_sum,← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [(Multiset.mem_filter.mp hc).2]

lemma summed_equal {A B : Multiset Row} (f : ℕ → K)
    (h : ∀ p, (RowRec.group A p).sum = (RowRec.group B p).sum) :
    summedRows z f A = summedRows z f B := by
  let S := (RowRec.profile A + RowRec.profile B).toFinset
  have sub (M : Multiset Row) (hm : ∀ i ∈ M, i.card ∈ S) :
      summedRows z f M = ∑ p ∈ S, f p * unpadded z (RowRec.group M p).sum := by
    simp only [← summed_group]
    exact grouped_values M S _ hm
  rw [sub A (fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
      (.inl (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)))),
    sub B (fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩))))]
  exact Finset.sum_congr rfl (fun p _ => by rw [h p])

lemma pure_centre (y : K) {s : Trunk.Side} (hs : positive s = 0) :
    centreSum y z s = labelSum z (direct s) := by
  rw [centre_value,neighbours_parts,hs,Multiset.map_zero,add_zero]
  simp [typeValue,labelSum,tipType,Function.comp_def]

lemma pure_sum {s : Trunk.Side} (hs : positive s = 0) (f : ℕ → K) :
    summedRows z f (State.rows s) =
      f (degree s)*labelSum z (direct s) + rowWeight z f s := by
  rw [State.rows,Pure.child_pool hs,summedRows,Multiset.map_cons,Multiset.sum_cons,
    unpadded_centre,State.centre_card]
  congr 1
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  rw [unpadded_positive z (row_pos b)]

lemma summed_add (A B : Multiset Row) (f : ℕ → K) :
    summedRows z f (A+B) = summedRows z f A + summedRows z f B := by
  simp [summedRows]

variable {s t u v : Trunk.Side}

theorem pure_aggregate (m : Pure.Aligned s t u v) (f : ℕ → K) :
    f (degree s)*labelSum z (direct s) + rowWeight z f s +
      (f (degree t)*labelSum z (direct t) + rowWeight z f t) =
    f (degree s)*labelSum z (direct u) + rowWeight z f u +
      (f (degree t)*labelSum z (direct v) + rowWeight z f v) := by
  have e := summed_equal z f (Pure.all_totals m)
  rw [summed_add,summed_add,pure_sum z m.a.2,pure_sum z m.b.2,
    pure_sum z m.c.2,pure_sum z m.d.2,←m.ds,←m.dt] at e
  exact e

lemma weight_single {c : Row} (hs : zeroRows s = {c}) (f : ℕ → K) :
    rowWeight z f s = f c.card * labelSum z c := by simp [rowWeight,hs]

lemma constant_weight (s : Trunk.Side) :
    rowWeight z (fun _ => 1) s = labelSum z (zeroRows s).sum := by
  simp only [rowWeight,one_mul,label_total]

end D7.Zero
