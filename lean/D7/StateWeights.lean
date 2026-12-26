import D7.GraphData

/-!
# Arbitrary finite colour substitutions in the unsigned cut table

For an open component the root's weight is withheld. This permits
zero weights and requires no division or restriction on the palette.
-/

noncomputable section
namespace D7.State
open D7.Cuts D7.Edges

variable {ι K : Type} [Fintype ι] [CommSemiring K] (a r : ι → K)

def partValue (p : Part) : K :=
  (p.map fun d => ∑ i, a i * r i ^ (d-1)).prod

def evaluate (d : Multiset Part) : K := (d.map (partValue a r)).sum

def held (i : ι) (x : Record) : K := r i ^ x.extra * partValue a r x.closed

def entry (s : Table) (i : ι) : K := (s.map (held a r i)).sum

def push (w : ι → K) (i : ι) : K := (∑ j, a j * w j) + r i * w i

lemma part_close (x : Record) :
    partValue a r (close x) = ∑ i, a i * held a r i x := by
  simp only [partValue,close,Multiset.map_cons,Multiset.prod_cons,Nat.add_sub_cancel,
    held,Finset.sum_mul,mul_assoc]

lemma evaluate_data (s : Table) : evaluate a r (data s) = ∑ i, a i * entry a r s i := by
  induction s with
  | nil => simp [evaluate,data,entry]
  | cons x s ih =>
    rw [show data (x::s) = close x ::ₘ data s from rfl, evaluate, Multiset.map_cons,
      Multiset.sum_cons,←evaluate,ih,part_close]
    simp only [entry,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]

lemma held_step (i : ι) (x y : Record) :
    held a r i (join x y) + held a r i (dropEdge x y) =
      held a r i x * (partValue a r (close y) + r i * held a r i y) := by
  simp only [held,join,dropEdge,partValue,Multiset.map_add,Multiset.prod_add,pow_add,pow_one]
  ring

lemma entry_graft (s t : Table) (i : ι) :
    entry a r (graft s t) i = entry a r s i * push a r (entry a r t) i := by
  rw [push,←evaluate_data]
  simp only [graft,entry,Graph.sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,held_step,List.sum_map_mul_left,List.sum_map_add,List.sum_map_mul_right,
    evaluate,data,Multiset.map_coe,List.map_map,Function.comp_def,Multiset.sum_coe]

lemma entry_leaf (i : ι) : entry a r leaf i = 1 := by
  simp [entry,leaf,held,partValue]

lemma entry_sprout {α : Type} (f : α → Table) (l : List α) (i : ι) :
    entry a r (sprout f l) i = (l.map fun x => push a r (entry a r (f x)) i).prod := by
  induction l with
  | nil => simp [sprout,entry_leaf]
  | cons x l ih =>
    rw [sprout,entry_graft,ih,List.map_cons,List.prod_cons,mul_comm]

lemma entry_centre {n : ℕ} (s : Multiset (Shape n)) (i : ι) :
    entry a r (centre s) i =
      (s.map fun x => push a r (entry a r (rooted n x)) i).prod := by
  have h := entry_sprout a r (rooted n) s.toList i
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList] at h
  exact h

theorem evaluate_cutTable {n : ℕ} (s t : Multiset (Shape n)) :
    evaluate a r (cutTable s t) =
      ∑ i, a i * (entry a r (centre s) i * push a r (entry a r (centre t)) i) := by
  simp only [cutTable,evaluate_data,entry_graft]

end D7.State

