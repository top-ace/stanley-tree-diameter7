import D7.LawLevel

/-! # Recovering the labelled row from its exponent vector -/
noncomputable section
open OrderDual
namespace D7.Arc
open Trunk Pole SeriesOps Cutoff Initial

def vec (L : Row) : Mon := (L.map fun i => Finsupp.single (toDual i) 1).sum

lemma vec_cons (i : ℕ) (L : Row) :
    vec (i ::ₘ L)=vec L+Finsupp.single (toDual i) 1 := by
  rw [vec,vec,Multiset.map_cons,Multiset.sum_cons,add_comm]

lemma vec_count (L : Row) (i : ℕ) : vec L (toDual i)=L.count i := by
  induction L using Multiset.induction_on with
  | empty => simp [vec]
  | cons k L ih =>
    simp only [vec_cons,Finsupp.add_apply,ih,Multiset.count_cons,Finsupp.single_apply]
    by_cases e : i=k
    · simp [e]
    simp [e,Ne.symm e]

lemma vec_inj : Function.Injective vec := by
  intro L M e
  apply Multiset.ext.mpr
  intro i
  rw [←vec_count,←vec_count,e]

lemma vec_card (L : Row) : weight (vec L)=L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [vec]
  | cons i L ih => rw [vec_cons,map_add,ih,Multiset.card_cons];simp [weight,Finsupp.weight_apply]

lemma vec_den (L : Row) : bs (vec L)=den L := by
  induction L using Multiset.induction_on with
  | empty => simp [vec,den,bs]
  | cons i L ih =>
    rw [vec_cons,bs_single,ih,mul_comm,den,den,Multiset.map_cons,Multiset.prod_cons];rfl

def padded (j N : ℕ) (n : Mon) : Row :=
  (Finset.univ : Finset (Fin j)).val.map (fun i => max 1 (cap n i.val N))

lemma padded_positive (j N : ℕ) (n : Mon) : Pole.valid (padded j N n) := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hi
  omega

lemma padded_card (j N : ℕ) (n : Mon) : (padded j N n).card=j := by
  simp [padded]

lemma actual_row {L : Row} {j : ℕ} (l : L.card=j) :
    (Finset.univ : Finset (Fin j)).val.map (fun i => value (vec L) i.val)=L := by
  apply Multiset.ext.mpr
  intro i
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have e := multiplicity ((vec_card L).trans l) i
  rw [vec_count] at e
  refine Eq.trans ?_ e
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro k _
  exact eq_comm

lemma padded_eq {L : Row} {j N : ℕ} (v : Pole.valid L) (l : L.card=j) (h : L.sum≤N) :
    padded j N (vec L)=L := by
  have g := actual_row l
  rw [padded]
  refine Eq.trans ?_ g
  apply Multiset.map_congr rfl
  intro i hi
  have k : value (vec L) i.val ∈ L :=
    Eq.mp (congrArg (fun K => value (vec L) i.val ∈ K) g) (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  have p := v _ k
  have m := Multiset.le_sum_of_mem k
  rw [cap,ite_eq_left (has_of_lt (by rw [vec_card,l];exact i.isLt))]
  omega

end D7.Arc
