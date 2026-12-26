import D7.LawInput

/-! # Linking the stabilized cutoff sum to the ordinary response -/
noncomputable section
open scoped Classical
open Filter
namespace D7.Arc
open Trunk Pole SeriesOps Initial Cutoff Deck Symbol

def settled (d h : ℕ) (L : Row) := den L*numerator d h L
def value (A B : Bag) (d : ℕ) := FD.delta A B (settled d)
def readBag (j d N : ℕ) (S : Finset ℕ) (A : Bag) :=
  ∑ h ∈ S, op (readLevel j h d N) (encode A h)

variable {j d : ℕ} {A B : Bag} {S : Finset ℕ}

lemma stabilize (a : Layer j A) (hd : 0<d) (incl : ∀ t∈A, t.1∈S) :
    ∀ᶠ N in atTop, readBag j d N S A=FD.total A (settled d) ∧
      evaluate N (FD.total A (R d))=FD.total A (settled d) := by
  induction A using Multiset.induction_on with
  | empty => simp [readBag,encode,FD.total]
  | cons t A ih =>
    have g := a t (Multiset.mem_cons_self ..)
    have k := incl _ (Multiset.mem_cons_self t A)
    have prev := ih (fun x hx => a x (Multiset.mem_cons_of_mem hx))
      (fun x hx => incl x (Multiset.mem_cons_of_mem hx))
    filter_upwards [prev,eventually_ge_atTop (t.1+t.2.sum+d)] with N q le
    rw [FD.total_cons,FD.total_cons,map_add,q.2,eval_response g.1 le]
    refine ⟨?_,rfl⟩
    simp only [readBag,encode_add,map_add,Finset.sum_add_distrib]
    rw [←readBag,q.1,Finset.sum_eq_single_of_mem t.1 k]
    · rw [piece,ite_eq_left rfl,on_monomial,map_one,one_mul,vec_den,read_end hd g.2.1 g.2.2 le]
      rfl
    intro h _ ne
    rw [piece,ite_eq_right (Ne.symm ne),map_zero]

lemma linked (l : Layer j A) (r : Layer j B) (hd : 0<d)
    {T : Table j} (roots : T.roots=indices A B) (f : T.poly=fun h => encode A h-encode B h) :
    ∀ᶠ N in atTop, totalLevel T d N=value A B d ∧
      evaluate N (Seat.responseAt A B d)=value A B d := by
  have a := stabilize (S:=indices A B) l hd (fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨t,Multiset.mem_add.mpr (.inl ht),rfl⟩))
  have b := stabilize (S:=indices A B) r hd (fun t ht =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨t,Multiset.mem_add.mpr (.inr ht),rfl⟩))
  filter_upwards [a,b] with N x y
  rw [totalLevel,roots,f,value,FD.delta,Seat.responseAt,FD.delta,map_sub,x.2,y.2]
  simp only [map_sub,Finset.sum_sub_distrib]
  rw [←readBag,←readBag,x.1,y.1]
  exact ⟨rfl,trivial⟩

end D7.Arc
