import D7.MarkLine

/-! # Augmented selections preserve all the required incidence equations -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def insertLabel (i : ℕ) (A : Bag) := A.map fun a => (a.1,i ::ₘ a.2)
def frequencies (j : ℕ) (k : Kind) := Multiset.replicate (k.1.choose j) k.2

lemma freq_eq (j : ℕ) (A : Bag) :
    (slice j A).map Prod.fst=(A.map childType).bind (frequencies j) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih =>
    rw [Deck.one,Multiset.map_add,ih,Multiset.map_cons,Multiset.cons_bind]
    simp [pick,Multiset.map_map,Multiset.map_const',childType,frequencies]

lemma insert_edges (i : ℕ) (A : Bag) :
    incidence (insertLabel i A) =
    (A.map Prod.fst).map (fun r => (r,i))+incidence A := by
  induction A using Multiset.induction_on with
  | empty => simp [insertLabel,incidence]
  | cons a A ih =>
    simp only [insertLabel,incidence,Multiset.map_cons,Multiset.cons_bind] at ih ⊢
    rw [ih]
    simp only [Multiset.cons_add]
    rw [show (fun x : ℕ => (a.1,x))=Prod.mk a.1 from rfl]
    ac_rfl

variable {A B : Bag} {j i : ℕ}

lemma insert_layer (u : Layer j A) (hi : 0 < i) : Layer (j+1) (insertLabel i A) := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨p,v,l⟩ := u c hc
  exact ⟨p,valid_add v hi,by simp [l]⟩

lemma selected_incidence (g : Good A B) (hj : 0<j) :
    incidence (slice j A)=incidence (slice j B) := by
  cases j with
  | zero => omega
  | succ k => exact g.all_incidence k

lemma insert_equal (g : Good A B) (hj : 0<j) (i : ℕ) :
    incidence (insertLabel i (slice j A))=incidence (insertLabel i (slice j B)) := by
  rw [insert_edges,insert_edges,selected_incidence g hj,freq_eq,freq_eq,g.1]

def markShift (i : ℕ) (A B : Bag) := FD.delta A B (fun h => responseD h i)
def normShift (i : ℕ) (A B : Bag) := C (b i)*markShift i A B

lemma insert_total (u : Layer j A) (i : ℕ) :
    FD.total (insertLabel i A) D=((j+1:ℕ):Poly)*(C (b i)*FD.total A (fun h => responseD h i)) := by
  rw [←FD.total_scale,←FD.total_scale,FD.total,insertLabel,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  simp only [Function.comp_apply,Symbol.append,(u a ha).2.2,Nat.cast_succ]
  rfl

lemma norm_line (x : Allowed A) (y : Allowed B) (g : Good A B) (hj : 0<j) (hi : 0 < i) :
    Line (j+1) (normShift i (slice j A) (slice j B)) := by
  have p := slice_layer x j
  have q := slice_layer y j
  refine ⟨j+1,by omega,_,_,insert_layer p hi,insert_layer q hi,insert_equal g hj i,?_⟩
  rw [nsmul_eq_mul,normShift,markShift,FD.delta,FD.delta,insert_total p,insert_total q,
    mul_sub,mul_sub]

end D7.Seat
