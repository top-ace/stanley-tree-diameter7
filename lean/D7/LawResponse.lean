import D7.LawIterate

/-! # Specializing the response of the positive branches -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol SeriesOps

def den (L : Row) := (L.map fun i => 1+SeriesOps.y i).prod
def numerator (d h : ℕ) (L : Row) :=
  iterate (1+SeriesOps.y h) (fun t => Y (h+t)) d (L.card+1) L

variable {L : Row} {N n h d : ℕ}

lemma eval_den (le : L.sum≤N) : evaluate N (L.map b).prod=den L := by
  rw [map_multiset_prod,Multiset.map_map,den]
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl fun i hi => eval_b ((Multiset.le_sum_of_mem hi).trans le)

lemma eval_block (le : h+L.sum≤N) :
    evaluate N (block h L)=(1+SeriesOps.y h)*den L*Y (h+L.sum) := by
  rw [block_eq,map_mul,map_mul,eval_y le,eval_b (by omega),eval_den (by omega)]

lemma eval_full (le : h+L.sum+d≤N) :
    evaluate N (full h d L)=(1+SeriesOps.y h)*den L*Y (h+(L.sum+d)) := by
  rw [full,map_mul,map_mul,eval_y le,eval_b (by omega),eval_den (by omega),Nat.add_assoc]

lemma eval_iter (hp : 0<h) (le : h+L.sum+d≤N) (big : L.card<n) :
    evaluate N (R d h L)=den L*iterate (1+SeriesOps.y h) (fun t => Y (h+t)) d n L := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    rw [R_rest d h hp,map_sub,eval_full le,iterate,mul_sub,mul_left_comm (den L),
      ←mul_assoc, map_multiset_sum,Multiset.map_map,sum_multiply]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p ha
    have z := Multiset.mem_antidiagonal.mp (Multiset.mem_filter.mp ha).1
    have g := congrArg Multiset.sum z
    rw [Multiset.sum_add] at g
    have b := only_smaller ha
    have den_eq : den L=den p.1*den p.2 := by rw [←z,den,den,den,Multiset.map_add,Multiset.prod_add]
    rw [Function.comp_apply,map_mul,eval_block (by omega),ih (by omega) (by omega),den_eq]
    ring

lemma eval_response (hp : 0<h) (le : h+L.sum+d≤N) :
    evaluate N (R d h L)=den L*numerator d h L := eval_iter hp le (Nat.lt_succ_self _)

end D7.Arc
