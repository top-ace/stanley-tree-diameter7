import D7.LawResponse

/-! # Restoring numerator variables by their indices -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol SeriesOps Cutoff

variable {L : Row} {N n h d : ℕ}

lemma iter_eq (u : PS) (F G : ℕ → PS) (v : Pole.valid L) (hd : 0<d)
    (e : ∀ i, 0 < i → i ≤ L.sum+d → F i=G i) :
    iterate u F d n L=iterate u G d n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,e _ (by omega) le_rfl]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p hp
    obtain ⟨a,b⟩ := Multiset.mem_filter.mp hp
    have z := Multiset.mem_antidiagonal.mp a
    obtain ⟨s,t⟩ := valid_parts v z
    have eq := congrArg Multiset.sum z
    rw [Multiset.sum_add] at eq
    rw [e _ (valid_sum s b) (by omega),ih t (fun i hi le => e i hi (by omega))]

lemma iter_diff (u : PS) (F G : ℕ → PS) (a : PS) (e : ∀ i, a ∣ F i-G i) :
    a ∣ iterate u F d n L-iterate u G d n L := by
  induction n generalizing L with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,iterate,sub_sub_sub_comm,←mul_sub,←Multiset.sum_map_sub]
    apply dvd_sub (dvd_mul_of_dvd_right (e _) _)
    apply Multiset.dvd_sum
    intro z hz
    obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hz
    rw [show ∀ x y z t : PS, x*y-z*t=(x-z)*y+z*(y-t) by intros;ring,←mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (e _) _) _)
      (dvd_mul_of_dvd_right ih _)

lemma cap_sum (L : Row) (N : ℕ) :
    min N (L.map (min N)).sum=min N L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    omega

lemma iter_cut (u : PS) (hh : 0<h) (d n N : ℕ) (L : Row) :
    iterate u (fun a => useLevel N (h+a)) d n (L.map (min N))=
      iterate u (fun a => useLevel N (h+a)) d n L := by
  have step (L : Row) (k : ℕ) :
      useLevel N (h+((L.map (min N)).sum+k))=useLevel N (h+(L.sum+k)) := by
    have c := cap_sum L N
    unfold useLevel
    split_ifs <;> first | rfl | omega | exact congrArg Y (by omega)
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,step,map_only,Multiset.map_map]
    congr 1
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p _
    simp only [mapped,Function.comp_apply,ih]
    exact congrArg (fun r => u*r*_) (step p.1 0)

end D7.Arc
