import D7.LawPlain

/-! # The numerator recurrence for an arbitrary number of marked shifts -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol

def iterate {T : Type} [CommRing T] (u : T) (F : ℕ → T) (d : ℕ) : ℕ → Row → T
  | 0, _ => 0
  | n+1, L => u*F (L.sum+d) -
      ((only L).map fun p => u*F p.1.sum*iterate u F d n p.2).sum

lemma R_rest (d h : ℕ) (hp : 0<h) (L : Row) :
    R d h L=full h d L-((only L).map fun p => block h p.1*R d h p.2).sum := by
  have m := invert (A h) (responseQ h d) (response h d) (cut_zero h) (responseQ_eq h hp d) L
  have z := head_sum L.card (S:=only L) (f:=fun p => A h p.1*responseQ h d p.2)
    (g:=fun p => block h p.1*R d h p.2) (fun p a => by
      rw [←FD.split_size (Multiset.mem_filter.mp a).1]
      exact (cut_head h hp _).mul (quotient_head h hp d _))
  have b := ((response_head h hp d L).sub z).2
  rw [←m] at b
  exact b

def mapped (f : ℕ → ℕ) (p : Row × Row) := (p.1.map f,p.2.map f)

lemma map_split (f : ℕ → ℕ) (L : Row) :
    (L.map f).antidiagonal=L.antidiagonal.map (mapped f) := by
  induction L using Multiset.induction_on with
  | empty => simp [mapped]
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.antidiagonal_cons,Multiset.antidiagonal_cons,ih,
      Multiset.map_add,Multiset.map_map,Multiset.map_map,Multiset.map_map,Multiset.map_map]
    simp only [mapped,Function.comp_def,Prod.map,id_eq,Multiset.map_cons]

lemma map_only (f : ℕ → ℕ) (L : Row) :
    only (L.map f)=(only L).map (mapped f) := by
  simp only [only,map_split,Multiset.filter_map]
  apply congrArg (Multiset.map _)
  apply Multiset.filter_congr
  intro p _
  simp [mapped]

lemma only_smaller {p : Row × Row} {L : Row} (h : p∈only L) : p.2.card<L.card := by
  obtain ⟨t,g⟩ := Multiset.mem_filter.mp h
  have := FD.split_size t
  have := Multiset.card_pos.mpr g
  omega

variable {T U : Type} [CommRing T] [CommRing U]

lemma map_iterate (f : T →+* U) (u : T) (F : ℕ → T) (d n : ℕ) (L : Row) :
    f (iterate u F d n L)=iterate (f u) (f ∘ F) d n L := by
  induction n generalizing L with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,iterate,map_sub,map_multiset_sum,Multiset.map_map]
    simp only [map_mul,Function.comp_def,ih]

lemma same_constant (u : T) (d e n : ℕ) (L : Row) (f : ℕ → ℕ) :
    iterate u (fun _ => 1) d n (L.map f)=iterate u (fun _ => 1) e n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,map_only,Multiset.map_map]
    simp only [mapped,Function.comp_def,ih]

end D7.Arc
