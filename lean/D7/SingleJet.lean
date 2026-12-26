import D7.SingleTransit

/-! # Separating positive typed rows after placing the centre and its direct row -/
noncomputable section
open DualNumber Polynomial
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma Placed.aligned (p : Placed s t u v) (i j : Fin 3) :
    slant x y z i s+slant x y z j t = slant x y z i u+slant x y z j v+
      (chosenPart i (RowRec.allocation x y z s u)-chosenPart j (RowRec.allocation x y z s u)) := by
  have h₀ := slant_total x y z p.good 0
  have h₂ := slant_total x y z p.good 2
  rcases State.states i with rfl|rfl|rfl <;> rcases State.states j with rfl|rfl|rfl <;>
    simp [chosenPart,RowRec.allocation,slant_one] <;> first | exact h₀ | exact h₂ | linear_combination h₀ |
      linear_combination h₂

lemma Placed.transit_pair (reg : TransRegular x y z) (p : Placed s t u v) (i j : Fin 3) :
    transit x y z a s i*transit x y z a t j =
    transit x y z a u i*transit x y z a v j*
      increment (chosenPart i (RowRec.allocation x y z s u)-chosenPart j (RowRec.allocation x y z s u)) := by
  have d₁ : axis x y z a i s=axis x y z a i u := by rw [axis,axis,p.first,p.dark]
  have d₂ : axis x y z a j t=axis x y z a j v := by rw [axis,axis,p.second,p.other]
  have mul (b c f g r w k : DualNumber K) : b*f*r*(k*(c*g*w))=b*c*(f*g*k)*(r*w) := by ring
  rw [transit_formula x y z a reg p.bare,full_transit x y z a reg t,
    transit_formula x y z a reg p.bare',full_transit x y z a reg v,
    d₁,d₂,p.leaves_eq,mul,mul (terminalAxis x z (brightLabels u)),←terminalAxis_add,
    ←terminalAxis_add,p.labels_eq,←increment_add,←increment_add,p.aligned x y z i j,
    increment_add (slant x y z i u + slant x y z j v)]
  simp only [mul_assoc]

lemma formal_condition : constY formalY+constY formalA=constY labelZ*(1+constY formalA) := by
  have h : formalY+formalA=labelZ*(1+formalA) := tilt_condition formalZ_ne
  simpa only [map_add,map_mul,map_one,RingHom.comp_apply,constY] using congrArg ((embedY JointField).comp C) h

lemma plain_ne (s : Trunk.Side) : plain formalY formalA s≠0 := by
  rw [plain,offWeight,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact (formal_shares formalZ _ (zero_row_positive hc)).1 e

lemma chosen_ne (s : Trunk.Side) : chosen formalY s≠0 := by
  apply mul_ne_zero (pow_ne_zero _ (varY_ne _))
  rw [Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact (formal_shares formalZ _ (zero_row_positive hc)).2 e

lemma formalA_ne : formalA≠0 := embedY_ne (tilt_ne formalZ_ne)

end D7.Single
