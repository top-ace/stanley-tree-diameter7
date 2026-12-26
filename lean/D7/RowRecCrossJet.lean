import D7.RowRecSlope

/-!
# The remaining slope is a single difference of selected weights

All products with both or neither centre selected are fixed. In each
of the two other combinations the change is an increment with opposite
sign. This calculation does not divide by a centre entry.
-/

noncomputable section
open DualNumber Polynomial
namespace D7.RowRec
open D7.Zero (Oriented pin increment increment_add bright_totals firstJet)
open Trunk (zeroRows)

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

def allocation (s u : Trunk.Side) :=
  (slant x y z 2 s-slant x y z 0 s)-(slant x y z 2 u-slant x y z 0 u)

def chosenPart (i : Fin 3) (d : K) := if i=2 then d else 0

lemma aligned_slants (m : Trunk.Match s t u v) (o : Oriented s t u v) (i j : Fin 3) :
    slant x y z i s+slant x y z j t = slant x y z i u+slant x y z j v+
      (chosenPart i (allocation x y z s u)-chosenPart j (allocation x y z s u)) := by
  have h₀ := slant_total x y z (o.good m) 0
  have h₂ := slant_total x y z (o.good m) 2
  rcases State.states i with rfl|rfl|rfl <;> rcases State.states j with rfl|rfl|rfl <;>
    simp [chosenPart,allocation,slant_one] <;> first | exact h₀ | exact h₂ | linear_combination h₀ |
      linear_combination h₂

lemma transit_pair (reg : TransRegular x y z) (m : Trunk.Match s t u v)
    (o : Oriented s t u v) (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (i j : Fin 3) :
    transit x y z a s i*transit x y z a t j =
    transit x y z a u i*transit x y z a v j*
      increment (chosenPart i (allocation x y z s u)-chosenPart j (allocation x y z s u)) := by
  have sums := bright_totals m o.toAligned (by intro p;rw [o.rows]) (by rw [o.first.1,o.second.1])
  have d₁ : axis x y z a i s=axis x y z a i u := by rw [axis,axis,o.first.1,l]
  have d₂ : axis x y z a j t=axis x y z a j v := by rw [axis,axis,o.second.1,r]
  have mul (b c f g p q : DualNumber K) : b*f*p*(c*g*q)=b*c*(f*g)*(p*q) := by ring
  rw [transit_formula x y z a reg o.left.1,transit_formula x y z a reg o.left.2,
    transit_formula x y z a reg o.right.1,transit_formula x y z a reg o.right.2,
    d₁,d₂,mul,mul (terminalAxis x z (D7.Zero.brightLabels u)),←terminalAxis_add,
    ←terminalAxis_add,sums,←increment_add,←increment_add,aligned_slants x y z m o i j,
    increment_add (slant x y z i u + slant x y z j v)]
  simp only [mul_assoc]

lemma transit_core (m : Trunk.Match s t u v) (h : y+a=z*(1+a)) :
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a s) (transit x y z a t)=
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a u) (transit x y z a v) := by
  have e := m.core (C x) (C x + X*C (z-1)) (C y) (C z) (C ((1+x)*a)+X*C y) (by
    have he := congrArg (C : K →+* K[X]) h
    simp only [map_add,map_mul,map_one,map_sub] at he ⊢
    linear_combination (1+C x)*he)
  have k := congrArg firstJet e
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_add firstJet,map_mul firstJet,D7.Zero.firstJet_C,D7.Zero.firstJet_X] at k
  exact k

lemma joined_parts (x v y g : DualNumber K) (A B : State.Vector3 (DualNumber K)) :
    State.joined x v y g A B =
    y*(A 0*B 0 + x*(A 0*B 1+A 1*B 0)+x*v*(A 1*B 1)) - g*(y+x)*(A 2*B 2) +
      g*((y*(A 2*B 0)+x*(A 2*B 1))+(y*(A 0*B 2)+x*(A 1*B 2))) := by
  simp [State.joined,State.transfer,State.vertex,Fin.sum_univ_three]
  ring

def preference {R : Type} [CommRing R] (x y g : R) (A B : Fin 3 → R) :=
  g*(y*(A 2*B 0-A 0*B 2)+x*(A 2*B 1-A 1*B 2))

theorem joined_slant {A B U V : State.Vector3 (DualNumber K)} {x v y g : DualNumber K} {d : K}
    (parts : ∀ i j, A i*B j=U i*V j*increment (chosenPart i d-chosenPart j d))
    (he : State.joined x v y g A B=State.joined x v y g U V) :
    preference x.fst y.fst g.fst (fun i => (U i).fst) (fun i => (V i).fst) * d=0 := by
  rw [joined_parts,joined_parts] at he
  simp only [parts,chosenPart,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,
    ite_false,ite_true,sub_self,zero_sub,sub_zero,D7.Zero.increment_zero,mul_one,
    add_right_inj] at he
  have h := congrArg TrivSqZeroExt.snd he
  simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_add,DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul,D7.Zero.increment_fst,D7.Zero.increment_snd] at h
  unfold preference
  linear_combination h

end D7.RowRec
