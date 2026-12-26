import D7.StateHeads

/-!
# Two conditional products of the zero rows

When the two centres are affected, their types are known up to
interchange. Conditional on exactly one selected centre, the sum
of the two products is known. Their product is known separately
because every zero row occurs once in each state.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

structure Coupled (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  es : 0 < effective s
  et : 0 < effective t
  ds : zeroRows s ≠ 0
  dt : zeroRows t ≠ 0

variable {s t u w : Side}

lemma Coupled.dark (m : Coupled s t u w) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w :=
  regular_zero_rows m.compare m.lit m.es m.et

lemma Coupled.labels (m : Coupled s t u w) :
    Trunk.leaves s + Trunk.leaves t = Trunk.leaves u + Trunk.leaves w := by
  have h := congrArg (fun l => (l.map Prod.snd).sum)
    (affected_centres m.compare m.lit m.ds m.dt)
  simpa [centres,centreType] using h

lemma Coupled.exponents (m : Coupled s t u w) :
    effective s + effective t = effective u + effective w := by
  have h := congrArg (fun l => (l.map Prod.fst).sum)
    (affected_centres m.compare m.lit m.ds m.dt)
  have e : Trunk.degree s + Trunk.degree t = Trunk.degree u + Trunk.degree w := by
    simpa [centres,centreType,Trunk.degree] using h
  have d := congrArg Multiset.card (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add] at d
  simp only [direct_total] at e
  unfold effective
  omega

lemma Coupled.dims (m : Coupled s t u w) :
    dimCount s + dimCount t = dimCount u + dimCount w := by
  have e := congrArg Multiset.card m.dark
  have k := congrArg Multiset.sum (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add] at e
  rw [Multiset.sum_add,Multiset.sum_add] at k
  simp only [dimCount,dark_total]
  omega

variable {K : Type} [CommRing K] (x z a r : K)

def reversedDark (k : K) (s : Side) :=
  ((zeroRows s).map (flippedDark x z (a*(1-z*r)) r k)).prod

def reverseHead (s : Side) :=
  r^effective s * reversedDark x z a r r s +
    x * z^Trunk.leaves s * reversedDark x z a r 1 s

def mixed (s t : Side) :=
  r^effective t * (z^Trunk.leaves s * reversedDark x z a r 1 s * reversedDark x z a r r t)

lemma reversed_product (m : Coupled s t u w) (k : K) :
    reversedDark x z a r k s * reversedDark x z a r k t =
      reversedDark x z a r k u * reversedDark x z a r k w := by
  simp only [reversedDark,←Multiset.prod_add,←Multiset.map_add,m.dark]

lemma mixed_product (m : Coupled s t u w) :
    mixed x z a r s t * mixed x z a r t s =
      mixed x z a r u w * mixed x z a r w u := by
  have e (b c : Side) :
      mixed x z a r b c * mixed x z a r c b =
        r^(effective b+effective c)*z^(Trunk.leaves b+Trunk.leaves c) *
        (reversedDark x z a r 1 b * reversedDark x z a r 1 c) *
        (reversedDark x z a r r b * reversedDark x z a r r c) := by
    rw [mixed,mixed,pow_add,pow_add]; ring
  rw [e,e,m.exponents,m.labels,reversed_product _ _ _ _ m,reversed_product _ _ _ _ m]

lemma mixed_sum (m : Coupled s t u w) [IsDomain K] (hx : x ≠ 0)
    (he : reverseHead x z a r s * reverseHead x z a r t =
      reverseHead x z a r u * reverseHead x z a r w) :
    mixed x z a r s t + mixed x z a r t s =
      mixed x z a r u w + mixed x z a r w u := by
  have e (b c : Side) :
      reverseHead x z a r b * reverseHead x z a r c =
        r^(effective b+effective c) * (reversedDark x z a r r b * reversedDark x z a r r c) +
        x^2*z^(Trunk.leaves b+Trunk.leaves c) *
        (reversedDark x z a r 1 b * reversedDark x z a r 1 c) +
        x*(mixed x z a r b c + mixed x z a r c b) := by
    rw [reverseHead,reverseHead,mixed,mixed,pow_add,pow_add]; ring
  rw [e,e,m.exponents,m.labels,reversed_product _ _ _ _ m,reversed_product _ _ _ _ m] at he
  exact mul_left_cancel₀ hx (add_left_cancel he)

end D7.State

