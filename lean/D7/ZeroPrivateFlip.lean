import D7.ZeroPrivateFree

/-!
# Leading reversal at an isolated zero centre opposite a positive centre

The positive centre has no third entry. The reversed third contribution
from the zero centre loses one order for every positive child there.
This construction does not require knowing the positive centre degree.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma Quiet.active (e : Quiet s t u v) : positive s≠0 :=
  empty_width_lit e.trees.left (by simp [Trunk.widths,e.empty])

lemma Quiet.child_total (e : Quiet s t u v) : countBright s t=countBright u v := by
  have h := congrArg Multiset.card e.all_lit
  simpa only [countBright,allLit,litKinds,Multiset.card_cons,Multiset.card_add,
    Multiset.card_map,Nat.succ.injEq] using h

lemma Quiet.lead_sizes (e : Quiet s t u v) :
    0<(positive s).card ∧ 0<(positive s).card+effective t :=
  ⟨Multiset.card_pos.mpr e.active,Nat.add_pos_left (Multiset.card_pos.mpr e.active) _⟩

variable {K : Type} [CommRing K] (x z a r : K)

def mixedReversal (s t : Trunk.Side) :=
  flipped x z a r s * flipped x z a r t +
    a * (r^((positive s).card+effective t-1) * (reversedThird x z r s * revZero x z a r t) +
      x * r^(positive s).card * reversedThird x z r s * (z^leaves t * revOne x z a r t))

lemma rev_lit_states (y g : K) (h : r*y=1) (t : Trunk.Side) :
    r^effective t * revZero x z (r*g) r t = r^exponent t * leftState x x y z g t ∧
    z^leaves t * revOne x z (r*g) r t = r^exponent t * rightState x x y z g t := by
  have e := term_reverse x z r y g h t 1
  have f := term_reverse x z r y g h t y
  rw [mul_one] at e
  rw [h] at f
  have k : r^effective t * y^effective t=1 := by rw [←mul_pow,h,one_pow]
  constructor
  · rw [revZero,←e,exponent,pow_add,leftState]
    ring
  rw [revOne,←f,exponent,pow_add,rightState]
  linear_combination -z^leaves t * r^(lightCount t + dimCount t) * ordinaryTerm x x y z g y x t * k

lemma mixed_reverse (y g : K) (h : r*y=1) (hs : leaves s=0) (ht : leaves t≠0)
    (hp : 0 < (positive s).card+effective t) :
    r * mixedReversal x z (r*g) r s t =
      r^(exponent s + exponent t + 2) * scaledCore (n:=2) x x y z g s t := by
  have q : r*r^((positive s).card+effective t-1) = r^(positive s).card*r^effective t := by
    rw [←pow_succ',Nat.sub_add_cancel hp,pow_add]
  have k := (reversed_entries x z r y g h hs).2.2
  obtain ⟨l,w⟩ := rev_lit_states x z r y g h t
  have expand : r * mixedReversal x z (r*g) r s t =
      r * (flipped x z (r*g) r s * flipped x z (r*g) r t) +
      r*g * ((r^(positive s).card*reversedThird x z r s) *
        (r^effective t*revZero x z (r*g) r t) +
        r*x*(r^(positive s).card*reversedThird x z r s)*(z^leaves t*revOne x z (r*g) r t)) := by
    rw [mixedReversal]
    linear_combination r*g*(reversedThird x z r s * revZero x z (r*g) r t) * q
  rw [expand,k,l,w,←side_reverse x z r y g h,←side_reverse x z r y g h,
    core_join_three,no_third _ _ _ _ _ ht,pow_add,pow_add]
  linear_combination -(r^exponent s*r^exponent t*r*
    ((leftState x x y z g s+x*rightState x x y z g s) *
      (leftState x x y z g t+x*rightState x x y z g t) +
      g*upperThree x x y z g s 2 * leftState x x y z g t)) * h

end D7.Zero
