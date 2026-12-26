import D7.ZeroStarJoin

/-!
# Regularity of the three-state products at a specified pole

Evaluating their coefficients uses only the ring operations. In
particular this is valid even when an individual spoke factor vanishes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State D7.Edges
open D7.RowRec (AtValue at_zero)

variable {K : Type} [Field K] {r : K} {P Q : Polynomial (RatY K)} {p q : Polynomial K}

structure AtThree (r : K) (P : Polynomial (RatY K)) (p : Polynomial K) : Prop where
  base : AtValue r (P.coeff 0) (p.coeff 0)
  next : AtValue r (P.coeff 1) (p.coeff 1)
  last : AtValue r (P.coeff 2) (p.coeff 2)

lemma AtThree.add (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P+Q) (p+q) := by
  constructor <;> rw [coeff_add,coeff_add]
  · exact a.base.add b.base
  · exact a.next.add b.next
  exact a.last.add b.last

lemma AtThree.sub (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P-Q) (p-q) := by
  constructor <;> rw [coeff_sub,coeff_sub]
  · exact a.base.sub b.base
  · exact a.next.sub b.next
  exact a.last.sub b.last

lemma AtThree.mul (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P*Q) (p*q) := by
  constructor
  · rw [zero_product_coeff,zero_product_coeff]
    exact a.base.mul b.base
  · rw [one_product_coeff,one_product_coeff]
    exact (a.base.mul b.next).add (a.next.mul b.base)
  rw [two_product_coeff,two_product_coeff]
  exact (a.base.mul b.last).add ((a.next.mul b.next).add (a.last.mul b.base))

lemma at_three_C {a : RatY K} {b : K} (h : AtValue r a b) : AtThree r (C a) (C b) := by
  constructor <;> simp [coeff_C,h,at_zero]

lemma at_three_zero (r : K) : AtThree r 0 0 := by simpa using at_three_C (at_zero r)

lemma at_three_one (r : K) : AtThree r 1 1 := by simpa using at_three_C (RowRec.at_one r)

lemma at_three_X (r : K) : AtThree r X X := by
  constructor <;> simp [coeff_X,at_zero,RowRec.at_one]

lemma at_three_prod {I : Type} (s : Multiset I)
    (u : I → Polynomial (RatY K)) (v : I → Polynomial K)
    (h : ∀ i ∈ s, AtThree r (u i) (v i)) : AtThree r (s.map u).prod (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_three_one r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma at_three_message {Y Z G : Polynomial (RatY K)} {y z g : Polynomial K}
    (hy : AtThree r Y y) (hz : AtThree r Z z) (hg : AtThree r G g)
    (n : ℕ) (s : Shape n) (i : Fin 3) :
    AtThree r (message X X Y Z G n s i) (message X X y z g n s i) := by
  have tipAt (i : Fin 3) : AtThree r (tip Z i) (tip z i) := by
    rcases states i with rfl|rfl|rfl
    · exact at_three_one r
    · exact hz
    exact at_three_zero r
  induction n generalizing i with
  | zero => exact tipAt i
  | succ n ih =>
    let m : Multiset (Shape n) := s
    have e (j : Fin 3) := at_three_prod m (fun b => message X X Y Z G n b j)
      (fun b => message X X y z g n b j) (fun b _ => ih b j)
    rw [message,message]
    split
    · exact tipAt i
    rcases states i with rfl|rfl|rfl
    · exact ((e 0).add ((at_three_X r).mul (e 1))).add (hg.mul (e 2))
    · exact ((hy.mul (e 0)).add (((at_three_X r).mul hy).mul (e 1))).add (hg.mul (e 2))
    exact ((hy.mul (e 0)).add ((at_three_X r).mul (e 1))).sub ((hy.add (at_three_X r)).mul (e 2))

lemma at_three_star {Y Z A : RatY K} {y z a : K}
    (hy : AtValue r Y y) (hz : AtValue r Z z) (ha : AtValue r A a) (s : Trunk.Side) :
    AtThree r (starPoly Y Z A s) (starPoly y z a s) := by
  have g := ((at_three_one r).add (at_three_X r)).mul (at_three_C ha)
  have h (i : Fin 3) : AtThree r (statePoly Y Z A s i) (statePoly y z a s i) :=
    at_three_prod s _ _ (fun b _ => at_three_message (at_three_C hy) (at_three_C hz) g 2 b i)
  exact ((h 0).add ((at_three_X r).mul (h 1))).add (g.mul (h 2))

end D7.Zero
