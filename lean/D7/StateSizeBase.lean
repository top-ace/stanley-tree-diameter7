import D7.StateRoof

/-!
# A size filter for zero rows

Along this polynomial curve a row of width q has a common factor
T^min(p,q). The normalized ordinary right term starts at
λ^q−∏(λ−ℓ), and the normalized third state starts at the free marker.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (p : ℕ) (l w : ℚ)

def selector := C l - X^p*C w
def markB := X*selector p l w
def markV := C l*X*(1+X)-1
def markA := X^p*C w*(1+X)
def lensTip (l : ℚ) (i : ℕ) : Uni := shortened l i+X*C l*(1+X)^i
def lensRow (l : ℚ) (c : Row) := (c.map (lensTip l)).prod

lemma mark_rule : 1+markV l+markA p w = (1+X)*(markB p l w+markA p w) := by
  unfold markV markA markB selector
  ring

lemma mark_ne (h : 0<p) (hl : 0<l) : markB p l w ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro e
  have k := congrArg (eval 0) e
  simp [selector,h.ne',hl.ne'] at k

lemma mark_eq {s t u v : Side} (m : Match s t u v) (h : bothLit s t)
    (hp : 0<p) (hl : 0<l) :
    roof (markB p l w) (1+X) (markV l) (markA p w) s t =
      roof (markB p l w) (1+X) (markV l) (markA p w) u v :=
  roof_poly m h _ _ _ _ (mark_ne p l w hp hl) (mark_rule p l w)

lemma lens_tip (i : ℕ) : 1+markV l*(1+X)^i = X*lensTip l i := by
  have h := shorten l i
  unfold pulse at h
  unfold markV lensTip
  linear_combination h

lemma lens_row (c : Row) : terminalProd (markV l) (1+X) c = X^c.card*lensRow l c := by
  induction c using Multiset.induction_on with
  | empty => simp [lensRow,terminalProd]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,lens_tip,ih,
      Multiset.card_cons,pow_succ]
    simp only [lensRow,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma lens_at (c : Row) : eval 0 (lensRow l c) = residue l c := by
  simp [lensRow,lensTip,eval_multiset_prod,Multiset.map_map,shortened_zero,residue]

def cutLoss (l : ℚ) (c : Row) := l^c.card-residue l c

def markOrd (h : ℕ) (c : Row) :=
  selector p l w ^ c.card * (1+X)^c.sum + markV l * (1+X)^h * lensRow l c

def markLit (j : Tag) := X*selector p l w * (1+X)^j.1 * lensRow l j.2
def markStar (c : Row) := C w*(1+X)*terminalProd (markB p l w) (1+X) c

def markLeft (c : Row) := X^(c.card-p)*(X*selector p l w*lensRow l c) +
  X^(p-c.card)*markStar p l w c
def markRight (c : Row) := X^(c.card-p)*markOrd p l w 0 c +
  X^(p-c.card)*markStar p l w c

lemma mark_ord_at (hp : 0<p) (h : ℕ) (c : Row) :
    eval 0 (markOrd p l w h c) = cutLoss l c := by
  simp [markOrd,selector,markV,lens_at,hp.ne',cutLoss,sub_eq_add_neg]

lemma mark_star_at (c : Row) : eval 0 (markStar p l w c) = w := by
  simp [markStar,markB,terminalProd,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma mark_lit_low (j : Tag) :
    shineL 0 (markB p l w) (1+X) (markV l) j = X^j.2.card * markLit p l w j := by
  rw [shineL,zero_mul,zero_add,lens_row,markB,markLit]
  ring

lemma mark_lit_high (j : Tag) :
    shineR 0 (markB p l w) (1+X) (markV l) j = X^j.2.card * markOrd p l w j.1 j.2 := by
  rw [shineR,ground_zero,lens_row,markOrd,markB,mul_pow]
  ring

lemma mark_low (c : Row) :
    shadeL 0 (markB p l w) (1+X) (markV l) (markA p w) c =
      X^(min c.card p) * markLeft p l w c := by
  rw [shadeL,zero_mul,zero_add,lens_row,markLeft,mul_add,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(c.card-p)=c.card by omega,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(p-c.card)=p by omega,
    markStar,markA,markB]
  ring

lemma mark_high (c : Row) :
    shadeR 0 (markB p l w) (1+X) (markV l) (markA p w) c =
      X^(min c.card p) * markRight p l w c := by
  rw [shadeR,ground_zero,lens_row,markRight,mul_add,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(c.card-p)=c.card by omega,
    ←mul_assoc (X^min c.card p),←pow_add,show min c.card p+(p-c.card)=p by omega,
    markStar,markOrd,markA,markB,pow_zero,mul_pow]
  ring

end D7.State
