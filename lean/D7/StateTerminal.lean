import D7.StateBinary

/-!
# One factor of the deformation parameter for each terminal

At x = aT-1, v = bT-1, z = 1+T and y = r(1+T), the terminal
factor for a label j is exactly T times a polynomial whose constant
term is a-j or b-j. No power series or asymptotics are needed.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def pulse (a : ℚ) : ℚ[X] := C a * X - 1
def stretch (r : ℚ) : ℚ[X] := C r * (1+X)

def shortened (a : ℚ) : ℕ → ℚ[X]
  | 0 => C a
  | j+1 => shortened a j * (1+X) - 1

lemma shorten (a : ℚ) (j : ℕ) :
    1 + pulse a * (1+X)^j = X * shortened a j := by
  induction j with
  | zero => simp [shortened,pulse]
  | succ j ih =>
    rw [pow_succ,shortened]
    linear_combination (1+X)*ih

lemma shortened_zero (a : ℚ) (j : ℕ) : eval 0 (shortened a j) = a - j := by
  induction j with
  | zero => simp [shortened]
  | succ j ih =>
    simp [shortened,eval_mul,ih]
    ring

def shrunk (a : ℚ) (c : Row) := (c.map (shortened a)).prod
def residue (a : ℚ) (c : Row) := (c.map fun i : ℕ => a - (i:ℚ)).prod

lemma shrink (a : ℚ) (c : Row) :
    terminalProd (pulse a) (1+X) c = X^c.card * shrunk a c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,shrunk]
  | cons j c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,shorten,ih,
      Multiset.card_cons,pow_succ,shrunk,shrunk,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma shrunk_zero (a : ℚ) (c : Row) : eval 0 (shrunk a c) = residue a c := by
  simp [shrunk,residue,eval_multiset_prod,Multiset.map_map,shortened_zero]

def reducedLimb (a b r w : ℚ) (l : Limb) : ℚ[X] :=
  shrunk a (row l) + pulse w * stretch r ^ (row l).card *
    (1+X)^Trunk.label l * shrunk b (row l)

def reducedHalf (a b r w : ℚ) (s : Side) : ℚ[X] :=
  shrunk w (direct s) * ((children s).map (reducedLimb a b r w)).prod

def leadRow (a b r : ℚ) (c : Row) : ℚ := residue a c - r^c.card * residue b c

lemma limb_shrink (a b r w : ℚ) (l : Limb) :
    limbTerm (pulse a) (pulse b) (stretch r) (1+X) (pulse w) l =
      X^(row l).card * reducedLimb a b r w l := by
  rw [limbTerm,shrink,shrink,reducedLimb]
  ring

lemma reducedLimb_zero (a b r w : ℚ) (l : Limb) :
    eval 0 (reducedLimb a b r w l) = leadRow a b r (row l) := by
  simp [reducedLimb,pulse,stretch,eval_mul,eval_pow,shrunk_zero,leadRow]
  ring

lemma row_sizes (s : Side) :
    ((children s).map fun l => (row l).card).sum = (tips s).card := by
  rw [←tip_rows]
  generalize children s = c
  induction c using Multiset.induction_on with
  | empty => simp
  | cons l c ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,Multiset.card_add]

lemma half_shrink (a b r w : ℚ) (s : Side) :
    halfTerm (pulse a) (pulse b) (stretch r) (1+X) (pulse w) s =
      X^(terminals s).card * reducedHalf a b r w s := by
  rw [halfTerm,shrink,reducedHalf]
  have h := funext (limb_shrink a b r w)
  rw [h,Multiset.prod_map_mul,product_powers,row_sizes,terminals,Multiset.card_add,pow_add]
  ring

lemma reducedHalf_zero (a b r w : ℚ) (s : Side) :
    eval 0 (reducedHalf a b r w s) =
      residue w (direct s) * ((children s).map fun l => leadRow a b r (row l)).prod := by
  simp [reducedHalf,eval_mul,shrunk_zero,eval_multiset_prod,Multiset.map_map,reducedLimb_zero]

end D7.State

