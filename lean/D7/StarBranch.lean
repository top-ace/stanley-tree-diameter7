import D7.StarScale

/-!
# Exact branch factors, with the difference quotient carried as data

The product for a terminal list has a constant part M and a remainder
t D.  Carrying D directly makes it possible to close a zero root without
cancelling a non-unit in the coefficient ring.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R : Type} [CommRing R] (t u : R) (y : ℕ → R)

def base (c : Row) := (c.map y).prod
def shifted (i : ℕ) := edgeVar u * X^i
def lower (i : ℕ) := C (y i) + C t * shifted u i
def bundle (c : Row) := (c.map (lower t u y)).prod

def quotient : List ℕ → R[X]
  | [] => 0
  | i::l => shifted u i * bundle t u y (↑l) + C (y i)*quotient l

def remainder (c : Row) := quotient t u y c.toList

lemma base_cons (i : ℕ) (c : Row) : base y (i ::ₘ c)=y i * base y c := by
  simp [base]

lemma bundle_cons (i : ℕ) (c : Row) :
    bundle t u y (i ::ₘ c)=lower t u y i * bundle t u y c := by simp [bundle]

lemma expand_list (l : List ℕ) :
    bundle t u y (↑l)=C (base y (↑l)) + C t * quotient t u y l := by
  induction l with
  | nil => simp [bundle,base,quotient]
  | cons i l ih =>
    rw [show (↑(i::l) : Row)=i ::ₘ ↑l from rfl,bundle_cons,base_cons,map_mul,quotient,lower]
    linear_combination C (y i) * ih

lemma expand_row (c : Row) :
    bundle t u y c=C (base y c) + C t * remainder t u y c := by
  simpa only [remainder,Multiset.coe_toList] using expand_list t u y c.toList

lemma phi_bundle (c : Row) :
    phi t u y (bundle t u y c)=t*(u*base y c + phi t u y (remainder t u y c)) := by
  have aux : phi t u y (C (base y c))=base y c*(t*u) := by
    simpa only [mul_one,phi_one] using scalar (phi t u y) (base y c) 1
  rw [expand_row,map_add,aux,scalar]
  ring

def sitting (a : Tag) := X^a.1 * bundle t u y a.2

def attached (a : Tag) : R[X] :=
  if a.1=0 then
    C (u*base y a.2 + phi t u y (remainder t u y a.2)) + edgeVar u * bundle t u y a.2
  else C (phi t u y (sitting t u y a)) + C t * edgeVar u * sitting t u y a

def leavesBelow (a : Tag) := a.1 + a.2.sum
def cost (a : Tag) := leavesBelow a + if a.1=0 then 1 else 0

lemma move_tip (i : ℕ) (hi : i≠0) :
    line t (branch (moved t u y) (X^i))=C (t^i)*lower t u y i := by
  have h : line t (X^i)=C (t^i)*X^i := by rw [map_pow,line_X,mul_pow,map_pow]
  rw [move_branch t u y _ _ _ h,phi_power _ _ _ hi,lower,shifted,mul_assoc (C t)]

lemma move_row (c : Row) (hc : ∀ i ∈ c, i≠0) :
    line t (c.map fun i => branch (moved t u y) (X^i)).prod=C (t^c.sum)*bundle t u y c := by
  induction c using Multiset.induction_on with
  | empty => simp [bundle]
  | cons i c ih =>
    have h := hc i (Multiset.mem_cons_self ..)
    have h' : ∀ j ∈ c, j≠0 := fun j hj => hc j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,move_tip _ _ _ _ h,ih h',
      Multiset.sum_cons,pow_add,map_mul,bundle_cons]
    ring

lemma move_limb (b : Limb) :
    line t (limb (moved t u y) (tag b))=C (t^leavesBelow (tag b))*sitting t u y (tag b) := by
  have h : ∀ i ∈ (tag b).2, i≠0 := fun i hi => (row_pos b i hi).ne'
  rw [limb,map_mul,map_pow,line_X,mul_pow,move_row t u y _ h,leavesBelow,pow_add,map_mul,
    sitting]
  simp only [map_pow]
  ring

theorem move_factor (b : Limb) :
    line t (branch (moved t u y) (limb (moved t u y) (tag b))) =
      C (t^cost (tag b)) * attached t u y (tag b) := by
  rw [move_branch _ _ _ _ _ _ (move_limb t u y b),cost,pow_add,map_mul,attached]
  by_cases h : (tag b).1=0
  · rw [ite_eq_left h,ite_eq_left h,sitting,h,pow_zero,one_mul,phi_bundle]
    simp only [map_mul,pow_one]
    ring
  rw [ite_eq_right h,ite_eq_right h,pow_zero,map_one,mul_one]

def arm (s : Trunk.Side) := ((s.map tag).map (attached t u y)).prod
def charge (s : Trunk.Side) := ((s.map tag).map cost).sum

theorem move_side (s : Trunk.Side) :
    line t (side (moved t u y) s)=C (t^charge s)*arm t u y s := by
  induction s using Multiset.induction_on with
  | empty => simp [side,arm,charge]
  | cons b s ih =>
    simp only [side,arm,charge,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      map_mul,move_factor,pow_add] at ih ⊢
    rw [ih]
    ring

theorem whole_formula (s v : Trunk.Side) :
    total (moved t u y) (Cuts.cutTable (n:=2) s v)=
      t^(charge s + charge v)*combine t u y (arm t u y s) (arm t u y v) := by
  refine (join_formula _ _ _).trans ?_
  rw [side_entry,side_entry,pow_add]
  exact move_pair _ _ _ _ _ _ _ _ _ (move_side t u y s) (move_side t u y v)

end D7.Hub
