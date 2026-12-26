import D7.StateTerminal

/-!
# The product of row differences from the cut table

The number of terminal factors is known before the specialization.
After they are cancelled, setting T = 0 separates all vertices of
the twice-pruned core, including the two centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def padValue (a : ℚ) (i : ℕ) := if i=0 then 1 else a - i
def paddedResidue (a : ℚ) (c : Row) := (c.map (padValue a)).prod
def rowValue (a b r : ℚ) (c : Row) := paddedResidue a c - r^c.card * paddedResidue b c
def rowProduct (a b r : ℚ) (l : Multiset Row) := (l.map (rowValue a b r)).prod

lemma no_zero_pad (a : ℚ) {c : Row} (h : ∀ j ∈ c, 0 < j) :
    paddedResidue a c = residue a c := by
  exact congrArg Multiset.prod (Multiset.map_congr rfl
    (fun j hj => ite_eq_right (h j hj).ne'))

lemma direct_residue (a : ℚ) (s : Side) :
    paddedResidue a (centralRow s) = residue a (direct s) := by
  have e := no_zero_pad a (c:=direct s) (fun _ => direct_pos s)
  rw [centralRow,paddedResidue,Multiset.map_add,Multiset.prod_add,←paddedResidue,
      ←paddedResidue,e]
  simp [paddedResidue,padValue]

lemma rowProduct_side (a b r : ℚ) (s : Side) :
    rowProduct a b r (rows s) =
      eval 0 (reducedHalf a b r a s) -
        r^(active s).card * eval 0 (reducedHalf a b r b s) := by
  have e (l : Limb) : rowValue a b r (row l) = leadRow a b r (row l) := by
    rw [rowValue,leadRow,no_zero_pad a (row_pos l),no_zero_pad b (row_pos l)]
  rw [rowProduct,rows,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map]
  simp only [Function.comp_def,e,reducedHalf_zero]
  rw [rowValue,direct_residue,direct_residue,centre_card]
  ring

def reducedTree (a b r : ℚ) (s t : Side) : ℚ[X] :=
  twoJoin (pulse a) (pulse b) (stretch r)
    (reducedHalf a b r a s)
    (stretch r ^ (active s).card * (1+X)^Trunk.leaves s * reducedHalf a b r b s)
    (reducedHalf a b r a t)
    (stretch r ^ (active t).card * (1+X)^Trunk.leaves t * reducedHalf a b r b t)

lemma tree_reduce (a b r : ℚ) (s t : Side) :
    scaledCore (n:=2) (pulse a) (pulse b) (stretch r) (1+X) 0 s t =
    X^(terminals s + terminals t).card * reducedTree a b r s t := by
  rw [binary_core,half_shrink,half_shrink,half_shrink,half_shrink,
    Multiset.card_add,pow_add,reducedTree,twoJoin,twoJoin]
  ring

lemma tree_zero (a b r : ℚ) (s t : Side) :
    eval 0 (reducedTree a b r s t) = r * rowProduct a b r (rows s + rows t) := by
  have h (u v : Multiset Row) :
      rowProduct a b r (u+v) = rowProduct a b r u * rowProduct a b r v := by
    simp [rowProduct]
  rw [h,rowProduct_side,rowProduct_side]
  simp only [reducedTree,twoJoin,eval_mul,eval_pow,pulse,stretch,eval_add,eval_sub,
    eval_X,eval_C,eval_one,mul_zero,add_zero,one_pow]
  ring

theorem rowProduct_eq {s t u w : Side} (m : Match s t u w)
    (a b r : ℚ) (hr : r ≠ 0) (ha : r*b = a) :
    rowProduct a b r (rows s + rows t) = rowProduct a b r (rows u + rows w) := by
  have he : stretch r * (1 + pulse b) + 0 = (1+X) * (1 + pulse a + 0) := by
    rw [←ha,pulse,pulse,stretch,map_mul]
    ring
  have h := m.core (pulse a) (pulse b) (stretch r) (1+X) 0 he
  rw [tree_reduce,tree_reduce,m.tips] at h
  have e := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h)
  rw [tree_zero,tree_zero] at e
  exact mul_left_cancel₀ hr e

end D7.State

