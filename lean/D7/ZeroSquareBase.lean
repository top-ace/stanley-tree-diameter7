import D7.ZeroSquareJoin

/-!
# Equal-profile comparison at the formal values Y and Z

The three constant entries are identical for all four sides and
nonzero. Equality of the joined expression is the actual three-state
specialization in the polynomial ring over ℚ(Z)(Y).
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z a : K)

def brightBase (i : Fin 3) : K := ![1,y,y] i

def stateBase (i : Fin 3) (d : ℕ) (m : Weights) : K :=
  brightBase y i ^ (d-m.card) * (m.map (mixBase y (mixLeft y i) (mixRight y a i))).prod

lemma neighbours_card (s : Trunk.Side) :
    (neighbours s).card = Trunk.degree s - (widths s).card := by
  rw [active_count,Nat.add_sub_cancel]
  simp [neighbours,posStars]

lemma bright_zero (s : Trunk.Side) (i : Fin 3) :
    (brightPart y z s i).coeff 0 = brightBase y i ^ (Trunk.degree s - (widths s).card) := by
  have e (k : Kind) : eval 0 (brightFactor y z i k) = brightBase y i := by
    rcases State.states i with rfl|rfl|rfl <;> simp [brightFactor,brightBase,eval_mul]
  rw [← neighbours_card,coeff_zero_eq_eval_zero,brightPart,eval_mul]
  simp [terminalSeries,eval_multiset_prod,eval_mul,e,Multiset.map_const']

lemma dark_zero (hy : y ≠ 0) (s : Trunk.Side) (i : Fin 3) :
    (darkPart y z a (zeroRows s) i).coeff 0 =
    ((widths s).map (mixBase y (mixLeft y i) (mixRight y a i))).prod := by
  rw [coeff_zero_eq_eval_zero,darkPart,eval_multiset_prod,Multiset.map_map,widths,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c _
  simp only [Function.comp_apply,← coeff_zero_eq_eval_zero]
  exact mixture_zero y z _ _ hy c

lemma state_zero (hy : y ≠ 0) {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    (statePoly y z a s i).coeff 0 = stateBase y a i (Trunk.degree s) (widths s) := by
  rw [state_formula y z a hs,zero_product_coeff,bright_zero,dark_zero y z a hy]
  rfl

lemma state_base_ne (reg : AllRegular y a) (s : Trunk.Side) (i : Fin 3) :
    stateBase y a i (Trunk.degree s) (widths s) ≠ 0 := by
  have h : brightBase y i ≠ 0 := by
    rcases State.states i with rfl|rfl|rfl <;> simp [brightBase,reg.1]
  apply mul_ne_zero (pow_ne_zero _ h)
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨p,hp,hk⟩ := Multiset.mem_map.mp hz
  exact mix_base_ne y a reg i p (widths_positive s p hp) hk

def Twin (s t : Trunk.Side) : Prop := Trunk.degree s = Trunk.degree t ∧ widths s = widths t

variable {s t u v : Trunk.Side}

lemma base_same (e : Twin s t) (hs : leaves s = 0) (ht : leaves t = 0) (i : Fin 3) :
    (polynomialSide s i).coeff 0 = (polynomialSide t i).coeff 0 := by
  have hy : formalY ≠ 0 := varY_ne _
  rw [polynomialSide,state_zero _ _ _ hy hs,state_zero _ _ _ hy ht,e.1,e.2]

theorem balanced_from_match (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    Balanced (polynomialSide s) (polynomialSide t) (polynomialSide u) (polynomialSide v) where
  nz i := by
    have h : AllRegular formalY formalA := full_regular formalZ_ne
    rw [polynomialSide,state_zero _ _ _ h.1 e.left.1]
    exact state_base_ne _ _ h s i
  left i := (base_same pair e.left.1 e.left.2 i).symm
  right i := (base_same (s:=s) (t:=u) ⟨e.headA,e.sizesA⟩ e.left.1 e.right.1 i).symm
  last i := (base_same (s:=s) (t:=v) ⟨pair.1.trans e.headB,pair.2.trans e.sizesB⟩
    e.left.1 e.right.2 i).symm
  diag := diagonal_two m e rows sq heads

lemma joined_equal (m : Trunk.Match s t u v) :
    joinedPair formalY formalA (polynomialSide s) (polynomialSide t) =
    joinedPair formalY formalA (polynomialSide u) (polynomialSide v) := by
  have base : formalY + formalA = labelZ * (1+formalA) := tilt_condition formalZ_ne
  exact m.core X X (C formalY) (C labelZ) ((1+X)*C formalA) (by
    have he := congrArg (C : JointField →+* Polynomial JointField) base
    simp only [map_add,map_mul,map_one] at he
    linear_combination (1+X)*he)

end D7.Zero
