import D7.RowRecSelected

/-!
# Regular evaluation at x=-1

Every terminal edge has positive parent label and positive terminal
label, including when the shifted parent has width zero. Thus the
selected-minus-ordinary response has a regular value at minus one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY varY_ne formalY formalZ labelZ JointField TypedTable
  edgeWeight regularEdge typeShare tableCost)
open Trunk (Kind)

def lowerEdge (k : Kind × ℕ) : Kind × ℕ := ((k.1.1-1,k.1.2),k.2)

def lowerTable (T : TypedTable) := T.map lowerEdge

def sideTable (s : Trunk.Side) := Deck.edges (Deck.bright s)

lemma side_valid (s : Trunk.Side) : ∀ e∈sideTable s, 0<e.1.1 ∧ 0<e.1.2 ∧ 0<e.2 := by
  intro e he
  obtain ⟨a,ha,h⟩ := Multiset.mem_bind.mp he
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  have k := Machine.bright_valid s a ha
  exact ⟨Multiset.card_pos.mpr (by intro eq; simp [eq] at hi),k.1,k.2 i hi⟩

lemma formal_regular : regularEdge formalY labelZ :=
  D7.Zero.edge_regular_form formalZ (D7.Zero.independent_powers _)

variable {K : Type} [Field K] {y z : K}

lemma tip_end (h : regularEdge y z) {i : ℕ} (hi : 0 < i) :
    AtValue (-1:K) (tipSlope (varY K) (constY z) i)
      ((1-z)*D7.Zero.response (z^i)) := by
  have hz : z^i≠1 := by simpa using h 0 i (by omega)
  have hi' := (at_literal (-1) z).pow i
  have hd : 1+(-1:K)*z^i≠0 := by rw [neg_one_mul,←sub_eq_add_neg]; exact sub_ne_zero.mpr hz.symm
  have hv := ((((at_literal (-1) z).sub (at_one _)).mul hi').div
    ((at_one _).add ((at_var _).mul hi')) hd)
  have eq : (z-1)*z^i/(1+(-1:K)*z^i)=(1-z)*D7.Zero.response (z^i) := by
    rw [D7.Zero.response,neg_one_mul,←sub_eq_add_neg,←neg_sub (z^i) 1,div_neg]
    ring
  rw [eq] at hv
  exact hv

lemma root_end (h : regularEdge y z) (k : Kind) (hp : 0<k.1) :
    AtValue (-1:K) (rootSlope (varY K) (constY y) (constY z) 0 k)
      (typeShare y z k) := by
  have hw : edgeWeight y z k≠1 := h _ _ (by omega)
  have w := (at_var (-1)).mul (((at_literal (-1) y).pow k.1).mul ((at_literal (-1) z).pow k.2))
  have hd : 1+(-1:K)*edgeWeight y z k≠0 := by
    rw [neg_one_mul,←sub_eq_add_neg]; exact sub_ne_zero.mpr hw.symm
  have hv := w.div ((at_one _).add w) hd
  have eq : (-1:K)*edgeWeight y z k/(1+(-1:K)*edgeWeight y z k)=typeShare y z k := by
    rw [typeShare,D7.Zero.response,neg_one_mul,←sub_eq_add_neg,←neg_sub (edgeWeight y z k) 1,
      neg_div_neg_eq]
  rw [←eq]
  exact hv

lemma shifted_end (h : regularEdge y z) (hy : y≠0) (k : Kind) (hp : 0<k.1) (hr : 0<k.2) :
    AtValue (-1:K) (rootSlope (varY K) (constY y) (constY z) 2 k)
      (typeShare y z (k.1-1,k.2)) := by
  let b := edgeWeight y z (k.1-1,k.2)
  have hn : b≠1 := h _ _ (by omega)
  have hw : edgeWeight y z k=y*b := by
    unfold b
    simp only [edgeWeight,←mul_assoc,←pow_succ',Nat.sub_add_cancel hp]
  have w := (at_var (-1)).mul (((at_literal (-1) y).pow k.1).mul ((at_literal (-1) z).pow k.2))
  have hd : y+(-1:K)*edgeWeight y z k≠0 := by
    rw [neg_one_mul,←sub_eq_add_neg,hw,←mul_one_sub]
    exact mul_ne_zero hy (sub_ne_zero.mpr hn.symm)
  have hv := w.div ((at_literal _ _).add w) hd
  have eq : (-1:K)*edgeWeight y z k/(y+(-1:K)*edgeWeight y z k)=typeShare y z (k.1-1,k.2) := by
    change _=b/(b-1)
    rw [neg_one_mul,←sub_eq_add_neg,hw,←mul_one_sub,←neg_sub b 1,mul_neg,neg_div_neg_eq,
      mul_div_mul_left _ _ hy]
  rw [←eq]
  exact hv

def shiftedCost (T : TypedTable) :=
  tableCost formalY labelZ (lowerTable T)-tableCost formalY labelZ T

lemma side_end (s : Trunk.Side) :
    AtValue (-1:JointField)
      (slant (varY JointField) (constY formalY) (constY labelZ) 2 s -
       slant (varY JointField) (constY formalY) (constY labelZ) 0 s)
      ((1-labelZ)*shiftedCost (sideTable s)) := by
  unfold slant edgeSlope shiftedCost tableCost lowerTable
  rw [Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
  apply at_sum
  intro e he
  obtain ⟨hp,hr,ht⟩ := side_valid s e he
  have h := ((shifted_end formal_regular (varY_ne _) e.1 hp hr).mul
    (tip_end formal_regular ht)).sub ((root_end formal_regular e.1 hp).mul (tip_end formal_regular ht))
  simp only [Function.comp_apply,lowerEdge]
  convert h using 1
  ring

lemma side_cost_eq {s u : Trunk.Side} (h : measured s u=0) :
    shiftedCost (sideTable s)=shiftedCost (sideTable u) := by
  have v := (side_end s).sub (side_end u)
  rw [measured,allocation] at h
  rw [h] at v
  have hn : labelZ≠1 := by
    have k := formal_regular 0 1 (by decide)
    simpa using k
  exact mul_left_cancel₀ (sub_ne_zero.mpr hn.symm) (sub_eq_zero.mp (v.unique (at_zero _)))

end D7.RowRec
