import D7.ZeroBareLift

/-!
# The star comparison with the actual terminal lists

At fixed zero rows only the two centre terms can change in the first
variation. Their sum is the change of the direct terminal list because
the positive child types are known in aggregate. This gives the cleared
two-variable equation with no prescribed assignment of the positive roots.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma observed_centres {K : Type} [Field K] (y z a : K) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hy : y ≠ 0) (hy' : y ≠ 1) (h : y+a=z*(1+a)) (reg : RegularShares y a) :
    centreW y a s t * (centreSum y z s - centreSum y z u) +
      centreW y a t s * (centreSum y z t - centreSum y z v) = 0 := by
  have k := first_variation y z a m e hy hy' h reg
  obtain ⟨x,l,r⟩ := weights_align y a e
  have hu : childW y a s t = childW y a u v := by
    funext p
    rw [childW,childW,x,l]
  have hv : childW y a t s = childW y a v u := by
    funext p
    rw [childW,childW,totalW_swap y a t s,x,totalW_swap y a u v,r]
  unfold incidenceSum rowWeight at k
  rw [le,ri,hu,hv,l,r] at k
  rw [l,r]
  linear_combination k

def neighbourColumn (l : Multiset Kind) : B :=
  (l.map fun k => C ((X:R)^k.1) * X^k.2).sum

def labelColumn (c : Row) := RowRec.form RowRec.curve c

lemma neighbour_embedding (s : Trunk.Side) :
    centreSum starY starZ s = starEmbed (neighbourColumn (neighbours s)) := by
  rw [centre_value]
  simp [typeValue,starY,starZ,neighbourColumn,map_multiset_sum]

lemma neighbour_column_add (l k : Multiset Kind) :
    neighbourColumn (l+k) = neighbourColumn l + neighbourColumn k := by simp [neighbourColumn]

lemma column_terminals (c : Row) :
    neighbourColumn (c.map tipType) = (labelColumn c).map C := by
  induction c using Multiset.induction_on with
  | empty => simp [neighbourColumn,labelColumn,RowRec.form]
  | cons i c ih =>
    rw [Multiset.map_cons,neighbourColumn,Multiset.map_cons,Multiset.sum_cons,←neighbourColumn,ih]
    simp [labelColumn,RowRec.form,tipType,RowRec.curve]

lemma terminal_change (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    (neighbourColumn (neighbours s)-neighbourColumn (neighbours u)) +
    (neighbourColumn (neighbours t)-neighbourColumn (neighbours v)) =
    (labelColumn (direct s+direct t)-labelColumn (direct u+direct v)).map C := by
  have h := m.positive_types (aligned_centres e)
  rw [Multiset.map_add,Multiset.map_add] at h
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts,
    sub_add_sub_comm,←neighbour_column_add,←neighbour_column_add,
    add_add_add_comm,add_add_add_comm (b:=(positive u).map childType),
    h,neighbour_column_add,neighbour_column_add (l:=(direct u).map tipType+_),
    add_sub_add_right_eq_sub,←Multiset.map_add,←Multiset.map_add,column_terminals,
    column_terminals,Polynomial.map_sub]

lemma main_column (ht : widths t=0) :
    centreW starY starA s t =
      (starA * peelColumn^(widths s).card) *
        starEmbed (centreColumn (degree s) (degree t) (widths s)) := by
  rw [centreW,chosen,plain,chosen,ht,onWeight,onWeight,(star_products (widths s)).2]
  simp only [offWeight,Multiset.map_zero,Multiset.prod_zero,mul_one,centreColumn,
    _root_.map_mul,_root_.map_sub,_root_.map_one,_root_.map_pow,starY]
  ring

lemma second_column (ht : widths t=0) :
    centreW starY starA s t - centreW starY starA t s =
      (starA * peelColumn^(widths s).card) *
        starEmbed (differenceColumn (degree s) (degree t) (widths s)) := by
  rw [centre_difference,chosen,plain,chosen,plain,ht,onWeight,onWeight,(star_products (widths s)).2,(star_products (widths s)).1]
  simp only [offWeight,Multiset.map_zero,Multiset.prod_zero,mul_one,differenceColumn,
    _root_.map_mul,_root_.map_sub,_root_.map_pow,starY]
  ring

theorem star_observed (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v) (ht : widths t=0) :
    centreColumn (degree s) (degree t) (widths s) *
      (labelColumn (direct s+direct t)-labelColumn (direct u+direct v)).map C =
    differenceColumn (degree s) (degree t) (widths s) *
      (neighbourColumn (neighbours t)-neighbourColumn (neighbours v)) := by
  have h := observed_centres starY starZ starA m e le ri star_Y_nonzero star_Y_ne
    star_condition star_regular
  apply star_embed_inj
  apply mul_left_cancel₀ (mul_ne_zero star_a_ne (pow_ne_zero (widths s).card peel_column_ne))
  rw [←terminal_change m e,_root_.map_mul,_root_.map_mul,←mul_assoc,←mul_assoc,
    ←main_column ht,←second_column ht,_root_.map_add,_root_.map_sub,_root_.map_sub,
    ←neighbour_embedding,←neighbour_embedding,←neighbour_embedding,←neighbour_embedding]
  linear_combination h

end D7.Zero
