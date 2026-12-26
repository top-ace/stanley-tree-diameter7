import D7.ZeroPairPossible

/-!
# Resolving the double-degree exception by the ordinary edge derivative

The product (q_{2d} - q_d) q_{d,h} is a signed sum of six terminal
edge scores. Keep the positive and negative terms as two finite
multisets. The entry of parent type (d,0) on the negative side has
label 2h, so the table comparison detects every alleged exchange.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def extraPositive (d h : ℕ) : TypedTable :=
  {((d,h),h),((d+d,0),h+h),((d+d,0),h+h)}

def extraNegative (d h : ℕ) : TypedTable :=
  {((d,h),h+h),((d,0),h+h),((d+d,0),h)}

lemma extra_valid {d h : ℕ} (hd : 0<d) (hh : 0<h) :
    ValidTable (extraPositive d h) ∧ ValidTable (extraNegative d h) := by
  simp [ValidTable,extraPositive,extraNegative,hd,hh]

lemma ValidTable.add {a b : TypedTable} (ha : ValidTable a) (hb : ValidTable b) :
    ValidTable (a+b) := fun i hi => (Multiset.mem_add.mp hi).elim (ha i) (hb i)

variable {K : Type} [Field K]

lemma response_components {x a : K} (hx : x≠1) (ha : a≠1) (hx2 : x*x≠1) (ha2 : a*a≠1)
    (h : x*a≠1) :
    (response (x*x)-response x)*response (x*a) =
      response (x*a)*response a + response (x*x)*response (a*a) +
        response (x*x)*response (a*a) -
      (response (x*a)*response (a*a) + response x*response (a*a) + response (x*x)*response a) := by
  have p := sub_ne_zero.mpr hx
  have q := sub_ne_zero.mpr ha
  have r := sub_ne_zero.mpr hx2
  have w := sub_ne_zero.mpr ha2
  have k := sub_ne_zero.mpr h
  rw [←sq x] at r
  rw [←sq a] at w
  unfold response
  field_simp [r,w,p,q,k]
  ring

lemma extra_scores (y z : K) (reg : regularEdge y z) {d h : ℕ} (hd : 0<d) (hh : 0<h) :
    (typeShare y z (d+d,0)-typeShare y z (d,0))*typeShare y z (d,h) =
      tableCost y z (extraPositive d h)-tableCost y z (extraNegative d h) := by
  have hx : y^d≠1 := by simpa using reg d 0 (by omega)
  have ha : z^h≠1 := by simpa using reg 0 h (by omega)
  have hx2 : y^d*y^d≠1 := by simpa [pow_add] using reg (d+d) 0 (by omega)
  have ha2 : z^h*z^h≠1 := by simpa [pow_add] using reg 0 (h+h) (by omega)
  have e := response_components hx ha hx2 ha2 (reg d h (by omega))
  simp only [tableCost,extraPositive,extraNegative,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,typeShare,edgeWeight,pow_zero,mul_one,pow_add]
  linear_combination e

variable {s t u v : Trunk.Side} {j k : Tag}

lemma only_kind (hw : widths t=0) (h : positive t={j}) :
    childKinds t = {childType j} := by simp [child_kinds_split,hw,h]

lemma positive_label {t : Trunk.Side} {j : Tag} (h : positive t={j}) : 0<j.1 := by
  have he : j ∈ positive t := by rw [h];simp
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp he
  exact Nat.pos_of_ne_zero (Multiset.mem_filter.mp hb).2

lemma Exchange.score (m : Exchange s t u v j k) (y z : K) (h : regularEdge y z)
    (hy : y ≠ 0) (hd : y ≠ z) :
    tableCost y z (typedTable s+typedTable t) +
      (typeShare y z (degree s+degree s,0)-typeShare y z (degree s,0)) *
        typeShare y z (degree s,j.1) =
    tableCost y z (typedTable u+typedTable v) +
      (typeShare y z (degree s+degree s,0)-typeShare y z (degree s,0)) *
        typeShare y z (degree s,k.1) := by
  have a := all_edges_eq y z m.compare h hy hd
  obtain ⟨l,r⟩ := m.toAligned.centres
  have f : centreType s=(degree s,0) := Prod.ext rfl m.left.1
  have g : centreType t=(degree s+degree s,0) := Prod.ext m.relation.2.2.1 m.left.2
  rw [allEdges,allEdges,side_table,side_table,side_table,side_table,←l,←r,f,g,
    only_kind m.other m.first,only_kind m.other' m.second] at a
  have e := m.compare.child_types (aligned_centres m.toAligned)
  rw [allChildren,allChildren,Multiset.map_add,Multiset.map_add,
    ←childKinds,←childKinds,←childKinds,←childKinds,
    only_kind m.other m.first,only_kind m.other' m.second] at e
  have b := congrArg (shares y z) e
  rw [share_add,share_add] at b
  have u (j : Tag) : shares y z {childType j} = typeShare y z (j.2.card,j.1) := by
    simp [shares,childType]
  rw [u,u,m.relation.1,m.relation.2.1] at a b
  rw [table_add,table_add]
  linear_combination a-typeShare y z (degree s,0)*b

end D7.Zero
