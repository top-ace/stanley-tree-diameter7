import D7.RowRecStarFacts

/-!
# Orienting the exceptional single zero edge by two ordinary evaluations

Swapping two different endpoint weights would make the positive
centre's response independent of y. Test it at y=2 and y=3, with
the terminal variable fixed at 5.
-/

noncomputable section
namespace D7.RowRec
open Trunk (leaves widths degree zeroRows positive direct childType centreType childData)
open D7.Zero (typeShare tipShares regularEdge sideEdges tableCost shares childKinds typedTable)

variable {s t u v : Trunk.Side}

lemma pure_tip_rows {c : Row} (p : positive s=0) (r : zeroRows s={c}) :
    childData s={(0,c)} := by
  rw [←Trunk.split_children,p,r,add_zero,Multiset.map_singleton]

lemma opposite_arm (y z : ℚ) {c : Row} (p : positive s=0) (r : zeroRows s={c}) :
    sideEdges y z s =
      typeShare y z (centreType s)*tipShares z (direct s)+
      typeShare y z (c.card,0)*tipShares z c+
      typeShare y z (centreType s)*typeShare y z (c.card,0) := by
  rw [D7.Zero.side_table,typedTable,D7.Zero.table_add,D7.Zero.table_part,
    childKinds,pure_tip_rows p r,
    show Deck.edges ({(0,c)}:Deck.Bag)=c.map (Prod.mk (c.card,0)) by simp [Deck.edges,childType],
    D7.Zero.table_part]
  simp [shares,childType]

lemma isolate_arm (e : OppositeTips s t u v) (y z : ℚ) : sideEdges y z t=sideEdges y z v := by
  have he : childData t=childData v := by
    rw [←Trunk.split_children,←Trunk.split_children,e.same,e.second,e.fourth]
  rw [D7.Zero.side_table,D7.Zero.side_table,typedTable,typedTable,childKinds,childKinds,
    e.heads,e.tips,e.tips',he]

lemma high_regular (y : ℚ) (hy : 1<y) : regularEdge y 5 := by
  intro i j h
  apply ne_of_gt
  rcases eq_zero_or_pos i with rfl|hi
  · rw [pow_zero,one_mul]
    exact one_lt_pow₀ (by norm_num) (by omega)
  exact one_lt_mul_of_lt_of_le (one_lt_pow₀ hy hi.ne') (one_le_pow₀ (by norm_num))

lemma share_injective {x y : ℚ} (hx : x≠1) (hy : y≠1)
    (he : D7.Zero.response x=D7.Zero.response y) : x=y := by
  rw [D7.Zero.response,D7.Zero.response,div_eq_div_iff (sub_ne_zero.mpr hx)
    (sub_ne_zero.mpr hy)] at he
  linear_combination -he

lemma distinct_heads (e : OppositeTips s t u v) (y : ℚ) (hy : 1<y) :
    typeShare y 5 (centreType s) ≠ typeShare y 5 (centreType u) := by
  intro he
  have p := Trunk.centre_positive e.trees.left
  have q := Trunk.centre_positive e.trees.left'
  change D7.Zero.response (y^degree s*5^leaves s)=D7.Zero.response (y^degree u*5^leaves u) at he
  rw [e.bare,e.bare',pow_zero,mul_one,mul_one] at he
  exact e.unmatched ((pow_right_strictMono₀ hy).injective
    (share_injective (one_lt_pow₀ hy p.ne').ne' (one_lt_pow₀ hy q.ne').ne' he))

lemma opposite_relation (e : OppositeTips s t u v) {c d : Row}
    (a : zeroRows s={c}) (b : zeroRows u={d}) (y : ℚ) (hy : 1<y) (ne : y≠5) :
    typeShare y 5 (centreType t)=tipShares 5 d-tipShares 5 (direct s) := by
  have cs : (c.card,0)=centreType u := by
    have k := e.star
    rw [widths,a,Multiset.map_singleton,Multiset.singleton_inj] at k
    exact Prod.ext k e.bare'.symm
  have du : (d.card,0)=centreType s := by
    have k := e.otherStar
    rw [widths,b,Multiset.map_singleton,Multiset.singleton_inj] at k
    exact Prod.ext k e.bare.symm
  have he := D7.Zero.all_edges_eq y 5 e.trees (high_regular y hy) (by linarith) ne
  rw [D7.Zero.allEdges,D7.Zero.allEdges,isolate_arm e,←e.heads,opposite_arm _ _ e.first a,
    opposite_arm _ _ e.third b,cs,du] at he
  have tot := e.trees.tips
  simp only [Trunk.terminals,State.tip_split,e.first,e.second,e.third,e.fourth,a,b,
    e.same,Multiset.map_zero,Multiset.sum_zero,add_zero,e.tips,e.tips',
    Multiset.sum_singleton,add_left_inj] at tot
  have hsum := congrArg (tipShares (5:ℚ)) tot
  have plus (x y : Row) : tipShares (5:ℚ) (x+y)=tipShares 5 x+tipShares 5 y := by simp [tipShares]
  rw [plus,plus] at hsum
  apply mul_left_cancel₀ (sub_ne_zero.mpr (distinct_heads e y hy))
  linear_combination he - typeShare y 5 (centreType u)*hsum

theorem opposite_excluded (e : OppositeTips s t u v) : False := by
  obtain ⟨c,a⟩ := Multiset.card_eq_one.mp
    (show (zeroRows s).card=1 by rw [←Trunk.zero_widths,e.star,Multiset.card_singleton])
  obtain ⟨d,b⟩ := Multiset.card_eq_one.mp
    (show (zeroRows u).card=1 by rw [←Trunk.zero_widths,e.otherStar,Multiset.card_singleton])
  have h : typeShare (2:ℚ) 5 (centreType t)=typeShare 3 5 (centreType t) :=
    (opposite_relation e a b 2 (by norm_num) (by norm_num)).trans
      (opposite_relation e a b 3 (by norm_num) (by norm_num)).symm
  have hp := Trunk.centre_positive e.trees.right
  change 0<degree t at hp
  have pos : 0<degree t+leaves t := by omega
  have k := share_injective (high_regular 2 (by norm_num) _ _ pos)
    (high_regular 3 (by norm_num) _ _ pos) h
  exact (pow_lt_pow_left₀ (by norm_num : (2:ℚ)<3) (by norm_num) hp.ne').ne
    (mul_right_cancel₀ (by positivity) k)

theorem star_data (e : Single.One s t u v) (h : zeroRows s≠0) : StarData s t u v :=
  (star_alternatives e h).resolve_right opposite_excluded

end D7.RowRec
