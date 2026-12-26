import D7.StateArcDouble

/-!
# A second identity for an exchanged ratio

The first parameter supplies the linear factors at an unselected
centre. The second supplies them at a selected centre. The opposite
side has no factor from the ratio and contributes just its normalized
centre difference.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (x y : Arc K) (c : Row) (z : K)

def crossTotal (s t : Side) :=
  scaledCore (n:=2) x.x y.x (crossY x y c z) arcZ (crossG x y c z) s t

variable {x y c} {s t u w : Side} {p : Tag}

lemma cross_common (x y : Arc K) (m : Window s t u w) :
    crossCommon x y s * crossCommon x y t = crossCommon x y u * crossCommon x y w := by
  have f := congrArg (fun l => (l.map x.A).prod) m.lists.1
  have k := congrArg (fun l => (l.map (crossWeight x y)).prod) m.lists.2
  have a := congrArg (fun l => (l.map (crossShadow x y)).prod)
    (regular_zero_rows m.compare m.lit m.es m.et)
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,
    Multiset.prod_add,Multiset.prod_singleton] at f k a
  unfold crossCommon
  rw [mul_mul_mul_comm (crossScale x y s),mul_mul_mul_comm (crossScale x y u),f]
  unfold crossScale
  rw [mul_mul_mul_comm ((unpadded s).map (crossWeight x y)).prod,
    mul_mul_mul_comm ((unpadded u).map (crossWeight x y)).prod,k,a]

lemma Cross.nonzero (k : Cross x y c) (h : x.whole s ∨ Avoids c s) :
    crossCommon x y s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (x.A_nonzero k.first.away _)
  · apply Multiset.prod_ne_zero
    intro e
    obtain ⟨d,hd,i⟩ := Multiset.mem_map.mp e
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hd
    unfold crossWeight at i
    split at i
    · exact x.A_nonzero k.first.away _ i
    next he => exact k.shift_ne (h.resolve_left (fun a => he (a _ hj))) hj i
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨d,_,g⟩ := Multiset.mem_map.mp e
  exact mul_ne_zero (sub_ne_zero.mpr k.transverse) (pow_ne_zero _ (sub_ne_zero.mpr k.dist)) g

lemma cross_full (y : Arc K) (hx : x.whole s) :
    crossTest x y z s = x.push z s - transferCost x y s*y.push z s := by
  have e (v : Arc K) : crossLines x z v s = v.push z s :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun j hj =>
      show crossLine x z v j = _ from ite_eq_left (hx j hj))
  rw [crossTest,e,e]

lemma Cross.empty (k : Cross x y c) (a : Avoids c s) :
    crossTest x y z s = 1-transferCost x y s := by
  have e (v : Arc K) : crossLines x z v s = 1 := by
    apply Multiset.prod_eq_one
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    exact ite_eq_right (a.no_hit k.first k.left hj)
  rw [crossTest,e,e,mul_one]

variable [CharZero K]

lemma Cross.join (k : Cross x y c) (h : bothLit s t) (a : Follows x y s) (b : Follows x y t) :
    Starts (x.height s+x.height t)
      (bridge x y * (crossCommon x y s * crossCommon x y t) *
        (crossTest x y z s * crossTest x y z t)) (crossTotal x y c z s t) := by
  rw [crossTotal,positive_centres _ _ _ _ _ h.1 h.2,twoJoin]
  have g := k.side z x k.first 1 a
  have he : eval 0 (crossY x y c z ^ effective s * arcZ^Trunk.leaves s) =
      bridge x y ^ effective s := by simp [arcZ,(cross_y_slot x y c z).eval]
  have j := ((k.side z y k.other (crossY x y c z) a).scale he).scale x.x_slot.eval
  have eq := (g.add j).eq (k.lead z a x.x x.x_slot.eval)
  have w := ((g.mul (k.lead z b x.x x.x_slot.eval)).add
    (j.mul (k.lead z b y.x y.x_slot.eval))).scale (cross_y_slot x y c z).eval
  rw [←add_mul,eq] at w
  unfold leftState rightState at w ⊢
  convert w using 1
  ring

lemma Split.follow (m : Split p s t u w) (k : Cross x y p.2) :
    Follows x y s ∧ Follows x y t :=
  ⟨fun i hi _ => m.whole k.other k.right i hi,
    fun _ hi h => (m.away.no_hit k.first k.left hi h).elim⟩

lemma Split.cross (m : Split p s t u w) (k : Cross x y p.2) :
    (x.push z s-transferCost x y s*y.push z s)*(1-transferCost x y t) =
    (x.push z u-transferCost x y u*y.push z u)*(1-transferCost x y w) := by
  obtain ⟨a,b⟩ := m.follow k
  obtain ⟨i,j⟩ := m.inverse.follow k
  have g := k.join z m.win.lit a b
  have d := regular_zero_rows m.win.compare m.win.lit m.win.es m.win.et
  have e := (x.common_pair m.win.lists.1 m.win.lists.2 d).1
  rw [e,cross_common _ _ m.win] at g
  have l := g.of_eq (k.join z m.win.inverse.lit i j)
    (m.win.compare.core _ _ _ _ _ (cross_rule _ _ _ _))
  have f := mul_left_cancel₀ (mul_ne_zero k.shift (mul_ne_zero
    (k.nonzero (.inl (m.inverse.whole k.first k.left))) (k.nonzero (.inr m.away')))) l
  rw [cross_full z y (m.whole k.first k.left),
    cross_full z y (m.inverse.whole k.first k.left),
    k.empty z m.away,k.empty z m.away'] at f
  exact f

end D7.State
