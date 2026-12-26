import D7.StateArcSeparate

/-!
# Constancy at independent parameters

The transfer equation and the two separate moving-root equations
force the corrected factor to have identical values at independent
parameters. Its variation from z = 0 to z = 1 is therefore constant.
The next coefficient is the sum of all positive row sizes on the
side, so the side can have only one positive child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L} {c : Row}
  {p : Tag} {s t u w : Side}

lemma force_constant {a b u v u' v' g h : K} (ab : a ≠ b)
    (ea : u-a*g=u'-b*h) (eb : v-g=v'-h)
    (e : (u-a*v)*(1-b)=(u'-b*v')*(1-a)) : u-a*g=v-g := by
  apply sub_eq_zero.mp
  apply (mul_left_cancel₀ (sub_ne_zero.mpr ab))
  rw [mul_zero]
  linear_combination e - (1-a)*ea + (1-a)*b*eb

lemma Cross.constant [CharZero K] {y : Arc K} (k : Cross x y p.2)
    (m : Split p s t u w) (e : transferCost x y s ≠ transferCost x y u) (z : K) :
    x.push z s-x.cost s = y.push z s-y.cost s := by
  have eg (v : Side) : transferCost x y v * y.cost v = x.cost v :=
    div_mul_cancel₀ _ (k.cost_right _)
  have a := m.raw k.first k.left z
  rw [←eg s,←eg u] at a
  have h := m.cross z k
  have i : transferCost x y t = transferCost x y u := by
    rw [transferCost,transferCost,m.exchange.2.cost x,m.exchange.2.cost y]
  have j : transferCost x y w = transferCost x y s := by
    rw [transferCost,transferCost,m.exchange.1.cost x,m.exchange.1.cost y]
  rw [i,j] at h
  rw [←eg s]
  exact force_constant e a (m.raw k.other k.right z) h

def combo (s : Side) := (positive s).map fun j => j.2.card + j.1

lemma push_one (x : Arc K) (s : Side) : x.push 1 s = x.A (combo s) := by
  simp [Arc.push,Arc.A,combo,Multiset.map_map,sub_add_eq_sub_sub]

lemma combo_larger (h : positive s ≠ 0) : (leafColumn s).sum < (combo s).sum := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero h
  have k : 0 < ((positive s).map fun j => j.2.card).sum :=
    (positive_size hp).trans_le (Multiset.le_sum_of_mem
      (show p.2.card ∈ (positive s).map (fun j => j.2.card) from
        Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [combo,Multiset.sum_map_add,leafColumn]
  exact Nat.lt_add_of_pos_left k

lemma axes_second (K : Type) [Field K] {c : Row} (hc : 0 < c.card) :
    (axes K c).coeff (c.card-1) = -(c.sum:K) := by
  have h := multiset_prod_X_sub_C_coeff_card_pred (c.map (Nat.cast : ℕ → K))
    (by rw [Multiset.card_map]; exact hc)
  rw [Multiset.card_map,←Nat.cast_multiset_sum] at h
  exact h

lemma combo_constant [CharZero K] (h : positive s ≠ 0) (a : K)
    (e : axes K (leafColumn s)-axes K (combo s) = C a) :
    (positive s).card = 1 := by
  have g := Multiset.card_pos.mpr h
  by_contra ne
  have hl : (leafColumn s).card = (positive s).card := Multiset.card_map _ _
  have hc : (combo s).card = (positive s).card := Multiset.card_map _ _
  have l := axes_second K (hl.symm ▸ g : 0 < (leafColumn s).card)
  have k := axes_second K (hc.symm ▸ g : 0 < (combo s).card)
  rw [hl] at l
  rw [hc] at k
  have t := congrArg (fun p : K[X] => p.coeff ((positive s).card-1)) e
  rw [coeff_sub,l,k,coeff_C,ite_eq_right (by omega)] at t
  have u := neg_injective (sub_eq_zero.mp t)
  exact (combo_larger h).ne (Nat.cast_injective (R:=K) u)

variable (f : Fresh K y)

lemma Fresh.constancy [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) (z : K) :
    f.up (x.push z s-x.cost s) = y.push (f.up z) s-y.cost s := by
  rw [_root_.map_sub,←f.lift_cost,←f.lift_push]
  exact k.constant m (f.unequal m hx a k) _

lemma Fresh.only_one [CharZero K] [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    (positive s).card = 1 := by
  apply combo_constant m.hs (x.push 0 s-x.push 1 s)
  apply f.inj
  rw [_root_.map_sub,f.read,f.read,f.constant,←push_zero,←push_one]
  have i := f.constancy m hx a k 0
  have j := f.constancy m hx a k 1
  rw [_root_.map_sub,map_zero] at i
  rw [_root_.map_sub,map_one] at j
  rw [_root_.map_sub]
  linear_combination j-i

theorem Split.singleton (m : Split p s t u w) : (positive s).card = 1 := by
  obtain ⟨x,h,a⟩ := moving_root m.change.valid
  obtain ⟨y,⟨f⟩,b⟩ := fresh_root MovingField m.change.valid
  exact f.only_one m h a (f.cross h a b m.change.valid)

end D7.State
