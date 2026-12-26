import D7.ZeroPathDerivative

/-!
# Recovering the two end rows in aggregate

All four terminal sums are read as polynomials in Z. Equality of their
totals in each weight class is used twice: for the exact incidence
calculation and after extracting the largest coefficient of the path
equation over ℚ(Z).
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure PurePath (s t u v : Trunk.Side) (l r L R : Row) : Prop extends Pure.Aligned s t u v where
  lrow : zeroRows s = {l}
  rrow : zeroRows t = {r}
  Lrow : zeroRows u = {L}
  Rrow : zeroRows v = {R}
  left_size : l.card = L.card
  right_size : r.card = R.card

variable {s t u v : Trunk.Side} {l r L D : Row}

lemma pure_path (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : (zeroRows t).card = 1) : ∃ l r L D, PurePath s t u v l r L D := by
  obtain ⟨l,a⟩ := Multiset.card_eq_one.mp hs
  obtain ⟨r,b⟩ := Multiset.card_eq_one.mp ht
  obtain ⟨L,c⟩ := Multiset.card_eq_one.mp ((same_row_count m).1.symm.trans hs)
  obtain ⟨D,d⟩ := Multiset.card_eq_one.mp ((same_row_count m).2.symm.trans ht)
  have hl := m.leftW
  have hr := m.rightW
  rw [short_sizes a rfl,short_sizes c rfl,Multiset.singleton_inj] at hl
  rw [short_sizes b rfl,short_sizes d rfl,Multiset.singleton_inj] at hr
  exact ⟨l,r,L,D,m,a,b,c,d,hl,hr⟩

def drift {K : Type} [Field K] (z : K) (a b : Row) := labelSum z a - labelSum z b

lemma path_aggregate {K : Type} [Field K] (z : K) (m : PurePath s t u v l r L D)
    (f : ℕ → K) :
    f l.card * drift z l L + f (degree s) * drift z (direct s) (direct u) +
      f (degree t) * drift z (direct t) (direct v) + f r.card * drift z r D = 0 := by
  have e := pure_aggregate z m.toAligned f
  rw [weight_single z m.lrow,weight_single z m.rrow,weight_single z m.Lrow,
      weight_single z m.Rrow,← m.left_size,← m.right_size] at e
  unfold drift
  linear_combination e

lemma path_incidence {K : Type} [Field K] (y z a : K) (hy : y ≠ 0) (hy' : y ≠ 1)
    (reg : RegularShares y a) (relation : y+a=z*(1+a)) (m : PurePath s t u v l r L D) :
    endTerm a (y^l.card) (y^degree s) (y^degree t) (y^r.card)*drift z l L +
      hubTerm a (y^l.card) (y^degree s) (y^degree t) (y^r.card)*drift z (direct s) (direct u) +
      hubTerm a (y^r.card) (y^degree t) (y^degree s) (y^l.card)*drift z (direct t) (direct v) +
      endTerm a (y^r.card) (y^degree t) (y^degree s) (y^l.card)*drift z r D = 0 := by
  have e := Pure.to_zero m.toAligned
  have h := first_variation y z a m.toMatch e hy hy' relation reg
  have sl := short_sizes m.lrow rfl
  have sr := short_sizes m.rrow rfl
  obtain ⟨_,b,c⟩ := weights_align y a e
  rw [incidenceSum,incidenceSum,←b,←c,← child_weight_eq y a e,
    ← child_weight_eq y a (pure_reverse m.toAligned),
    pure_centre z y m.a.2,pure_centre z y m.b.2,pure_centre z y m.c.2,pure_centre z y m.d.2,
    weight_single z m.lrow,weight_single z m.rrow,weight_single z m.Lrow,weight_single z m.Rrow,
    ← m.left_size,← m.right_size,hub_entry y a sl sr,hub_entry y a sr sl,
    end_entry y a reg sl sr,end_entry y a reg sr sl] at h
  unfold drift
  linear_combination h

lemma drift_lift (a b : Row) : drift labelZ a b = constY (drift formalZ a b) := by
  rw [drift,drift,label_lift,label_lift]
  simp [constY]

lemma path_balance (m : PurePath s t u v l r L D) :
    pathEquation l.card (degree s) (degree t) r.card
      (drift formalZ l L) (drift formalZ (direct s) (direct u))
      (drift formalZ (direct t) (direct v)) (drift formalZ r D) = 0 := by
  have h := path_incidence formalY labelZ formalA (varY_ne _) (varY_ne_one _)
    (formal_shares formalZ) (tilt_condition formalZ_ne) m
  have e := reduce_weights formalA formalY _ _ _ _ (path_aggregate labelZ m) h
  simp only [drift_lift] at e
  exact polynomial_path e

theorem path_totals (m : PurePath s t u v l r L D) :
    l+r=L+D ∧ direct s + direct t = direct u + direct v := by
  have hp : 0 < l.card := zero_row_positive (s:=s) (by rw [m.lrow];simp)
  have hq : 0 < r.card := zero_row_positive (s:=t) (by rw [m.rrow];simp)
  have ha : 0 < degree s := centre_positive m.toMatch.left
  have hb : 0 < degree t := centre_positive m.toMatch.right
  have h := path_aggregate formalZ m (fun _ => 1)
  simp only [one_mul] at h
  have k := endpoint_balance hp ha hb hq h (fun i => by
    simpa only [ite_mul,one_mul,zero_mul] using path_aggregate formalZ m
      (fun j => if i=j then 1 else 0)) (path_balance m)
  unfold drift at k h
  constructor
  · apply label_injective
    rw [label_sum_add,label_sum_add]
    linear_combination k
  apply label_injective
  rw [label_sum_add,label_sum_add]
  linear_combination h - k

end D7.Zero
