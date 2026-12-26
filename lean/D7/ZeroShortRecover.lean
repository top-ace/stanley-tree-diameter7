import D7.ZeroShortBase

/-!
# Full recovery for a short unmarked side with a longer opposite side

The comparison uses the aggregate over all zero vertices, retaining the
unmarked centre in its size class. A possible transfer then has only one
free scalar. The pole-free coefficient test forces that scalar to vanish.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {c d : Row} {K : Type} [Field K] (z : K)

lemma short_difference (a : ShortData s t u v c d) (f : ℕ → K) :
    rowWeight z f s - rowWeight z f u =
      - f c.card * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := congrArg (labelSum z) a.sum
  rw [label_sum_add,label_sum_add] at e
  rw [weight_single z a.left,weight_single z a.right,←a.equal]
  linear_combination f c.card * e

lemma opposite_difference (m : Pure.Aligned s t u v) (a : ShortData s t u v c d) (f : ℕ → K) :
    rowWeight z f t - rowWeight z f v =
      (f c.card - f (degree s)) * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := pure_aggregate z m f
  rw [a.long] at e
  linear_combination e - short_difference z a f

lemma child_weight_eq (y g : K) (e : Aligned s t u v) : childW y g s t = childW y g u v := by
  obtain ⟨k,l,_⟩ := weights_align y g e
  funext i
  rw [childW,childW,k,l]

lemma pure_reverse (m : Pure.Aligned s t u v) : Aligned t s v u := Pure.to_zero (Pure.reverse m)

lemma transfer_term (y g : K) (m : Pure.Aligned s t u v) (a : ShortData s t u v c d) :
    incidenceSum y z g s t - incidenceSum y z g u v =
      exchangeTerm y g s t c.card * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := Pure.to_zero m
  obtain ⟨_,l,r⟩ := weights_align y g e
  rw [incidenceSum,incidenceSum,←l,←r,← child_weight_eq y g e,
    ← child_weight_eq y g (pure_reverse m),pure_centre z y m.a.2,pure_centre z y m.b.2,
    pure_centre z y m.c.2,pure_centre z y m.d.2,a.long,exchangeTerm]
  linear_combination short_difference z a (childW y g s t) +
    opposite_difference z m a (childW y g t s)

lemma labelZ_injective : Function.Injective (labelSum labelZ) := by
  intro c d h
  rw [label_lift,label_lift] at h
  exact label_injective (Polynomial.C_injective (embedY_inj _ h))

theorem recover_short_centre (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : direct s = direct u ∧ zeroRows s = zeroRows u := by
  obtain ⟨c,d,a⟩ := short_data m hs ht
  have k := transfer_term labelZ formalY formalA m a
  have i := first_variation formalY labelZ formalA m.toMatch (Pure.to_zero m) (varY_ne _)
    (varY_ne_one _) (tilt_condition formalZ_ne) (formal_shares formalZ)
  rw [i,sub_self] at k
  have ne := exchange_nonzero t (short_sizes a.left rfl) (centre_positive m.toMatch.left)
  have e := labelZ_injective (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left ne))
  have sum := a.sum
  rw [e] at sum
  exact ⟨e,by rw [a.left,a.right,add_left_cancel sum]⟩

lemma recover_long_rows (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : zeroRows t = zeroRows v := by
  obtain ⟨a,b⟩ := recover_short_centre m hs ht
  have e := opposite_direct m hs ht
  have headS : State.centralRow s = State.centralRow u := by
    rw [State.centralRow,State.centralRow,Pure.side_count m.a m.c m.leftW,a]
  have headT : State.centralRow t = State.centralRow v := by
    rw [State.centralRow,State.centralRow,Pure.side_count m.b m.d m.rightW,e]
  have hn := State.monic_rows m.toMatch
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,headS,headT,Pure.joint,Pure.joint,
    b] at hn
  simp only [Multiset.map_add] at hn
  apply Circle.recover_one m.rightW (by omega : 0 < (zeroRows t).card)
    (widths_positive t) (opposite_G m hs) _ (add_left_cancel (add_left_cancel hn))
  intro p
  have h := Pure.all_totals m p
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,headS,headT,Pure.joint,Pure.joint,b] at h
  simp only [RowRec.group_add,Multiset.sum_add] at h
  exact add_left_cancel (add_left_cancel h)

theorem short_long (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : allChildren s t = allChildren u v := by
  apply Pure.apply_joint m
  rw [Pure.joint,Pure.joint,(recover_short_centre m hs ht).2,recover_long_rows m hs ht]

end D7.Zero
