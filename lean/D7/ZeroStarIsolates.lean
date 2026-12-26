import D7.ZeroStarPole

/-!
# Square sums of the isolates from the actual comparison

The star weight does not vanish at the isolate pole, even in the
presence of a spoke of the same width. The lower terms of the square
are already determined by the grouped labels.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec
open D7.Trunk (zeroRows widths positive)
open D7.State (effective)

variable {s t u v : Trunk.Side} {p : ℕ}

lemma Spoked.pole_sum (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (hp : 0<p) :
    ((zeroRows t).map (slotSquare p)).sum=((zeroRows v).map (slotSquare p)).sum := by
  let r := slotRoot formalZ p
  have hy : AtValue r labelZ formalZ := at_literal r _
  have hz : AtValue r formalY r := at_var r
  have ha := off_root hp
  have hw := (hy.plain_at ha s).add (ha.mul (hy.chosen_at s))
  have h := (slot_square_rows hp t).sub (slot_square_rows hp v)
  rw [←mul_sub] at h
  have q := (at_three_star hy hz ha s).last.sub (at_three_star hy hz ha u).last
  have hn : AtValue r (2:JointField) 2 := by simpa [one_add_one_eq_two] using (at_one r).add (at_one r)
  have k := (hw.mul h).add (((slotDen_zero hp).pow 2).mul (hn.mul q))
  rw [mul_left_comm _ (slotDen p^2),←mul_add,←starWeight,
    e.second_balance labelZ formalY _ hs ht slot_regular (tilt_rule formalZ),mul_zero,
    zero_pow (by decide : 2≠0),zero_mul,add_zero] at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp (k.unique (at_zero r))).resolve_left
    (e.toStarData.star_root p))

lemma slot_square_sum (p : ℕ) (A : RowRec.Side) :
    (A.map (slotSquare p)).sum =
      (profile A).count p • (-((formalZ^p-1)^2)) +
      (-2*(formalZ^p-1)*(1-formalZ⁻¹))*labelSum (slotRoot formalZ p) (group A p).sum +
      (-((1-formalZ⁻¹)^2))*squareTotal (slotRoot formalZ p) A p := by
  let l := formalZ^p-1
  let k := 1-formalZ⁻¹
  let z := slotRoot formalZ p
  have e : (A.map (slotSquare p)).sum = ((group A p).map fun c =>
      -(l^2) + (-2*l*k)*labelSum z c + 0*labelSum (z^2) c + (-(k^2))*labelSum z c^2).sum := by
    induction A using Multiset.induction_on with
    | empty => simp [group]
    | cons c A ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,slotSquare]
      by_cases h : p=c.card
      · simp only [h,ite_true,group,Multiset.filter_cons,Multiset.singleton_add,
          Multiset.map_cons,Multiset.sum_cons]
        unfold l k z
        rw [←h]
        ring
      simp [group,h]
  rw [e,row_series_total,zero_mul,add_zero]

lemma Spoked.square_at (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (hp : 0<p) :
    squareTotal (slotRoot formalZ p) (zeroRows t) p =
      squareTotal (slotRoot formalZ p) (zeroRows v) p := by
  have h := e.pole_sum hs ht hp
  have k : 1-formalZ⁻¹≠0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp formalZ_ne))
  have eq : profile (zeroRows t)=profile (zeroRows v) := e.isolates
  have he : (group (zeroRows t) p).sum=(group (zeroRows v) p).sum := e.away p
  rw [slot_square_sum,slot_square_sum,eq,he] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ k)) (add_left_cancel h)

lemma square_rows_at (r : ℚ) (A : RowRec.Side) (p : ℕ) :
    eval r (squareRows A p)=squareTotal r A p := by
  change evalRingHom r (squareRows A p)=_
  rw [squareRows,map_multiset_sum,Multiset.map_map,squareTotal]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  change eval r (form curve c ^ 2)=_
  rw [eval_pow,curve_at]
  rfl

lemma square_slot_inj {A B : RowRec.Side} (hp : 0<p)
    (h : squareTotal (slotRoot formalZ p) A p=squareTotal (slotRoot formalZ p) B p) :
    squareRows A p=squareRows B p := by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨y,hy⟩ := exists_gt (max 1 x)
  have u := (le_max_left _ _).trans_lt hy
  refine ⟨slotRoot y p,?_,((le_max_right _ _).trans_lt hy).trans (slotRoot_gt hp u)⟩
  have a (L : RowRec.Side) : AtValue y (squareTotal (slotRoot formalZ p) L p)
      (squareTotal (slotRoot y p) L p) := by
    apply at_sum
    intro c _
    apply AtValue.pow
    exact at_sum _ _ _ fun i _ => (slotRoot_at hp u).pow i
  change eval _ _=eval _ _
  rw [square_rows_at,square_rows_at]
  exact (a A).unique (h.symm ▸ a B)

theorem Spoked.squares (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (p : ℕ) : squareRows (zeroRows t) p=squareRows (zeroRows v) p := by
  by_cases hp : 0<p
  · exact square_slot_inj hp (e.square_at hs ht hp)
  have empty (s : Trunk.Side) : group (zeroRows s) p=0 := by
    apply Multiset.card_eq_zero.mp
    rw [group_card]
    exact Multiset.count_eq_zero.mpr (fun k => hp (Trunk.widths_positive s p k))
  rw [squareRows,squareRows,empty,empty]

end D7.Zero
