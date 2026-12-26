import D7.SingleIsolateWeight

/-! # Recovery when the lit centre has a zero child -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

abbrev fx := varY JointField
abbrev fy := constY formalY
abbrev fz := constY labelZ
abbrev fa := constY formalA

lemma fy_ne : fy≠0 := (at_literal 0 formalY).nonzero (varY_ne _)
lemma fz_ne : fz≠0 := (at_literal 0 labelZ).nonzero ((at_literal 0 formalZ).nonzero (varY_ne _))
lemma fy_one : fy≠1 := by
  intro h
  have b := at_literal (0:JointField) formalY
  rw [←fy,h] at b
  exact varY_ne_one LabelField (b.unique (RowRec.at_one _))

lemma fg_ne : (1+fx)*fa≠0 :=
  (((RowRec.at_one (0:JointField)).add (at_var _)).mul (at_literal 0 formalA)).nonzero
    (by simp [formalA_ne])

lemma regular : TransRegular fx fy fz := trans_regular labelZ (varY_ne _)

variable {s t u v : Trunk.Side}

lemma Located.solo_row (e : Located s t u v) (j : band t=0) (k : (zeroRows t).card=1) :
    direct t=direct v := by
  have h := e.isolate_zero fx fy fz fa regular j k formal_condition
  have r : RegularShares formalY formalA := formal_shares formalZ
  have c := (coefficient_start (z:=labelZ) (varY_ne _) r e.bare t).nonzero (lower_ne e.trees.left)
  have q := (mul_eq_zero.mp h).resolve_left c
  have w : markerWeight fy fz t≠0 := mul_ne_zero (pow_ne_zero _ fy_ne) (pow_ne_zero _ fz_ne)
  have m := mass_gap fx fy fz fa regular fy_one fg_ne k
  exact direct_injective (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left
    (mul_ne_zero (mul_ne_zero (varY_ne _) w) m)))

theorem with_zero_child (o : One s t u v) (p : Prepared s t u v) (h : zeroRows t≠0) :
    allChildren s t=allChildren u v := by
  have e : Located s t u v := ⟨o,p,p.head h⟩
  by_cases b : 2≤(children t).card
  · exact e.wide_recover b
  have n := band_card t
  have a := Multiset.card_pos.mpr h
  have j : band t=0 := Multiset.card_eq_zero.mp (by omega)
  exact Placed.recover ⟨e,e.solo_row j (by omega)⟩

end D7.Single
