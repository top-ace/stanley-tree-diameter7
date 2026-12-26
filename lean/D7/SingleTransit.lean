import D7.SingleLayout

/-! # Direct leaves of a positive centre in the transverse comparison -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma transit_leaf (s : Trunk.Side) (i : Fin 3) :
    transit x y z a (0 ::ₘ s) i=State.tip (pin z) i*transit x y z a s i := by
  rw [transit,State.upper_cons]
  rfl

lemma full_transit (reg : TransRegular x y z) (s : Trunk.Side) (i : Fin 3) :
    transit x y z a s i=State.tip (pin z) i ^ leaves s *
      (terminalAxis x z (brightLabels s) * axis x y z a i s * increment (slant x y z i s)) := by
  induction eq : leaves s generalizing s with
  | zero => rw [pow_zero,one_mul,transit_formula x y z a reg eq]
  | succ n ih =>
    have hm : 0∈s := Multiset.count_pos.mp (show 0<leaves s by omega)
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hm
    have he : leaves s=n := by simpa [leaves] using eq
    rw [transit_leaf,ih s he,pow_succ']
    simp [brightLabels,axis,neighbours,zeroRows,children,Trunk.nil_row,slant,
      Deck.bright,label,mul_assoc]

lemma third_vanish (h : leaves t≠0) : transit x y z a t 2=0 := State.no_third _ _ _ _ _ h

lemma ordinary_at (hy : y≠0) (r : RegularShares y a) (s : Trunk.Side) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s 0).fst (plain y a s) := by
  induction eq : leaves s generalizing s with
  | zero =>
    have h := transit_at y z a hy eq 0
    rw [off_side y z a r,TrivSqZeroExt.fst_mul,pin_fst,increment_fst,mul_one] at h
    exact h
  | succ n ih =>
    have hm : 0∈s := Multiset.count_pos.mp (show 0<leaves s by omega)
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hm
    have he : leaves s=n := by simpa [leaves] using eq
    rw [transit_leaf,show State.tip (pin (constY z)) 0=1 from rfl,one_mul]
    simpa [plain,widths,zeroRows,children,Trunk.nil_row] using ih s he

lemma Prepared.labels (p : Prepared s t u v) (o : One s t u v) :
    brightLabels s + (direct t + brightLabels t) =
    brightLabels u + (direct v + brightLabels v) := by
  have e := o.trees.tips
  rw [terminals,terminals,terminals,terminals,bright_all,bright_all,bright_all,bright_all,
    p.tips,p.dark,p.other] at e
  have cancel (c d f : Trunk.Row) (e : c+f=d+f) : c=d := add_right_cancel e
  refine cancel _ _ (direct u + ((zeroRows u).sum+(zeroRows v).sum)) ?_
  convert e using 1 <;> ac_rfl

lemma Placed.labels_eq (p : Placed s t u v) :
    brightLabels s + brightLabels t = brightLabels u + brightLabels v := by
  have h := p.labels p.toOne
  rw [add_left_comm,add_left_comm (brightLabels u),p.last] at h
  exact add_left_cancel h

end D7.Single
