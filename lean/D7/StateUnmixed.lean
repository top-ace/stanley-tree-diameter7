import D7.StateActive

/-!
# The remaining direct row with one affected centre

When the unaffected side branches its padded row is already known.
For a single positive child, use the two monic records together with
their combined list of roots. Only the centre row contains zero.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N)

structure Unmixed (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  fixed : Fixed s u
  quiet : positive s=0
  dark : zeroRows s≠0
  leftFree : zeroRows t=0
  rightFree : zeroRows w=0

variable {s t u w : Side}

lemma empty_children {s : Side} (hs : zeroRows s=0) :
    (positive s).card=(children s).card := by
  rw [zero_child_count,zero_widths,hs,Multiset.card_zero,zero_add]

lemma active_free {s : Side} (hs : Alive s) (hz : zeroRows s=0) : positive s≠0 :=
  Multiset.card_pos.mp (by rw [empty_children hz]; exact Multiset.card_pos.mpr hs)

lemma single_fixed (m : Match s t u w) (h : bothLit s t)
    (a : Matched s u) (b : positive s=0) (ds : zeroRows s ≠ 0)
    (dt : zeroRows t=0) (dw : zeroRows w=0) : Unmixed s t u w := by
  have ht := active_free m.right dt
  have hw := active_free m.right' dw
  have e : direct s = direct u := by
    by_cases hn : effective s = 0
    · rw [(bare_parts hn).1,(bare_parts (a.rate.symm.trans hn)).1]
    have hp : 0 < effective t := Nat.add_pos_right _ (Multiset.card_pos.mpr ht)
    have hu := (one_direct_pair m h (Nat.pos_of_ne_zero hn) hp b ht).resolve_right (fun k => hw k.1)
    exact (one_aligned m h (Nat.pos_of_ne_zero hn) hp b ht hu.1).1
  exact ⟨m,h,⟨a,e⟩,b,ds,dt,dw⟩

lemma Unmixed.silent (h : Unmixed s t u w) : positive u = 0 :=
  Multiset.card_eq_zero.mp (by rw [←h.fixed.count,h.quiet,Multiset.card_zero])

lemma Unmixed.child_counts (h : Unmixed s t u w) :
    (Trunk.children s).card=(Trunk.children u).card ∧
    (Trunk.children t).card=(Trunk.children w).card := by
  have e : (Trunk.children s).card=(Trunk.children u).card := by
    rw [zero_child_count,zero_child_count,zero_widths,zero_widths,h.fixed.dark,h.fixed.count]
  have k := h.compare.count
  simp only [allChildren,childData,Multiset.card_add,Multiset.card_map,e] at k
  exact ⟨e,Nat.add_left_cancel k⟩

lemma Unmixed.branching (h : Unmixed s t u w) (ht : 2 ≤ (children t).card) :
    direct t = direct w := by
  rcases branching_centres h.compare with ⟨_,a⟩|⟨b,a⟩
  · exact a.2 ht
  have hs : 2 ≤ (children s).card := ht.trans_eq (a.1.trans h.child_counts.1.symm)
  exact (a.2 ht).trans (h.fixed.directEq.symm.trans (b.2 hs))

lemma Unmixed.first_rows (h : Unmixed s t u w) : rows s=rows u := by
  rw [rows_split,rows_split,centralRow,centralRow,h.child_counts.1,h.fixed.directEq,h.fixed.dark,
    unpadded,unpadded,h.quiet,h.silent]

lemma Unmixed.second_data (h : Unmixed s t u w) :
    (rows t).map N = (rows w).map N ∧ (rows t).sum = (rows w).sum := by
  have e := monic_rows h.compare
  have a := equal_row_sum h.compare
  rw [Multiset.map_add,Multiset.map_add,h.first_rows] at e
  rw [Multiset.sum_add,Multiset.sum_add,h.first_rows] at a
  exact ⟨add_left_cancel e,add_left_cancel a⟩

lemma paired_card_match {a b c d : Row} (ha : 0 < a.card)
    (hz : 0 ∈ a) (hd : 0 ∉ d) (he : ({N a,N b} : Multiset Uni) = {N c,N d})
    (hs : a+b=c+d) : a=c := by
  have hc : 0 ∈ c := (Multiset.mem_add.mp (hs ▸ Multiset.mem_add.mpr (.inl hz) :
      (0:ℕ) ∈ c+d)).resolve_right hd
  have hm : N a ∈ ({N c,N d}:Multiset Uni) := by rw [←he]; simp
  rcases (show N a=N c ∨ N a=N d by simpa using hm) with h|h
  · exact RowRec.shared_root h hz hc
  have hp : N b=N c := by
    rw [h,show ({N c,N d}:Multiset Uni)={N d,N c} from Multiset.cons_swap _ _ 0] at he
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp he)
  have hd' := congrArg Polynomial.natDegree h
  rw [N_size,N_size] at hd'
  by_cases hn : a.card=b.card
  · have e := RowRec.two_rows ha hn hs he
    have k : a ∈ ({c,d}:Multiset Row) := by rw [←e]; simp
    exact (show a=c ∨ a=d by simpa using k).resolve_right fun e => hd (e ▸ hz)
  obtain ⟨x,hx⟩ := RowRec.N_difference h
  obtain ⟨y,hy⟩ := RowRec.N_difference hp
  have ex : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact hd (RowRec.monicRow_injective (sub_eq_zero.mp hx) ▸ hz)
  have ep := congrArg RowRec.monicRow hs
  rw [RowRec.monicRow_add,RowRec.monicRow_add] at ep
  have e : Polynomial.C x * RowRec.monicRow b = Polynomial.C (-y) * RowRec.monicRow d := by
    rw [map_neg]
    linear_combination ep - RowRec.monicRow b * hx - RowRec.monicRow d * hy
  have ey : y ≠ 0 := by
    intro r
    rw [r,neg_zero,map_zero,zero_mul] at e
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr ex) (RowRec.monicRow_monic b).ne_zero) e
  have k := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_C_mul ex,Polynomial.natDegree_C_mul (neg_ne_zero.mpr ey),
    RowRec.monicRow_degree,RowRec.monicRow_degree] at k
  exact (hn (hd'.trans k.symm)).elim

lemma Unmixed.direct (h : Unmixed s t u w) : direct t = direct w := by
  have hp := Multiset.card_pos.mpr h.compare.right
  by_cases hb : 2 ≤ (children t).card
  · exact h.branching hb
  have hc : (children t).card = 1 := by omega
  have hw := h.child_counts.2.symm.trans hc
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp hc
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp hw
  have he := h.second_data.1
  have hs := h.second_data.2
  rw [rows,rows,ha,hb] at he hs
  simp only [Multiset.map_singleton,Multiset.map_cons,Multiset.sum_cons,
    Multiset.sum_singleton] at he hs
  have hpos : 0 < (centralRow t).card := by rw [centre_card]; exact centre_positive h.compare.right
  have hz : 0 ∈ centralRow t := by simp [centralRow,hc]
  have hd : 0 ∉ row b := fun k => Nat.lt_irrefl _ (row_pos b 0 k)
  have hm := paired_card_match hpos hz hd he hs
  rw [centralRow,centralRow,hc,hw] at hm
  exact add_left_cancel hm

lemma Unmixed.rate (h : Unmixed s t u w) : effective t = effective w := by
  rw [effective,effective,h.direct,empty_children h.leftFree,empty_children h.rightFree,
    h.child_counts.2]

end D7.State

