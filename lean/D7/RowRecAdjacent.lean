import D7.RowRecAdjacentSum

/-!
# Adjacent widths in the remaining monic and proportional records

After common records are removed at the larger width, every surviving
record must come from the smaller width on the other side. Its purity
and the already separated sum determine the whole group.
-/

noncomputable section
namespace D7.RowRec
open Quiet (Records)

variable {a b p : ℕ} {A B : Side}

lemma adjacent_residual (e : Records a b A B) (f : AdjacentSizes p A)
    (g : AdjacentSizes p B) (hp : 0<p) :
    pureRatios (atWidth a b (p+1) A-atWidth a b (p+1) B) := by
  intro r hr
  have h := congrArg (Multiset.count r) (adjacent_union e f g)
  rw [Multiset.count_add,Multiset.count_add] at h
  have l := Multiset.count_pos.mpr hr
  rw [Multiset.count_sub] at l
  obtain ⟨d,hd,hd'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0<(atWidth a b (p+1) A).count r by omega))
  obtain ⟨c,hc,hc'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0<(atWidth a b p B).count r by omega))
  rw [←hd']
  exact adjacent_collapsed (group_size B p c hc) (group_size A (p+1) d hd) hp (hc'.trans hd'.symm)

lemma pure_residual_eq {M N : Multiset Poly} (h : pureRatios (M-N))
    (g : pureRatios (N-M)) (e : M.sum=N.sum) : M=N := by
  have l := congrArg Multiset.sum (Multiset.sub_add_inter M N)
  have r := congrArg Multiset.sum (Multiset.sub_add_inter N M)
  rw [Multiset.sum_add,e] at l
  rw [Multiset.sum_add,Multiset.inter_comm] at r
  have k := pure_inj h g (add_right_cancel (l.trans r.symm))
  rw [←Multiset.sub_add_inter M N,k,Multiset.inter_comm,Multiset.sub_add_inter]

lemma adjacent_group (e : Records a b A B) (hp : 2≤p)
    (h : atWidth a b p A=atWidth a b p B) : group A p=group B p := by
  apply merger e.lo e.lt hp _ (Inc.group_monic e.monic p)
  · apply Multiset.map_injective curve_injective
    rw [Quiet.merged_polys a b (by omega : 0<p) (group_size A p),
      Quiet.merged_polys a b (by omega : 0<p) (group_size B p),←atWidth,←atWidth,h]
  exact fun c hc => (Multiset.mem_add.mp hc).elim (group_size A p c) (group_size B p c)

theorem adjacent {a b p : ℕ} {A B : D7.Quiet.Rows} (e : D7.Quiet.Records a b A B)
    (size : ∀ c ∈ A+B, c.card=p ∨ c.card=p+1) : A=B := by
  by_cases hp : 0<p
  · have f : AdjacentSizes p A := fun c hc => size c (Multiset.mem_add.mpr (.inl hc))
    have g : AdjacentSizes p B := fun c hc => size c (Multiset.mem_add.mpr (.inr hc))
    have r := pure_residual_eq (adjacent_residual e f g hp)
      (adjacent_residual e.flip g f hp) (adjacent_total e f g hp)
    have high := adjacent_group e (by omega : 2≤p+1) r
    rw [←f.split,←g.split,high]
    congr 1
    by_cases h : 2≤p
    · have t := adjacent_union e f g
      rw [r] at t
      exact adjacent_group e h (add_right_cancel t)
    have k := e.total
    rw [←f.split,←g.split,Multiset.sum_add,Multiset.sum_add,high] at k
    have m : p=1 := by omega
    have w (W : Side) := Quiet.singleton_rows (A:=group W p)
      (fun c hc => (group_size W p c hc).trans m)
    rw [←w A,←w B,add_right_cancel k]
  apply e.uniform (p:=1)
  intro c hc
  have := size c hc
  have := (e.valid c hc).1
  omega

end D7.RowRec
