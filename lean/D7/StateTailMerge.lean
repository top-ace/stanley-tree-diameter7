import D7.StateTail

/-!
# Singleton zero rows and the aggregate positive row

When the bare minimum is one, all larger zero rows are already
known. The remaining projective records give the merged singleton
aggregate. The missing interval fixes the smaller of the two merged
labels, hence also the other one.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (merge curve form group)

variable {s t u v : Side} {a b : ℕ} {c d : Row} {A B : Multiset Row}

lemma merge_add (a b : ℕ) (c d : Row) :
    merge a b (c+d)=merge a b c+merge a b d := Multiset.map_add _ _ _

lemma merge_fold (a b : ℕ) (A : Multiset Row) :
    merge a b A.sum=(A.map (merge a b)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [merge]
  | cons c A ih => rw [Multiset.sum_cons,merge_add,ih,Multiset.map_cons,Multiset.sum_cons]

lemma erase_merge (g : merge a b c = merge a b d) (eq : c.count a=d.count a) : c=d := by
  by_cases e : a=b
  · subst b
    have h (c : Row) : merge a a c=c := by
      unfold merge
      apply (Multiset.map_congr rfl _).trans (Multiset.map_id' _)
      intro i _
      split <;> simp_all
    rw [h,h] at g
    exact g
  have k (c : Row) : merge a b c + Multiset.replicate (c.count b) b =
      c+Multiset.replicate (c.count b) a := by
    induction c using Multiset.induction_on with
    | empty => simp [merge]
    | cons i c ih =>
      rw [merge,Multiset.map_cons,←merge,Multiset.count_cons]
      by_cases j : i=b
      · subst i
        simp only [ite_true,Multiset.replicate_succ,←Multiset.singleton_add]
        calc
          _ = ({a}+{b}) + (merge a b c + Multiset.replicate (c.count b) b) := by ac_rfl
          _ = _ := by rw [ih]; ac_rfl
      simp [j,Ne.symm j,ih]
  have i := congrArg (Multiset.count a) (k c)
  have j := congrArg (Multiset.count a) (k d)
  simp only [Multiset.count_add,Multiset.count_replicate,ite_eq_right (Ne.symm e),ite_true,
    add_zero,g,eq] at i j
  have z := k c
  rw [g,show c.count b=d.count b by omega,k d] at z
  exact add_right_cancel z.symm

lemma merge_singletons (h : A.map (collapsed a b) = B.map (collapsed a b))
    (e : ∀ c ∈ (A-B)+(B-A), c.card=1) :
    merge a b A.sum=merge a b B.sum := by
  have x := Quiet.merged_polys a b (by decide : 0<1)
    (A:=A-B) (fun c hc => e c (Multiset.mem_add.mpr (.inl hc)))
  have y := Quiet.merged_polys a b (by decide : 0<1)
    (A:=B-A) (fun c hc => e c (Multiset.mem_add.mpr (.inr hc)))
  rw [RowRec.cancel_records h,←y] at x
  have z := Multiset.map_injective RowRec.curve_injective x
  rw [merge_fold,merge_fold]
  conv => lhs; rw [←Multiset.sub_add_inter A B]
  conv => rhs; rw [←Multiset.sub_add_inter B A]
  rw [Multiset.map_add,Multiset.map_add,z,Multiset.inter_comm]

lemma Singular.projected (m : Singular s t u v) (h : direct t=direct v)
    (a : ℕ) (b : ℕ) (e : Trunk.leaves s=a ∨ Trunk.leaves s=b)
    (f : Trunk.leaves t=a ∨ Trunk.leaves t=b)
    (k : ∀ q : ℕ, 1<q → group (zeroRows s+zeroRows t) q=group (zeroRows u+zeroRows v) q) :
    merge a b (unpadded t).sum = merge a b (unpadded v).sum := by
  have g := m.pair_labels
  have ratios := collapsed_rows m.compare m.lit a b e f
    (g.1.elim (fun j => j.symm ▸ e) (fun j => j.symm ▸ f))
    (g.2.elim (fun j => j.symm ▸ e) (fun j => j.symm ▸ f))
  have z := merge_singletons ratios (by
    intro c hc
    have d := residual_valid (A:=zeroRows s+zeroRows t) (B:=zeroRows u+zeroRows v)
      (fun c i => (Multiset.mem_add.mp i).elim (valid_joint _ _ c) (valid_joint _ _ c)) c hc
    have i : ¬ 1<c.card := fun i => Quiet.remain_size hc (k _ i)
    exact le_antisymm (le_of_not_gt i) d.1)
  have j := m.terminal_sum
  rw [←Multiset.sum_add,←Multiset.sum_add,h] at j
  have y := congrArg (merge a b) j
  simp only [merge_add,z,add_right_inj,add_left_inj] at y
  exact y

theorem Singular.smallest_one (m : Singular s t u v) (k : positive t ≠ 0)
    (h : ¬State.above 2 s) : (unpadded t).sum=(unpadded v).sum := by
  have d := m.active_direct k
  have i (q : ℕ) (hq : 1<q) := m.larger k (zero_lt_one.trans hq)
    (fun g => h fun c hc => hq.trans_le (g c hc))
  have e := m.lowest d
  rcases le_total (Trunk.leaves s) (Trunk.leaves t) with l|l
  · rw [min_eq_left l] at e
    exact erase_merge (m.projected d _ _ (.inl rfl) (.inr rfl) i) e
  rw [min_eq_right l] at e
  exact erase_merge (m.projected d _ _ (.inr rfl) (.inl rfl) i) e

end D7.State
