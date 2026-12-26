import D7.StateTailMerge

/-!
# The positive terminal aggregate when the bare minimum exceeds one

At zero in the reversed variable, the centre factor is linear because
there are no singleton zero rows on the bare side. Its extra root is
the bare centre label. The count of the smaller centre label is
already fixed by the two head intervals, so the root can be removed.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u v : Side} {a : ℚ}

lemma no_single (h : above 2 s) : singleRows s=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  obtain ⟨hi,hq⟩ := Multiset.mem_filter.mp hc
  have := h c hi
  omega

lemma residue_aggregate (a : ℚ) (A : Multiset Row) :
    (A.map (residue a)).prod = residue a A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [residue]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.sum_cons]
    simp [residue]

lemma near_aggregate (a : ℚ) (t : Side) :
    eval 0 (nearProduct a 0 t) = residue a (unpadded t).sum := by
  rw [nearProduct,eval_multiset_prod,Multiset.map_map,←residue_aggregate]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  rw [Function.comp_apply,eval_sub,eval_C,reversed_zero,
    zero_pow (valid_unpadded t c hc).1.ne',sub_zero]

lemma near_clean (a : ℚ) (t : Side) (h : above 2 s) :
    eval 0 (nearTest a 0 s t) = -a*residue a (direct t)*
      residue a (Trunk.leaves s ::ₘ (unpadded t).sum) := by
  rw [nearTest,eval_mul,near_aggregate]
  have f : eval 0 (farNum a 0 s)=0 := by simp [farNum]
  have i := no_single h
  rw [eval_sub,eval_mul,eval_mul,eval_mul,f,mul_zero,zero_mul,sub_zero,eval_C,
    nearNum]
  simp only [residue,resident,singleLabels,i,Multiset.map_zero,Multiset.sum_zero,Multiset.card_zero,
    Nat.cast_zero,sub_zero,eval_sub,eval_mul,eval_C,eval_X,eval_one,
    Multiset.map_cons,Multiset.prod_cons]
  ring

lemma Singular.augmented (m : Singular s t u v) (k : positive t≠0)
    (h : State.above 2 s) :
    Trunk.leaves s ::ₘ (unpadded t).sum = Trunk.leaves u ::ₘ (unpadded v).sum := by
  apply terminal_injective
  apply eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0:ℚ)).mono
  intro a ha
  change a<0 at ha
  change eval a _ = eval a _
  rw [terminal_eval,terminal_eval]
  have e := congrArg (eval 0) (m.near k (v:=0) ha.ne')
  rw [near_clean _ _ h,near_clean _ _ ((m.above k _).mp h),m.active_direct k] at e
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr ha.ne) (residue_ne ha _)) e

lemma Singular.clean_label (m : Singular s t u v) (k : positive t≠0)
    (h : State.above 2 s) : Trunk.leaves s=Trunk.leaves u := by
  by_contra e
  have g := m.pair_labels.1.resolve_left (Ne.symm e)
  let i := min (Trunk.leaves s) (Trunk.leaves t)
  have b := m.lowest (m.active_direct k)
  have z := congrArg (Multiset.count i) (m.augmented k h)
  have j : Trunk.leaves s ≠ Trunk.leaves t := fun q => e (q.trans g.symm)
  unfold i at z
  rw [Multiset.count_cons,Multiset.count_cons,b,g] at z
  rcases le_total (Trunk.leaves s) (Trunk.leaves t) with l|l
  · simp [min_eq_left l,j] at z
  simp [min_eq_right l,Ne.symm j] at z

theorem Singular.terminal_eq (m : Singular s t u v) (k : positive t≠0) :
    (unpadded t).sum=(unpadded v).sum := by
  by_cases h : State.above 2 s
  · have g := m.augmented k h
    rw [m.clean_label k h,Multiset.cons_inj_right] at g
    exact g
  exact m.smallest_one k h

theorem Singular.one_tag (m : Singular s t u v) (n : (positive t).card=1) :
    positive t=positive v := by
  have k : positive t≠0 := Multiset.card_pos.mp (by omega)
  have a := m.terminal_eq k
  have b := m.children
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp n
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (m.count.symm.trans n)
  rw [unpadded,unpadded,hi,hj,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.sum_singleton,Multiset.sum_singleton] at a
  rw [hi,hj,Multiset.map_singleton,Multiset.map_singleton,Multiset.singleton_inj] at b
  exact hi.trans ((congrArg (fun v => ({v}:Multiset Tag))
    (Prod.ext (congrArg Prod.snd b) a)).trans hj.symm)

theorem Singular.positive_tags (m : Singular s t u v) : positive t=positive v := by
  by_cases k : positive t=0
  · exact k.trans (m.quiet k).symm
  have h := Multiset.card_pos.mpr k
  by_cases n : (positive t).card=1
  · exact m.one_tag n
  exact m.many_tags (by omega)

end D7.State
