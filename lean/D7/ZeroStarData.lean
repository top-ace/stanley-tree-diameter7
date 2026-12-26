import D7.ZeroStarSplit
import D7.ZeroPrivatePrepared

/-!
# Observations available before separating the star and the isolates
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

structure Spoked (s t u v : Trunk.Side) : Prop extends RowRec.StarData s t u v where
  many : 2 ≤ (zeroRows s).card
  close : ∀ p, bucket s p = bucket u p
  away : ∀ p, bucket t p = bucket v p
  tips : direct s=direct u
  inner : centreType t ::ₘ childKinds s = centreType v ::ₘ childKinds u
  outer : childKinds t=childKinds v

variable {s t u v : Trunk.Side}

lemma Spoked.reverse (e : Spoked s t u v) : Spoked u v s t :=
  ⟨e.toStarData.reversed,e.many.trans_eq e.count,fun p => (e.close p).symm,
    fun p => (e.away p).symm,e.tips.symm,e.inner.symm,e.outer.symm⟩

lemma Spoked.split (e : Spoked s t u v)
    (h : zeroRows s+zeroRows t=zeroRows u+zeroRows v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases ht : zeroRows t=0
  · have hv := Multiset.card_eq_zero.mp (e.other_count.symm.trans (by rw [ht,Multiset.card_zero]))
    rw [ht,hv,add_zero,add_zero] at h
    exact ⟨h,ht.trans hv.symm⟩
  have k := RowRec.star_factors e.toOne
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at k
  exact split_union h e.spokes e.isolates (widths_positive s) k

lemma bucket_totals (A : Multiset Row) (S : Finset ℕ) (h : ∀ c ∈ A, c.card ∈ S) :
    A.sum=∑ p ∈ S, (RowRec.group A p).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.group]
  | cons c A ih =>
    rw [Multiset.sum_cons,ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))]
    have k (p : ℕ) : (RowRec.group (c ::ₘ A) p).sum =
        (if p=c.card then c else 0) + (RowRec.group A p).sum := by
      by_cases hp : p=c.card <;> simp [RowRec.group,hp]
    simp only [k,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (h c (Multiset.mem_cons_self ..))]

lemma bucket_total_eq (h : widths s=widths u) (e : ∀ p, bucket s p=bucket u p) :
    (zeroRows s).sum=(zeroRows u).sum := by
  have k (s : Trunk.Side) : (zeroRows s).sum=∑ p ∈ (widths s).toFinset, bucket s p :=
    bucket_totals _ _ (fun c hc => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hc,rfl⟩))
  rw [k,k u,h]
  exact Finset.sum_congr rfl (fun p _ => e p)

lemma Spoked.packets (e : Spoked s t u v) :
    packetLabels s+packetLabels t=packetLabels u+packetLabels v := by
  have he := e.trees.tips
  simp only [packet_parts,bucket_total_eq e.spokes e.close,bucket_total_eq e.isolates e.away] at he
  rw [add_add_add_comm,add_add_add_comm (zeroRows u).sum (packetLabels u)] at he
  exact add_left_cancel he

lemma Spoked.near (e : Spoked s t u v) : centreType t ::ₘ litKinds s=centreType v ::ₘ litKinds u := by
  have h := e.inner
  rw [child_kinds_split,child_kinds_split,e.spokes,←Multiset.add_cons,←Multiset.add_cons] at h
  exact add_left_cancel h

lemma Spoked.far (e : Spoked s t u v) : litKinds t=litKinds v := by
  have h := e.outer
  rw [child_kinds_split,child_kinds_split,e.isolates] at h
  exact add_left_cancel h

lemma Spoked.left_count (e : Spoked s t u v) : (positive s).card=(positive u).card := by
  simpa only [Multiset.card_cons,litKinds,Multiset.card_map,Nat.succ.injEq]
    using congrArg Multiset.card e.near

lemma Spoked.right_count (e : Spoked s t u v) : (positive t).card=(positive v).card := by
  simpa only [litKinds,Multiset.card_map] using congrArg Multiset.card e.far

lemma Spoked.left_empty (e : Spoked s t u v) (h : positive s=0) : positive u=0 :=
  Multiset.card_eq_zero.mp (e.left_count.symm.trans (by rw [h,Multiset.card_zero]))

lemma Spoked.right_empty (e : Spoked s t u v) (ht : effective t=0) : effective v=0 := by
  have h : zeroRows t≠0 := fun k =>
    empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1
  have w := e.head_degree h
  rw [effective_degree,effective_degree,e.other_count] at w
  exact (add_right_cancel w).symm.trans ht

lemma Spoked.active (e : Spoked s t u v) (ht : effective t≠0) : effective v≠0 :=
  fun h => ht (e.reverse.right_empty h)

lemma Spoked.head (e : Spoked s t u v) (ht : effective t=0) : centreType t=centreType v :=
  e.mark (fun k => empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1)

lemma Spoked.scales (e : Spoked s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have k := congrArg Multiset.card e.trees.tips
  rw [Multiset.card_add,Multiset.card_add] at k
  rw [scaleCode,scaleCode,scaleCode,scaleCode,e.count,e.other_count,
    mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card) (b^_),←pow_add b,←pow_add b,
    add_add_add_comm,add_add_add_comm (terminals u).card,k]

lemma Spoked.total_root (e : Spoked s t u v) (z : ℚ) :
    totalRootCode z s t=totalRootCode z u v := by
  have k : allLit s t=allLit u v := by rw [allLit,allLit,←Multiset.cons_add,←Multiset.cons_add,e.near,e.far]
  have h := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) k
  simpa only [allLit,litKinds,Multiset.map_cons,Multiset.prod_cons,Multiset.map_add,
    Multiset.prod_add,Multiset.map_map,Function.comp_def,childType,totalRootCode,rootCode,
    centreType] using h

end D7.Zero
