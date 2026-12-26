import D7.DegreeTable
import D7.WeightedForest
import D7.ZeroIncRecover

/-!
# Removing the zero edges from the original degree table

The statements in this file allow arbitrary direct terminals. They
exclude positive children; no bound is imposed on row multiplicity.
-/

noncomputable section
namespace D7.Pure
open Trunk
open State (ends EdgeList under within centralRow rows)
open Inc (leg legs table)

def Bare (s : Side) := leaves s=0 ∧ positive s=0

lemma active_full {s : Side} (h : leaves s=0) : active s=s := by
  simpa [h] using (show Multiset.replicate (leaves s) 0+active s=s from split_null s)

lemma card_full {s : Side} (h : leaves s=0) : degree s=s.card := by
  rw [degree,active_full h]

lemma proper_shape {s : Side} (h : Bare s) {b : Limb} (hb : b ∈ s) :
    b≠0 ∧ (row b≠0 → label b=0) := by
  constructor
  · intro hz
    subst b
    exact Multiset.count_eq_zero.mp h.1 hb
  intro hr
  by_contra hl
  have e : tag b ∈ positive s :=
    Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,hr⟩,hl⟩,rfl⟩
  rw [h.2] at e
  exact Multiset.notMem_zero _ e

lemma child_pool {s : Side} (h : positive s=0) :
    (children s).map row=zeroRows s := by
  have t := split_children s
  rw [h,add_zero] at t
  have q := congrArg (Multiset.map Prod.snd) t.symm
  simp only [childData,Multiset.map_map,Function.comp_def,Multiset.map_id'] at q
  exact q

lemma under_tip (a : Trunk.Star) :
    under 1 a=Multiset.replicate a.card (ends a.card 0) := by
  change (a.map fun _ : Unit => ends a.card 0 ::ₘ (0 : EdgeList)).sum=_
  rw [Multiset.map_const',Multiset.sum_replicate,Multiset.cons_zero,Multiset.nsmul_singleton]

lemma under_child {b : Limb} (hz : label b=0) :
    under 2 b = legs (row b).card (row b) := by
  have he : (row b).card=b.card := by simpa [hz] using total_size b
  have hn : b.filter (· ≠ 0)=b := by
    exact Multiset.filter_eq_self.mpr (by
      intro a ha h
      subst a
      exact Multiset.count_eq_zero.mp hz ha)
  change (b.map fun a : Star => ends b.card a.card ::ₘ under 1 a).sum=_
  rw [he,legs,row,hn,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  have h : a.card≠0 := mt Multiset.card_eq_zero.mp (fun e => by
    subst a
    exact Multiset.count_eq_zero.mp hz ha)
  simp [leg,h,under_tip]

lemma under_direct {b : Limb} (he : row b=0) :
    under 2 b = Multiset.replicate (label b) (ends (label b) 0) := by
  have hc : b.card=label b := by simpa [he] using (total_size b).symm
  change (b.map fun a : Star => ends b.card a.card ::ₘ under 1 a).sum=_
  rw [hc]
  conv_lhs => arg 1; arg 2; rw [simple_eq he]
  simp [under_tip,Multiset.sum_replicate,Multiset.nsmul_singleton]

def off (d : ℕ) (s : Side) : EdgeList :=
  (s.map fun b : Limb => ends d b.card ::ₘ under 2 b).sum

lemma off_add (d : ℕ) (s t : Side) : off d (s+t)=off d s + off d t := by
  simp [off]

lemma half_direct (d : ℕ) (s : Side) :
    off d ((active s).filter (fun b => row b=0))=legs d (direct s) := by
  rw [off,legs,direct,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro b hb
  obtain ⟨ha,h⟩ := Multiset.mem_filter.mp hb
  have pos := Multiset.card_pos.mpr (Multiset.mem_filter.mp ha).2
  have hc : b.card=label b := by simpa [h] using (total_size b).symm
  have hn : label b≠0 := (pos.trans_eq hc).ne'
  simp [hc,leg,hn,under_direct h]

lemma half_children {s : Side} (h : Bare s) (d : ℕ) :
    off d (children s)=(widths s).map (ends d) + table (zeroRows s) := by
  have eq : off d (children s) =
      ((children s).map fun b => ({ends d (row b).card}:EdgeList) + legs (row b).card (row b)).sum := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro b hb
    obtain ⟨hm,hr⟩ := Multiset.mem_filter.mp hb
    have he := (proper_shape h hm).2 hr
    have hc : (row b).card=b.card := by simpa [he] using total_size b
    simp [under_child he,hc,Multiset.singleton_add]
  rw [eq,Multiset.sum_map_add,widths,←child_pool h.2,table]
  simp only [Multiset.map_map,Function.comp_def]
  have single (l : Side) : (l.map fun b => ({ends d (row b).card}:EdgeList)).sum=
      l.map (fun b => ends d (row b).card) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih => simp [ih,Multiset.singleton_add]
  rw [single]

lemma padded (s : Side) :
    legs (centralRow s).card (centralRow s) = legs (degree s) (direct s) := by
  rw [State.centre_card,centralRow,legs,Multiset.map_add,Multiset.sum_add]
  have hz : leg (active s).card 0=0 := by simp [leg]
  rw [Multiset.map_replicate,hz,Multiset.sum_replicate,smul_zero,zero_add]
  rfl

theorem within_eq {s : Side} (h : Bare s) :
    within (n:=2) s=(widths s).map (ends (degree s)) + table (rows s) := by
  change off s.card s=_
  have a := congrArg (off (degree s)) (split_active s)
  rw [off_add,half_direct,half_children h,active_full h.1] at a
  rw [←card_full h.1,←a,rows,child_pool h.2,table,table,Multiset.map_cons,Multiset.sum_cons,
      padded]
  ac_rfl

end D7.Pure
