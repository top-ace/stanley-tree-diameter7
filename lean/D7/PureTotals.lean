import D7.PureBranches

/-!
# Aggregate recovery for a double star with no positive children

The degree table and monic rows are both observations on the original
trees. The visible zero forest pins down how many padding zeros occur
at each degree. The two trees can still have direct terminals.
-/
noncomputable section
namespace D7.Pure
open Trunk
open State (ends degreePairs centralRow rows)
open Inc (freq table)

structure Aligned (s t u v : Side) : Prop extends Match s t u v where
  a : Bare s
  b : Bare t
  c : Bare u
  d : Bare v
  ds : degree s=degree u
  dt : degree t=degree v
  leftW : widths s=widths u
  rightW : widths t=widths v

variable {s t u v : Side}

theorem align (m : Match s t u v) (nu2 : nu s t=2) (hp : positive s + positive t=0) :
    Aligned s t u v ∨ Aligned s t v u := by
  obtain ⟨ha,hb,hc,hd⟩ := m.both_bare nu2
  obtain ⟨pc,pd⟩ : positive u=0 ∧ positive v=0 := by simpa using m.no_positive nu2 hp
  obtain ⟨pa,pb⟩ : positive s=0 ∧ positive t=0 := by simpa using hp
  rcases m.double nu2 with ⟨ds,dt,l,r⟩|⟨ds,dt,l,r⟩
  · exact .inl ⟨m,⟨ha,pa⟩,⟨hb,pb⟩,⟨hc,pc⟩,⟨hd,pd⟩,ds,dt,l,r⟩
  exact .inr ⟨Zero.exchange_right m,⟨ha,pa⟩,⟨hb,pb⟩,⟨hd,pd⟩,⟨hc,pc⟩,ds,dt,l,r⟩

lemma table_eq (m : Aligned s t u v) : table (rows s+rows t)=table (rows u+rows v) := by
  have e := State.degree_pairs_eq (n:=2) m.cuts
  have q {x y : Side} (hx : Bare x) (hy : Bare y) :
      degreePairs (n:=2) x y=ends (degree x) (degree y) ::ₘ
        (((widths x).map (ends (degree x)) + (widths y).map (ends (degree y)))+
          table (rows x+rows y)) := by
    change ends x.card y.card ::ₘ (State.within (n:=2) x+State.within (n:=2) y)=_
    rw [←card_full hx.1,←card_full hy.1,within_eq hx,within_eq hy,Inc.table_add]
    congr 1
    ac_rfl
  rw [q m.a m.b,q m.c m.d,m.ds,m.dt,m.leftW,m.rightW,Multiset.cons_inj_right] at e
  exact add_left_cancel e

lemma count_zero (s : Side) (p : ℕ) :
    freq (rows s) p 0=if p=degree s then (children s).card else 0 := by
  have h : 0 ∉ direct s := fun k => (Nat.lt_irrefl 0 (State.direct_pos s k))
  have hc : (centralRow s).count 0=(children s).card := by
    rw [centralRow,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr h,add_zero]
  have hh : freq ((children s).map row) p 0=0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨b,hb,k⟩ := Lock.mem_sum _ hm
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hb).1
    exact Nat.lt_irrefl 0 (row_pos a 0 k)
  rw [rows,←Multiset.singleton_add,Inc.freq_add,hh,add_zero]
  change freq (centralRow s ::ₘ 0) p 0=_
  have e : (centralRow s).card=degree s := State.centre_card s
  rw [freq,RowRec.group,Multiset.filter_cons,e]
  by_cases hp : p=degree s <;> simp [hp,hc]

lemma side_count {s u : Side} (h : Bare s) (k : Bare u) (e : widths s=widths u) :
    (children s).card=(children u).card := by
  rw [zero_child_count,zero_child_count,e,h.2,k.2]

theorem all_totals (m : Aligned s t u v) : ∀ p,
    (RowRec.group (rows s+rows t) p).sum=(RowRec.group (rows u+rows v) p).sum := by
  apply Inc.from_table (State.monic_rows m.toMatch) _ (table_eq m)
  intro p
  simp only [Inc.freq_add,count_zero,m.ds,m.dt,
    side_count m.a m.c m.leftW,side_count m.b m.d m.rightW]

def Marked (s : Side) := 2 ≤ (children s).card ∨ direct s=0

lemma central_eq {x y : Side} (h : State.matchedSide x y)
    (a : Marked x) (b : Marked y) : centralRow x=centralRow y := by
  rw [centralRow,centralRow,h.1]
  by_cases k : 2≤(children x).card
  · rw [h.2 k]
  rw [a.resolve_left k,b.resolve_left (by rwa [←h.1])]

lemma marked_transfer {x y : Side} (a : Bare x) (b : Bare y) (h : degree x=degree y)
    (p : widths x=widths y) (mark : Marked x) : Marked y := by
  have e := side_count a b p
  rw [degree_eq,degree_eq,e] at h
  rcases mark with k|k
  · exact .inl (k.trans_eq e)
  apply Or.inr
  rw [←Multiset.card_eq_zero,←add_left_cancel h,k,Multiset.card_zero]

lemma centres_known (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) :
    ({centralRow s} + {centralRow t} : Multiset Row)={centralRow u}+{centralRow v} := by
  have hu := marked_transfer m.a m.c m.ds m.leftW hs
  have hv := marked_transfer m.b m.d m.dt m.rightW ht
  rcases State.branching_centres m.toMatch with ⟨a,b⟩|⟨a,b⟩
  · rw [central_eq a hs hu,central_eq b ht hv]
  rw [central_eq a hs hv,central_eq b ht hu,add_comm]

def joint (s t : Side) := zeroRows s + zeroRows t

lemma split_full (a : Bare s) (b : Bare t) :
    rows s+rows t=({centralRow s}+{centralRow t})+joint s t := by
  rw [rows,rows,child_pool a.2,child_pool b.2,joint,
      ←Multiset.singleton_add,←Multiset.singleton_add]
  ac_rfl

theorem N_eq (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) :
    (joint s t).map RowRec.N = (joint u v).map RowRec.N := by
  have he := State.monic_rows m.toMatch
  rw [split_full m.a m.b,split_full m.c m.d,centres_known m hs ht] at he
  simp only [Multiset.map_add] at he
  exact add_left_cancel he

theorem labels_eq (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) (p : ℕ) :
    (RowRec.group (joint s t) p).sum = (RowRec.group (joint u v) p).sum := by
  have he := all_totals m p
  rw [split_full m.a m.b,split_full m.c m.d,centres_known m hs ht] at he
  simp only [RowRec.group,Multiset.filter_add,Multiset.sum_add] at he
  exact add_left_cancel he

end D7.Pure
