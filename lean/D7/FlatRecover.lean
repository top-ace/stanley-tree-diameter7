import D7.FlatSeparate
import D7.PureClasses

/-! # Assigning deleted-constant rows to the separated factors -/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ}

lemma width_of {c : Row} (ha : Flat A m p) (hc : c ∈ A) : c.card=p := by
  have h : c.card ∈ profile A := Multiset.mem_map_of_mem _ hc
  rw [ha,Multiset.mem_replicate] at h
  exact h.2

lemma miss (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (eq : G labels A=G labels U) (ne : A≠U)
    (hn : (A+B).map N=(U+V).map N) : A.map N≤V.map N := by
  classical
  rw [Multiset.map_add,Multiset.map_add] at hn
  apply Multiset.le_iff_count.mpr
  intro f
  by_cases h : f ∈ A.map N
  · have e : f ∉ U.map N := by
      intro k
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp k
      have b := width_of ha hc
      have r := width_of hu hd
      exact ne (Lock.overlap hc hd (fun _ t => (width_of ha t).trans_le b.ge)
        (fun _ t => (width_of hu t).trans_le r.ge) (b.trans r.symm) (hp.trans_eq b.symm)
        ((flat_card ha).trans (flat_card hu).symm) (hm.trans_eq (flat_card ha).symm) eq he.symm)
    have hi := congrArg (Multiset.count f) hn
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr e] at hi
    omega
  rw [Multiset.count_eq_zero.mpr h]
  exact Nat.zero_le _

lemma identifies (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V n q) (hm : 2≤m)
    (hp : 0<p) (hd : p≠q ∨ n<m) (eq : G labels A=G labels U)
    (hn : (A+B).map N=(U+V).map N) : A=U := by
  by_contra neq
  have h := miss ha hu hm hp eq neq hn
  have k := Multiset.card_le_card h
  rw [Multiset.card_map,Multiset.card_map,flat_card ha,flat_card hv] at k
  have e := hd.resolve_right (not_lt.mpr k)
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0<A.card by rw [flat_card ha]; omega))
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp
    (Multiset.mem_of_le h (Multiset.mem_map_of_mem N hc))
  have r := congrArg Polynomial.natDegree he
  rw [Inc.monic_size,Inc.monic_size,width_of ha hc,width_of hv hd] at r
  exact e r.symm

lemma fixed_rest (hb : Flat B n q) (hv : Flat V n q) (hn : 0<n) (hq : 0<q)
    (eq : G labels B=G labels V) (hN : B.map N=V.map N) (hs : B.sum=V.sum) : B=V := by
  by_cases l : n=1
  · obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp ((flat_card hb).trans l)
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp ((flat_card hv).trans l)
    rw [hc,hd,Multiset.sum_singleton,Multiset.sum_singleton] at hs
    rw [hc,hd,hs]
  apply identifies (B:=0) (V:=0) (n:=0) (q:=q) hb hv _ (by omega) hq (.inr hn) eq
  · simpa
  simp [Flat,profile]

lemma own_group (ha : Flat A m p) : group A p=A := by
  apply Multiset.filter_eq_self.mpr
  exact fun _ h => (width_of ha h).symm

theorem different (ha : Flat A m p) (hb : Flat B n q)
    (hu : Flat U m p) (hv : Flat V n q) (hm : 2≤m) (hp : 0<p)
    (hn : 0<n) (hq : 0<q) (hd : p≠q ∨ n<m)
    (prod : G labels A*G labels B=G labels U*G labels V)
    (hN : (A+B).map N=(U+V).map N) (hs : (group (A+B) q).sum=(group (U+V) q).sum) : A=U ∧ B=V := by
  obtain ⟨a,b⟩ := separate ha hu hv hm hp hn hq hd prod
  have he := identifies ha hu hv hm hp hd a hN
  subst U
  rw [Multiset.map_add,Multiset.map_add] at hN
  rw [group,group,Multiset.filter_add,Multiset.filter_add] at hs
  change (group A q + group B q).sum=(group A q + group V q).sum at hs
  rw [own_group hb,own_group hv,Multiset.sum_add,Multiset.sum_add] at hs
  exact ⟨rfl,fixed_rest hb hv hn hq b (add_left_cancel hN) (add_left_cancel hs)⟩

end D7.Circle
