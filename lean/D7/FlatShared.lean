import D7.PureDifferent

/-! # Constant equal profiles with a common deleted-constant record -/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m p : ℕ}

def Shared (A B : Side) := ∃ f, f∈A.map N ∧ f∈B.map N

lemma disjoint (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (eq : G labels A=G labels U) (ne : A≠U) : ¬Shared A U := by
  rintro ⟨f,h,k⟩
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp k
  have b := width_of ha hc
  have r := width_of hu hd
  exact ne (Lock.overlap hc hd (fun _ t => (width_of ha t).trans_le b.ge)
    (fun _ t => (width_of hu t).trans_le r.ge) (b.trans r.symm) (hp.trans_eq b.symm)
    ((flat_card ha).trans (flat_card hu).symm) (hm.trans_eq (flat_card ha).symm) eq he.symm)

lemma aligned_flat (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (hn : (A+B).map N=(U+V).map N) :
    A=U ∧ B=V ∨ (A.map N=V.map N ∧ B.map N=U.map N ∧ ¬Shared A B) := by
  by_cases a : A=U
  · rw [Multiset.map_add,Multiset.map_add,a] at hn
    exact Or.inl ⟨a,fixed_rest hb hv (by omega) hp eq.2 (add_left_cancel hn)
      (Lock.sum_of_G ((flat_card hb).trans (flat_card hv).symm)
        (hm.trans_eq (flat_card hb).symm) eq.2)⟩
  have hv' := Multiset.eq_of_le_of_card_le (miss ha hu hm hp eq.1 a hn)
    (by rw [Multiset.card_map,Multiset.card_map,flat_card ha,flat_card hv])
  rw [Multiset.map_add,Multiset.map_add,hv',add_comm (U.map N)] at hn
  have hu' := add_left_cancel hn
  refine Or.inr ⟨hv',hu',?_⟩
  rintro ⟨f,r,s⟩
  rw [hu'] at s
  exact disjoint ha hu hm hp eq.1 a ⟨f,r,s⟩

theorem shared_flat (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A*G labels B=G labels U*G labels V)
    (hn : (A+B).map N=(U+V).map N) (sh : Shared A B) : A+B=U+V := by
  rcases same_factors ha hu hv hm hp eq with left|right
  · obtain ⟨l,r⟩ := (aligned_flat ha hb hu hv hm hp left hn).resolve_right (fun x => x.2.2 sh)
    rw [l,r]
  rw [add_comm U V] at hn ⊢
  obtain ⟨l,r⟩ := (aligned_flat ha hb hv hu hm hp right hn).resolve_right (fun x => x.2.2 sh)
  rw [l,r]

end D7.Circle
