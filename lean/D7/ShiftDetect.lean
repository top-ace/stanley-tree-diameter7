import D7.CumulantTransfer

/-! # Independence with one fixed extra label, without incidence data -/
noncomputable section
namespace D7.Pole
open Trunk Deck

structure Shifted (j i : ℕ) (K : ℕ → Row → Laurent) (A B : Bag) : Prop where
  len : 2≤j
  law : Laws K
  lay : Layer j (A+B)
  extra : ∀ a∈A+B, i∈a.2
  eq : FD.total A K=FD.total B K

variable {j i : ℕ} {A B : Bag} {K : ℕ → Row → Laurent}

lemma Shifted.blocked (e : Shifted j i K A B) {d : Tag} (hd : d∈A+B)
    (diff : ∀ a∈A+B, A.count a≠B.count a)
    (below : ∀ a∈A+B, Below d a) : False := by
  let q := atom (expo d.1 d.2 d.2)
  have f (S : Bag) (hs : ∀ a∈S, a∈A+B) :
      q (FD.total S K)=(S.count d:ℚ)*sign j := by
    rw [←sum_at,FD.total,map_multiset_sum,Multiset.map_map,sumOn]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro a ha
    exact isolated e.law e.len (e.lay _ hd) (e.lay _ (hs a ha)) (below a (hs a ha))
  have g := congrArg q e.eq
  rw [f A (fun _ ha => Multiset.mem_add.mpr (.inl ha)),
    f B (fun _ hb => Multiset.mem_add.mpr (.inr hb))] at g
  exact diff _ hd (Nat.cast_injective (R:=ℚ) (mul_right_cancel₀
    (sign_ne (by have := e.len;omega)) g))

lemma Shifted.reduced (e : Shifted j i K A B)
    (diff : ∀ a∈A+B, A.count a≠B.count a) {d : Tag} (hd : d∈A+B) : False := by
  obtain ⟨r,hr,top⟩ := Finset.exists_max_image (A+B).toFinset own
    ⟨d,Multiset.mem_toFinset.mpr hd⟩
  have hm := Multiset.mem_toFinset.mp hr
  apply e.blocked hm diff
  intro a ha
  have t := top a (Multiset.mem_toFinset.mpr ha)
  have k := (e.lay _ hm).2.2
  have l := (e.lay _ ha).2.2
  unfold own at t
  rw [Below]
  split
  next eq => rw [eq] at t; exact t
  have le := Multiset.count_le_card r.1 a.2
  by_contra! h
  have g := Multiset.count_eq_card.mp (show a.2.count r.1=a.2.card by omega) _ (e.extra _ ha)
  have y := Multiset.count_pos.mpr (e.extra _ hm)
  rw [←g] at y
  omega

lemma Shifted.peel {a : Tag} (e : Shifted j i K (a ::ₘ A) (a ::ₘ B)) : Shifted j i K A B := by
  have he := e.eq
  rw [FD.total_cons,FD.total_cons] at he
  have r (b : Tag) (hb : b∈A+B) : b∈(a ::ₘ A)+(a ::ₘ B) := by
    rcases Multiset.mem_add.mp hb with h|h
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
  exact ⟨e.len,e.law,fun b hb => e.lay _ (r b hb),fun b hb => e.extra _ (r b hb),add_left_cancel he⟩
 
theorem Shifted.unique (e : Shifted j i K A B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      exact congrArg (Multiset.cons a) (ih A' (Multiset.lt_cons_self _ _) e.peel)
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have z : A+B=0 := Multiset.eq_zero_of_forall_notMem (fun _ => e.reduced diff)
    obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using z
    exact a.trans b.symm


def addLabel (i : ℕ) (a : Tag) : Tag := (a.1,i ::ₘ a.2)

lemma addLabel_injective (i : ℕ) : Function.Injective (addLabel i) := by
  rintro ⟨h,L⟩ ⟨r,P⟩ e
  simpa [addLabel] using e

theorem append_injective (law : Laws K) (hi : 0 < i) (v : Layer j (A+B)) (len : 0<j)
    (e : FD.total A (fun h L => K h (i ::ₘ L))=FD.total B (fun h L => K h (i ::ₘ L))) :
    A=B := by
  apply Multiset.map_injective (addLabel_injective i)
  apply Shifted.unique (i:=i) (j:=j+1) (K:=K)
  refine ⟨by omega,law,?_,?_,?_⟩
  · rw [←Multiset.map_add]
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨x,y,z⟩ := v b hb
    refine ⟨x,?_,by simp [addLabel,z]⟩
    intro k hk
    rcases Multiset.mem_cons.mp hk with rfl|m
    · exact hi
    exact y k m
  · rw [←Multiset.map_add]
    intro a ha
    obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
    exact Multiset.mem_cons_self ..
  simpa only [FD.total,Multiset.map_map,Function.comp_def,addLabel] using e

end D7.Pole
