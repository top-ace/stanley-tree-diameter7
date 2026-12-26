import D7.PoleTwo

/-! # Cancelling common rows preserves every evaluated shift simultaneously -/
noncomputable section
namespace D7.Pole
open Trunk Deck Symbol

variable {A B : Bag} {j : ℕ} {w : Laurent} {γ : ℚ}

theorem reduce_packet (v : Layer j (A+B)) (hj : 0<j) (ne : A≠B) :
    ∃ U V, Packet j U V ∧ ∀ d, out d A B=out d U V := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      have sub : Layer j (A'+B') := by
        intro b hb
        apply v
        rcases Multiset.mem_add.mp hb with h|h
        · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))
      obtain ⟨U,V,p,t⟩ := ih A' (Multiset.lt_cons_self _ _) sub
        (fun e => ne (congrArg (Multiset.cons a) e))
      refine ⟨U,V,p,fun d => Eq.trans ?_ (t d)⟩
      rw [out,out,FD.delta,FD.delta,FD.total_cons,FD.total_cons,add_sub_add_left_eq_sub]
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have nz : A+B≠0 := by
      intro e
      obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using e
      exact ne (a.trans b.symm)
    exact ⟨A,B,⟨hj,v,diff,nz⟩,fun _ => rfl⟩

lemma out_sum (u : Layer j A) (d : ℕ) :
    FD.total A (S d) = (j+1:Laurent)*FD.total A (R d) := by
  rw [←FD.total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨hp,_,l⟩ := u _ ha
  change S d a.1 a.2 = _ * R d a.1 a.2
  rw [S_eq _ _ hp,l]

lemma out_delta (u : Layer j A) (v : Layer j B) (d : ℕ) :
    out d A B=(j+1:Laurent)*FD.delta A B (R d) := by
  rw [out,FD.delta,out_sum u,out_sum v,FD.delta,mul_sub]

theorem two_shifts (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (x : Linear w) (e : w*FD.delta A B (R 1)+γ • FD.delta A B (R 2)=0) :
    γ=0 ∧ w=0 := by
  have lay : Layer j (A+B) := fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)
  obtain ⟨U,V,p,q⟩ := reduce_packet lay hj ne
  apply p.two x
  rw [←q,←q,out_delta u v,out_delta u v,mul_left_comm,←mul_smul_comm,←mul_add,e,mul_zero]

end D7.Pole
