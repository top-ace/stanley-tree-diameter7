import D7.SingleRegular

/-! # Equality of all typed rows above a prescribed width -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

def LowPoles (N : ℕ) (f : JointField) : Prop :=
  ∀ a : Point, (∀ k : Kind, 0<k.1 → k.1≤N → poleEval a (typePower formalZ k)≠1) → RegularAt a f

variable {N : ℕ} {S : Finset Kind}

theorem high_shares (c : Kind → LabelField) (hp : ∀ j∈S, 0<j.1)
    (h : LowPoles N (∑ j∈S, typeShare formalY labelZ j*constY (c j))) :
    ∀ j∈S, N<j.1 → c j=0 := by
  let _ := label_char_zero
  intro i hi ht
  by_contra he
  let T := S.filter fun k => c k≠0
  have mem (k : Kind) (hk : k∈T) := Finset.mem_filter.mp hk
  have hn : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨k,hk,big⟩ := Finset.exists_max_image T Prod.fst hn
  have positive (j : Kind) (hj : j∈T) := hp j (mem j hj).1
  have large : N<k.1 := ht.trans_le (big i (Finset.mem_filter.mpr ⟨hi,he⟩))
  obtain ⟨a,ha,u⟩ := separating_pole formalZ (positive k hk) (varY_ne _)
  have inj : Function.Injective (fun n : ℕ => formalZ^n) := independent_powers ℚ
  have hreg := h a (by
    intro j hj le eq
    have f := u j hj (le.trans large.le) (.inl inj) eq
    rw [f] at le
    exact large.not_ge le)
  have eq : ∑ j∈T, typeShare formalY labelZ j*constY (c j) =
      ∑ j∈S, typeShare formalY labelZ j*constY (c j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hne
    have z : c j=0 := by_contra fun b => hne (Finset.mem_filter.mpr ⟨hj,b⟩)
    simp [z,constY]
  rw [←eq] at hreg
  exact (mem k hk).2 (reg_max hk positive ha (fun j hj =>
    u j (positive j hj) (big j hj) (.inl inj)) c hreg)

variable {A B : TypedTable}

lemma high_counts (ha : ValidTable A) (hb : ValidTable B)
    (h : LowPoles N (tableCost formalY labelZ A-tableCost formalY labelZ B))
    (k : Kind) (i : ℕ) (hn : N<k.1) : A.count (k,i)=B.count (k,i) := by
  let F := ((A+B).map Prod.fst).toFinset
  have mem (j : Kind) : j∈F ↔ ∃ i ∈ A+B, i.1=j := Multiset.mem_toFinset.trans Multiset.mem_map
  have ma (r : Kind × ℕ) (hr : r∈A) : r.1∈F := (mem _).mpr ⟨r,Multiset.mem_add.mpr (.inl hr),rfl⟩
  have mb (r : Kind × ℕ) (hr : r∈B) : r.1∈F := (mem _).mpr ⟨r,Multiset.mem_add.mpr (.inr hr),rfl⟩
  by_cases hk : k∈F
  · have hp (j : Kind) (hj : j∈F) : 0<j.1 := by
      obtain ⟨r,hr,rfl⟩ := (mem j).mp hj
      exact ((Multiset.mem_add.mp hr).elim (ha r) (hb r)).1
    let c := fun j : Kind => tipShares formalZ (tipRow A j)-tipShares formalZ (tipRow B j)
    have eq : LowPoles N (∑ j∈F, typeShare formalY labelZ j*constY (c j)) := by
      simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib]
      exact (by
        change LowPoles N (tableCost (varY LabelField) (constY formalZ) A -
          tableCost (varY LabelField) (constY formalZ) B) at h
        rw [typed_group formalZ _ F ma,typed_group formalZ _ F mb] at h
        exact h)
    have e := tipShares_inj (tip_row_positive ha k) (tip_row_positive hb k)
      (sub_eq_zero.mp (high_shares c hp eq k hk hn))
    rw [←Deck.count_fibre,←Deck.count_fibre]
    exact congrArg (Multiset.count i) e
  rw [Multiset.count_eq_zero.mpr (fun h => hk (ma (k,i) h)),
    Multiset.count_eq_zero.mpr (fun h => hk (mb (k,i) h))]

end D7.Single
