import D7.LawLadder

/-! # The last coefficient with all numerator variables set to one -/
noncomputable section
open Polynomial
namespace D7.Arc
open Trunk Pole

def seed (j : ℕ) := startValue j (1+X : ℚ[X])
def amplitude : ℕ → ℚ
  | 0 => 1
  | k+1 => -((k+1:ℕ):ℚ)*amplitude k

lemma amp_ne (n : ℕ) : amplitude n≠0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [amplitude]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) ih

def PeakAt (n : ℕ) (p : ℚ[X]) (a : ℚ) := p.natDegree≤n ∧ p.coeff n=a

lemma sum_peak {T : Type} {s : Multiset T} {n : ℕ} {f : T → ℚ[X]} {g : T → ℚ}
    (h : ∀ i∈s, PeakAt n (f i) (g i)) :
    PeakAt n (s.map f).sum (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [PeakAt]
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    have u := h a (Multiset.mem_cons_self ..)
    have v := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    exact ⟨(natDegree_add_le _ _).trans (max_le u.1 v.1),by rw [coeff_add,u.2,v.2]⟩

lemma seed_start : PeakAt 1 (1+X) 1 := by
  rw [add_comm]
  exact ⟨by simp,by rw [coeff_add,coeff_X_one,coeff_one,ite_eq_right (by decide),add_zero]⟩

lemma seed_mul {n : ℕ} {p : ℚ[X]} {v : ℚ} (h : PeakAt n p v) :
    PeakAt (n+1) ((1+X)*p) v := by
  rw [add_comm n]
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add seed_start.1 h.1),
    by rw [coeff_mul_add_eq_of_natDegree_le seed_start.1 h.1,seed_start.2,h.2,one_mul]⟩

lemma iteration_peak (n : ℕ) (L : Row) (h : L.card<n) :
    PeakAt (L.card+1) (iterate (1+X) (fun _ => 1) 0 n L) (amplitude L.card) := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    rw [iterate]
    simp only [mul_one]
    by_cases z : L=0
    · subst L
      have u : only 0=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        obtain ⟨g,e⟩ := Multiset.mem_filter.mp hp
        have k := FD.split_size g
        rw [Multiset.card_zero] at k
        exact e (Multiset.card_eq_zero.mp (by omega))
      rw [u,Multiset.map_zero,Multiset.sum_zero,sub_zero];exact seed_start
    have lt := Multiset.card_pos.mpr z
    let g := fun p : Row × Row => if p.1.card=1 then amplitude (L.card-1) else 0
    have t := sum_peak (n:=L.card+1) (s:=only L) (g:=g)
      (f:=fun p => (1+X)*iterate (1+X) (fun _ => 1) 0 n p.2) (by
        intro p hp
        have s := only_smaller hp
        have r := seed_mul (ih p.2 (by omega))
        have eq := FD.split_size (Multiset.mem_filter.mp hp).1
        dsimp only [g]
        by_cases one : p.1.card=1
        · rw [ite_eq_left one,show L.card-1=p.2.card by omega,show L.card=p.2.card+1 by omega]
          exact r
        rw [ite_eq_right one]
        exact ⟨by have := r.1; omega,coeff_eq_zero_of_natDegree_lt (by have := r.1; omega)⟩)
    have a := seed_start.1
    refine ⟨(natDegree_sub_le _ _).trans (max_le (by omega) t.1),?_⟩
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : natDegree (1+X:ℚ[X])<L.card+1),
      t.2,restricted_sum L g (amplitude (L.card-1)) (fun _ _ => rfl)]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero lt.ne'
    rw [hm,Nat.succ_eq_add_one,Nat.add_sub_cancel,zero_sub,amplitude,neg_mul]

lemma seed_peak (j : ℕ) : PeakAt (j+1) (seed j) (amplitude j) := by
  have h := iteration_peak (j+1) (Multiset.replicate j 1) (by simp)
  rw [Multiset.card_replicate] at h
  exact h

end D7.Arc
