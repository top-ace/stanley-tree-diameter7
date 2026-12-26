import D7.CumulantClean

/-!
# Differentiating the highest pole coefficient

After common rows have been removed, rows at h are free of h.
The order-j pole in Y_h of a different root can only come from h^j.
Choose the largest such root s. At all remaining variables equal to
one, differentiate in Y_(s+jh). At h this depends only on incidences.
Among the other roots it reads exactly the one-block term at s.
-/
noncomputable section
namespace D7.Pole
open Trunk Deck

def deriv (h j t : ℕ) := observe (fun v => if v h=-(j:ℤ) then (v t:ℚ) else 0)
def pureRow (j h : ℕ) : Row := Multiset.replicate j h

lemma deriv_term (h j t r : ℕ) (L P : Row) : deriv h j t (term r L P)=
    if expo r L P h=-(j:ℤ) then (expo r L P t:ℚ) else 0 := see _ _

lemma sum_rep (j h : ℕ) : (pureRow j h).sum=j*h := by
  simp [pureRow,Multiset.sum_replicate]

lemma taller {P : Row} (v : valid P) (l : 1<P.card) {i : ℕ} (hi : i∈P) : i<P.sum := by
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hi
  have u : valid T := fun a ha => v a (Multiset.mem_cons_of_mem ha)
  rw [Multiset.card_cons] at l
  have := valid_sum u (Multiset.card_pos.mp (by omega))
  rw [Multiset.sum_cons]
  omega

variable {h j t r s : ℕ} {L : Row} {K : Row → Laurent}

lemma own_deriv (k : Kernel h K) (v : valid L) (z : L.count h=0)
    (l : L.card=j) (big : 2≤j) (hi : h<t) : deriv h j t (K L)=
    sign j*((L.count (t-h):ℚ)-L.count t) := by
  have vanish (P : Row) (hp : valid P) (len : P.card<j) :
      deriv h j t (term h L P)=0 := by
    rw [deriv_term,top_root _ _ hp,z,ite_eq_right (by omega)]
  have u : Blind h L (deriv h j t) := fun P vp _ _ a => vanish P vp (a.trans_eq l)
  have w : valid ({L.sum}:Row) := by
    intro i hx
    rw [Multiset.mem_singleton.mp hx]
    exact valid_sum v (Multiset.card_pos.mp (by omega))
  rw [k.read v (by omega) u,block,vanish _ w (by simp;omega),mul_zero,add_zero,single,
    deriv_term,top_root _ _ v,l,z,Nat.cast_zero,sub_zero,ite_eq_left rfl,expo,shift_count,ite_eq_left hi.le,
    ite_eq_right (Ne.symm hi.ne),sub_zero]
  push_cast
  rfl

lemma absent (k : Kernel r K) (v : valid L) (l : L.card=j) (big : 2≤j) (ne : h≠r)
    (off : L≠pureRow j h) : deriv h j t (K L)=0 := by
  have lt : L.count h<j := by
    have := Multiset.count_le_card h L
    by_contra! b
    exact off (Multiset.eq_replicate.mpr ⟨l,fun _ hq =>
      (Multiset.count_eq_card.mp (show L.count h=L.card by omega) _ hq).symm⟩)
  have vanish (P : Row) : deriv h j t (term r L P)=0 := by
    have := other_root L P ne
    rw [deriv_term,ite_eq_right (by omega)]
  rw [k.read v (by omega) (fun P _ _ _ _ => vanish P),single,block,vanish,vanish,mul_zero,mul_zero,add_zero]

lemma pure_values (k : Kernel r K) (v : valid (pureRow j h)) (len : 2≤j)
    (hp : 0<h) (ne : h≠r) (le : r≤s) (hi : h<s+j*h) :
    deriv h j (s+j*h) (K (pureRow j h))=if r=s then (j:ℚ) else 0 := by
  have l : (pureRow j h).card=j := Multiset.card_replicate ..
  have ht : r<s+j*h := le.trans_lt (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hp))
  have ht0 : (pureRow j h).count (s+j*h)=0 := by
    rw [pureRow,Multiset.count_replicate,ite_eq_right hi.ne]
  have vanish (P : Row) (a : valid P) (b : P.sum=(pureRow j h).sum)
      (w : 1<P.card) : deriv h j (s+j*h) (term r (pureRow j h) P)=0 := by
    have z : s+j*h∉P.map (r+·) := by
      intro he
      obtain ⟨i,hi',eq⟩ := Multiset.mem_map.mp he
      have c := taller a w hi'
      rw [b,sum_rep] at c
      omega
    rw [deriv_term]
    split
    · rw [expo,Multiset.count_eq_zero.mpr z,ht0,ite_eq_right (Ne.symm ht.ne)]
      simp
    rfl
  have bl : Blind r (pureRow j h) (deriv h j (s+j*h)) := fun P a b w _ => vanish P a b w
  rw [k.read v (by omega) bl,single,vanish _ v rfl (by omega),mul_zero,zero_add,
    block,deriv_term,sum_rep,l]
  have t : expo r (pureRow j h) {j*h} h=-(j:ℤ) := by
    have hh := Nat.mul_le_mul_right h len
    simp [expo,pureRow,ne,show h≠r+j*h by omega]
  rw [ite_eq_left t,expo,ht0,ite_eq_right (Ne.symm ht.ne)]
  by_cases e : r=s
  · subst r; simp
  simp [e,Ne.symm e]

end D7.Pole
