import D7.RowRecHalf

/-!
# Three residual rows and their missing constants

The residual pairs have no common row. Equal monic records between two
pairs would put two entire rows of labels into the third opposite row.
The next reciprocal moment measures the actual constant difference.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def three (a b c : Row) : Side := a ::ₘ b ::ₘ c ::ₘ 0

structure ThreeData (p : ℕ) (a b c x y z : Row) : Prop where
  pos : 0<p
  rw : rowsOf p (three a b c)
  ru : rowsOf p (three x y z)
  ax : N a=N x
  by' : N b=N y
  cz : N c=N z
  agg : a+b+c=x+y+z
  sep : ∀ r∈three a b c, r∉three x y z

def shift (a x : Row) := (monicRow a).coeff 0 - (monicRow x).coeff 0

lemma shift_eq {a x : Row} (e : N a=N x) : monicRow a=monicRow x+C (shift a x) := by
  rw [shift,map_sub]
  unfold N at e
  linear_combination e

lemma shift_ne {a x : Row} (e : N a=N x) (ne : a≠x) : shift a x≠0 := by
  intro h
  have eq := shift_eq e
  rw [h,map_zero,add_zero] at eq
  exact ne (monicRow_injective eq)

lemma next_power {a x : Row} {p : ℕ} (pos : 0<p) (ha : a.card=p) (hx : x.card=p)
    (e : N a=N x) :
    form (reciprocalPower p) a-form (reciprocalPower p) x= -(p:ℚ)*shift a x := by
  have he := newton_first (L:=negativeRoots a) (M:=negativeRoots x) pos
    (fun j hj lt => by
      rw [neg_moment,neg_moment,N_powers (ha.trans hx.symm) e _ hj (lt.trans_eq ha.symm)])
  have last (c : Row) (hc : c.card=p) :
      (elementary (negativeRoots c)).coeff p=(monicRow c).coeff 0 := by
    have eq := reverse_coeff (negativeRoots c) p (by simp [negativeRoots,hc])
    rw [negative_product,show (negativeRoots c).card=p from (Multiset.card_map _ _).trans hc,
      Nat.sub_self] at eq
    exact eq.symm
  have sign : (-1:ℚ)^(p-1)*(-1:ℚ)^p= -1 := by
    rw [←pow_add,show p-1+p=2*(p-1)+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [last a ha,last x hx,neg_moment,neg_moment,←mul_sub,←mul_assoc,sign] at he
  rw [shift]
  linear_combination he

lemma size_positive_diff {a c : Row} (ne : N a≠N c) :
    0<(monicRow a-monicRow c).natDegree := by
  by_contra! h
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [coeff_sub,map_sub] at e
  exact ne (by unfold N; linear_combination e)

lemma size_below_diff {a c : Row} {p : ℕ} (ha : a.card=p) (hc : c.card=p) (ne : N a≠N c) :
    (monicRow a-monicRow c).natDegree<p := by
  have hd := size_positive_diff ne
  have hu := sub_degree ((monicRow_degree a).trans ha).le ((monicRow_degree c).trans hc).le
  rcases eq_or_lt_of_le hu with he|he
  · have top (r : Row) (hr : r.card=p) : (monicRow r).coeff p=1 := by
      have h := (monicRow_monic r).coeff_natDegree
      rwa [monicRow_degree,hr] at h
    have hz : monicRow a-monicRow c≠0 := by
      intro h; rw [h,natDegree_zero] at hd; omega
    have := mem_support_iff.mp (natDegree_mem_support_of_ne_zero hz)
    rw [he,coeff_sub,top a ha,top c hc,sub_self] at this
    exact False.elim (this rfl)
  · exact he

lemma distinct_record {a b c x y z : Row} {p : ℕ} (pos : 0<p)
    (ha : a.card=p) (hb : b.card=p) (hz : z.card=p)
    (agg : a+b+c=x+y+z) (ax : N a=N x) (by' : N b=N y)
    (sep : ∀ i∈({a,b} : Side), ∀ j∈({x,y} : Side), i≠j) : N a≠N b := by
  intro same
  have h : a+b ≤ z := by
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases he : i ∈ a+b
    · obtain ⟨r,hr,hi⟩ : ∃ r ∈ ({a,b} : Side), i ∈ r := by
        rcases Multiset.mem_add.mp he with hm|hm
        · exact ⟨a,by simp,hm⟩
        · exact ⟨b,by simp,hm⟩
      have hh : N r=N a := by
        rcases (show r=a ∨ r=b by simpa using hr) with rfl|rfl
        · rfl
        · exact same.symm
      have hn : i∉x := fun h => sep r hr x (by simp) (shared_root (hh.trans ax) hi h)
      have hm : i∉y := fun h => sep r hr y (by simp)
        (shared_root (hh.trans (same.trans by')) hi h)
      have e := congrArg (Multiset.count i) agg
      rw [Multiset.count_add i (a+b) c,Multiset.count_add i (x+y) z,Multiset.count_add i x y,
        Multiset.count_eq_zero.mpr hn,Multiset.count_eq_zero.mpr hm] at e
      omega
    · rw [Multiset.count_eq_zero.mpr he]; exact Nat.zero_le _
  have le := Multiset.card_le_card h
  rw [Multiset.card_add,ha,hb,hz] at le
  omega

variable {a b c x y z : Row} {p : ℕ}

lemma ThreeData.different (e : ThreeData p a b c x y z) : N a≠N c ∧ N b≠N c := by
  have hx := e.ru x (by simp [three])
  have hy := e.ru y (by simp [three])
  have ha := e.rw a (by simp [three])
  have hb := e.rw b (by simp [three])
  have hc := e.rw c (by simp [three])
  constructor
  · refine distinct_record (c:=b) e.pos ha hc hy ?_ e.ax e.cz ?_
    · rw [add_right_comm a,add_right_comm x,e.agg]
    · intro i hi j hj he
      simp at hi hj
      exact e.sep i (by simp [three]; tauto) (by rw [he]; simp [three]; tauto)
  · refine distinct_record (c:=a) e.pos hb hc hx ?_ e.by' e.cz ?_
    · rw [add_comm _ a,←add_assoc,add_comm _ x,←add_assoc,e.agg]
    · intro i hi j hj he
      simp at hi hj
      exact e.sep i (by simp [three]; tauto) (by rw [he]; simp [three]; tauto)

end D7.RowRec
