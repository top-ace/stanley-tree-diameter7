import D7.StateSizeRead
import D7.PowerColumns

/-! # The remaining monic and proportional records -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk State
open RowRec (N merge group form curve)

abbrev Rows := Multiset Row
def dark (s t : Side) := zeroRows s+zeroRows t

structure Records (a b : ℕ) (A B : Rows) : Prop where
  lo : 0<a
  lt : a<b
  valid : ∀ c ∈ A+B, validRow c
  monic : A.map N=B.map N
  ratios : A.map (collapsed a b)=B.map (collapsed a b)
  total : A.sum=B.sum

variable {s t u v : Side} {a b p : ℕ} {A B : Rows}

lemma records (m : Singular s t u v) (d : direct t=direct v) (f : positive t=positive v)
    (ne : Trunk.leaves s≠Trunk.leaves t) :
    ∃ a b, Records a b (dark s t) (dark u v) := by
  have h := m.labels
  have e : Trunk.leaves u∈({Trunk.leaves s,Trunk.leaves t}:Row) := by rw [h];simp
  have g : Trunk.leaves v∈({Trunk.leaves s,Trunk.leaves t}:Row) := by rw [h];simp
  have pos : ∀ c ∈ dark s t+dark u v, validRow c :=
    fun c hc => (Multiset.mem_add.mp hc).elim (valid_joint s t c) (valid_joint u v c)
  have k : unpadded t=unpadded v := by rw [unpadded,unpadded,f]
  have z : (dark s t).sum=(dark u v).sum := by
    have b := m.terminal_sum
    rw [k,d] at b
    rw [dark,dark,Multiset.sum_add,Multiset.sum_add]
    exact add_right_cancel b
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,_,Nat.pos_of_ne_zero m.lit.1,l,pos,m.dark_monic d k,
      collapsed_rows m.compare m.lit _ _ (.inl rfl) (.inr rfl) (by simpa using e)
        (by simpa using g),z⟩
  exact ⟨_,_,Nat.pos_of_ne_zero m.lit.2,l,pos,m.dark_monic d k,
    collapsed_rows m.compare m.lit _ _ (.inr rfl) (.inl rfl)
      (by simpa [or_comm] using e) (by simpa [or_comm] using g),z⟩

lemma Records.reduce (e : Records a b A B) : Records a b (A-B) (B-A) := by
  refine ⟨e.lo,e.lt,residual_valid e.valid,RowRec.cancel_records e.monic,
    RowRec.cancel_records e.ratios,?_⟩
  have k := congrArg Multiset.sum (Multiset.sub_add_inter A B)
  have j := congrArg Multiset.sum (Multiset.sub_add_inter B A)
  rw [Multiset.sum_add,e.total] at k
  rw [Multiset.sum_add,Multiset.inter_comm] at j
  exact add_right_cancel (k.trans j.symm)

lemma Records.flip (e : Records a b A B) : Records a b B A :=
  ⟨e.lo,e.lt,by rw [add_comm];exact e.valid,e.monic.symm,e.ratios.symm,e.total.symm⟩

lemma remain_size {c : Row} (hc : c∈(A-B)+(B-A)) :
    group A c.card ≠ group B c.card := by
  intro eq
  have h := congrArg (Multiset.count c) eq
  simp only [group,Multiset.count_filter,ite_true] at h
  rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,
    Multiset.count_sub,Multiset.count_sub] at hc
  omega

lemma remove_equal (e : A-B=B-A) : A=B := by
  refine (Multiset.sub_add_inter A B).symm.trans (Eq.trans ?_ (Multiset.sub_add_inter B A))
  rw [e,Multiset.inter_comm]

end D7.Quiet
