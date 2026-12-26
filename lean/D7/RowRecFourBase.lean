import D7.RowRecHigh

/-!
# Four residual pairs: choosing a label

With no common row, every used label occurs in exactly two rows on each
side. Choose a label with unequal positive entries if there is one.
This replaces the ordering of a separating functional.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def four (a b c d : Row) : Side := a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0

def balanced (W : Side) : Prop :=
  ∀ a∈W, ∀ b∈W, ∀ i∈a, i∈b → a.count i=b.count i

structure FourData (p : ℕ) (W U : Side) : Prop where
  card : W.card=4
  rw : rowsOf p W
  ru : rowsOf p U
  same : W.map N=U.map N
  low : Below W U 3
  separate : ∀ c∈W, c∉U

variable {W U : Side} {p : ℕ}

lemma FourData.exact (e : FourData p W U) {a : Row} (ha : a∈W) {i : ℕ} (hi : i∈a) :
    (hits W i).card=2 ∧ (hits U i).card=2 := by
  have high : 2≤(hits W i).card := by
    by_contra! bad
    exact e.separate a ha (e.low.hit_common (by omega) ha hi)
  have right : 2≤(hits U i).card := by
    by_contra! bad
    have same := congrArg Multiset.card (e.low.symm.sparse (a:=i) (by omega))
    rw [mult_card,mult_card] at same
    omega
  have le := disjoint_hits e.same e.separate i
  have hc := e.card
  omega

lemma FourData.choose (e : FourData p W U) (hp : 0<p) :
    ∃ a b c d i, W=four a b c d ∧ i∈a ∧ i∈b ∧ (a.count i=b.count i → balanced W) := by
  have hw := e.card
  by_cases ht : balanced W
  · obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0<W.card))
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0<a.card by rw [e.rw a ha]; exact hp))
    have he := (e.exact ha hi).1
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem ha
    rw [hV,hits_cons,ite_eq_left hi] at he
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0<(hits V i).card by omega))
    obtain ⟨hb',hi'⟩ := hits_mem.mp hb
    obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hb'
    rw [hV,hR,Multiset.card_cons,Multiset.card_cons] at hw
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (show R.card=2 by omega)
    exact ⟨a,b,c,d,i,by rw [hV,hR]; rfl,hi,hi',fun _ => ht⟩
  · unfold balanced at ht
    push Not at ht
    obtain ⟨a,ha,b,hb,i,hi,hj,ne⟩ := ht
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem ha
    rw [hV,Multiset.mem_cons] at hb
    have hne : b≠a := fun h => ne (by rw [h])
    obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem (hb.resolve_left hne)
    rw [hV,hR,Multiset.card_cons,Multiset.card_cons] at hw
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (show R.card=2 by omega)
    exact ⟨a,b,c,d,i,by rw [hV,hR]; rfl,hi,hj,fun h => False.elim (ne h)⟩

lemma extract_record {a : Row} (h : (a ::ₘ W).map N = U.map N) :
    ∃ b V, U=b ::ₘ V ∧ N a=N b ∧ W.map N=V.map N := by
  have hm : N a ∈ U.map N := by rw [←h]; simp
  obtain ⟨b,hb,hN⟩ := Multiset.mem_map.mp hm
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.map_cons,Multiset.map_cons,hN,Multiset.cons_inj_right] at h
  exact ⟨b,V,rfl,hN.symm,h⟩

lemma match_four {a b c d : Row} (same : (four a b c d).map N=U.map N) :
    ∃ r s t u, U=four r s t u ∧ N a=N r ∧ N b=N s ∧ N c=N t ∧ N d=N u := by
  obtain ⟨r,P,rfl,ar,hP⟩ := extract_record same
  obtain ⟨s,Q,rfl,bs,hQ⟩ := extract_record hP
  obtain ⟨t,R,rfl,ct,hR⟩ := extract_record hQ
  obtain ⟨u,S,rfl,du,hS⟩ := extract_record hR
  have h := map_card hS
  rw [Multiset.card_zero] at h
  rw [Multiset.card_eq_zero.mp h.symm]
  exact ⟨r,s,t,u,rfl,ar,bs,ct,du⟩

lemma pair_power {a b c d : ℚ} (sum : a+b=c+d) (sq : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (a-c)*(a-d)=0 := by
    linear_combination (a-b-c-d)/2*sum + sq/2
  rcases mul_eq_zero.mp h with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end D7.RowRec
