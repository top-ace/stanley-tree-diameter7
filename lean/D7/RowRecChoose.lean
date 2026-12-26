import D7.RowRecLex

/-! # Choosing the first two labels of a least input monomial -/

noncomputable section
open scoped Classical
namespace D7.RowRec

variable {S : Finset ℕ} {n : ℕ}

lemma tail_exists (c : Row) (len : c.card=n) (mem : ∀ i∈c, i∈S) :
    ∃ t : Fin n → S, tailBag t=c := by
  have e : n=c.toList.length := by simpa using len.symm
  subst n
  rw [show c.card=c.toList.length by simp]
  let t := fun i : Fin c.toList.length => (⟨c.toList.get i,
    mem _ (Multiset.mem_toList.mp (List.get_mem _ _))⟩ : S)
  refine ⟨t,?_⟩
  change (↑(List.ofFn c.toList.get) : Row)=c
  rw [List.ofFn_get,Multiset.coe_toList]

lemma min_decompose {c : Row} (pos : 0<c.card) :
    ∃ i d, c=i ::ₘ d ∧ ∀ j∈c, i≤j := by
  obtain ⟨i,hi,least⟩ := Multiset.exists_min_image id (Multiset.card_pos.mp pos)
  obtain ⟨d,hd⟩ := Multiset.exists_cons_of_mem hi
  exact ⟨i,d,hd,least⟩

lemma ordered_word (c : Row) (card : c.card=n+2) (cover : ∀ i∈c, i∈S) :
    ∃ a : Selection S n, word a=c ∧ (∀ k∈c, a.1.val≤k) ∧
      ∀ k∈a.2.1.val ::ₘ tailBag a.2.2, a.2.1.val≤k := by
  obtain ⟨i,d,rfl,hi⟩ := min_decompose (c:=c) (by omega)
  rw [Multiset.card_cons] at card
  obtain ⟨j,e,rfl,hj⟩ := min_decompose (c:=d) (by omega)
  rw [Multiset.card_cons] at card
  obtain ⟨t,ht⟩ := tail_exists (S:=S) (n:=n) e (by omega)
    (fun k hk => cover k (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hk)))
  refine ⟨(⟨i,cover i (by simp)⟩,⟨j,cover j (by simp)⟩,t),?_,hi,?_⟩
  · simp only [word,ht]
  · simpa only [ht] using hj

lemma ordered_labels {c d : Row} {i : ℕ} (hc : ∀ k∈c, i≤k)
    (le : score c≤score d) : ∀ k∈d, i≤k := by
  intro k hk
  obtain ⟨a,ha,min⟩ := Multiset.exists_min_image id
    (show d≠0 by rintro rfl; simp at hk)
  by_contra! lt
  exact (not_lt_of_ge le) (minimum_order ha min hc ((min k hk).trans_lt lt))

lemma ordered_pair {i j r s : ℕ} {c d : Row} (hi : 2 ≤ i)
    (first : ∀ k∈i ::ₘ j ::ₘ c, i≤k) (next : ∀ k∈j ::ₘ c, j≤k)
    (le : score (i ::ₘ j ::ₘ c)≤score (r ::ₘ s ::ₘ d)) (hrs : r≤s) :
    correctionVec i j≤correctionVec r s := by
  have hir := ordered_labels first le r (by simp)
  rcases eq_or_lt_of_le hir with rfl|lt
  · rw [score_cons,score_cons i (s ::ₘ d),add_le_add_iff_left] at le
    have hjs := ordered_labels next le s (by simp)
    rcases eq_or_lt_of_le hjs with rfl|lt
    · exact le_rfl
    · exact (vec_second hi lt).le
  · exact (vec_first hi (first j (by simp)) hrs lt).le

def output (a : Selection S n) :=
  score (word a)+correctionVec a.1.val a.2.1.val

lemma ordered_effect {a b : Selection (large S) n} (first : ∀ k∈word a, a.1.val≤k)
    (next : ∀ k∈a.2.1.val ::ₘ tailBag a.2.2, a.2.1.val≤k)
    (le : score (word a)≤score (word b)) :
    correctionVec a.1.val a.2.1.val≤correctionVec b.1.val b.2.1.val := by
  have hi := (Finset.mem_filter.mp a.1.property).2
  rcases le_total b.1.val b.2.1.val with h|h
  · exact ordered_pair hi first next le h
  · rw [vec_symm b.1.val]
    rw [word,word,Multiset.cons_swap b.1.val] at le
    exact ordered_pair hi first next le h

lemma preferred (S : Finset ℕ) (n : ℕ) (f : Row → ℚ)
    (ne : ∃ c, c.card=n+2 ∧ (∀ i∈c, i∈large S) ∧ f c≠0) :
    ∃ a : Selection (large S) n, f (word a)≠0 ∧
      ∀ b : Selection (large S) n, f (word b)≠0 → output a=output b → word a=word b := by
  obtain ⟨c,hc,cover,hf⟩ := ne
  obtain ⟨u,hu,_⟩ := ordered_word c hc cover
  let T := Finset.univ.filter (fun a : Selection (large S) n => f (word a)≠0)
  have ht : u∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hu]⟩
  obtain ⟨v,hv,best⟩ := T.exists_min_image (fun a => score (word a)) ⟨u,ht⟩
  obtain ⟨a,ha,h₁,h₂⟩ := ordered_word (word v) (word_card v) (word_mem v)
  refine ⟨a,by rw [ha]; exact (Finset.mem_filter.mp hv).2,?_⟩
  intro b hb he
  have le : score (word a)≤score (word b) := by
    rw [ha]
    exact best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  rw [←ha] at h₁
  apply score_injective
  exact le.antisymm (le_of_not_gt (fun lt =>
    (add_lt_add_of_lt_of_le lt (ordered_effect h₁ h₂ le)).ne he))

end D7.RowRec
