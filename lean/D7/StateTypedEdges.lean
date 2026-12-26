import D7.StateTypedJet

/-!
# The encoded edge table of a wholly positive core

The test at z=1 is constant per edge, so comparing the already
known edge counts supplies the one specialization excluded from
the transverse calculation. Then the separating degree probe
recovers the full encoded multiset.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (m : ℕ) {s t u w : Side}

lemma free_terminals (hs : freeSide s) :
    terminals s = direct s + ((positive s).map Prod.snd).sum := by
  rw [terminals,tip_split,hs.2,Multiset.sum_zero,zero_add]

lemma encoded_card (hs : freeSide s) :
    (encodedSide m s).card = (terminals s).card + (children s).card := by
  have hw : widths s=0 := by simp [widths,hs.2]
  rw [encodedSide,Multiset.card_add,Multiset.card_map,free_terminals hs,Multiset.card_add,
    zero_child_count,hw,Multiset.card_zero,zero_add]
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_add,Multiset.card_cons] at *
    rw [encodedBranch,Multiset.card_cons,Multiset.card_map]
    omega

lemma encoded_size (hs : freeSide s) (ht : freeSide t) :
    (encodedEdges m s t).card = exponent s + exponent t + 1 := by
  rw [encodedEdges,Multiset.card_cons,Multiset.card_add,encoded_card m hs,encoded_card m ht,
    exponent_eq,exponent_eq]

lemma score_one (x : ℚ) (s : EdgeList) :
    edgeSum x 1 s = (s.card:ℚ) * (x/(1+x) * (x/(1+x))) := by
  unfold edgeSum edgeScore chance
  simp [Multiset.map_const']

theorem encoded_eq (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) :
    encodedEdges m s t = encodedEdges m u w := by
  apply edgeSum_injective (encoded_ordered _ _ _) (encoded_ordered _ _ _)
  intro x z hx hz
  by_cases h : z=1
  · rw [h,score_one,score_one,encoded_size m hs ht,encoded_size m hu hw,exponent_total e]
  exact encoded_variation m e hs ht hu hw hx hz h

def retainEnds (p : Ends) : Multiset ℕ :=
  if m ≤ p.1 ∧ m ≤ p.2 then {p.1,p.2} else 0

def endpoints (l : EdgeList) := (l.map (retainEnds m)).sum

lemma retain_high {i j : ℕ} (hi : m ≤ i) (hj : m ≤ j) :
    retainEnds m (ends i j) = {i,j} := by
  by_cases h : i ≤ j
  · simp [retainEnds,ends,h,hi,hj]
  simp [retainEnds,ends,h,hj,hi]
  exact Multiset.cons_swap _ _ 0

lemma retain_low {i j : ℕ} (hj : j < m) : retainEnds m (ends i j) = 0 := by
  by_cases h : i ≤ j <;> simp [retainEnds,ends,h,hj.not_ge]

lemma retain_terms (i : ℕ) {c : Row} (h : ∀ j ∈ c, j < m) :
    endpoints m (c.map (ends i)) = 0 := by
  apply Multiset.sum_eq_zero
  intro g hg
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hg
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact retain_low m (h j hj)

lemma encoded_high {p : Kind} (hp : 0 < p.1) : m ≤ encodeType m p := by
  unfold encodeType
  exact (Nat.le_mul_of_pos_right m hp).trans (Nat.le_add_right _ _)

lemma endpoints_add (l k : EdgeList) :
    endpoints m (l+k) = endpoints m l + endpoints m k := by simp [endpoints]

lemma endpoints_cons (i j : ℕ) (l : EdgeList) :
    endpoints m (ends i j ::ₘ l) = retainEnds m (ends i j) + endpoints m l := by
  simp [endpoints]

lemma retain_children (i : ℕ) (hi : m ≤ i) (l : Multiset Tag)
    (h : ∀ p ∈ l, 0 < p.2.card ∧ ∀ j ∈ p.2, j < m) :
    endpoints m (l.map (encodedBranch m i)).sum =
      Multiset.replicate l.card i + (l.map childType).map (encodeType m) := by
  induction l using Multiset.induction_on with
  | empty => simp [endpoints]
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self _ _)
    have hn : m ≤ encodeType m (childType p) := encoded_high m hp.1
    rw [Multiset.map_cons,Multiset.sum_cons,endpoints_add,encodedBranch,
      endpoints_cons,retain_high m hi hn,retain_terms m _ hp.2,
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)),Multiset.card_cons,
      Multiset.replicate_succ,Multiset.map_cons,Multiset.map_cons,
      add_zero,←Multiset.singleton_add,←Multiset.singleton_add,
      show ({i,encodeType m (childType p)} : Row) = {i}+{encodeType m (childType p)} from
        (Multiset.singleton_add _ _).symm]
    ac_rfl

end D7.State

