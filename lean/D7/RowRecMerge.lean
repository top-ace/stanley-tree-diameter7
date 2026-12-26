import D7.RowRecPair

/-!
# A merger of two labels

After cancelling common rows, choose a row of least reciprocal sum.
Either that row or its partner with the same N omits the larger label.
Unmerging that row on the opposite side must strictly decrease its sum.
This uses neither a choice of bijections nor a constructed alternating cycle.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def merge (a b : ℕ) (c : Row) : Row := c.map (fun i => if i=b then a else i)

lemma merge_unchanged {b : ℕ} {c : Row} (a : ℕ) (h : b ∉ c) : merge a b c = c := by
  unfold merge
  apply (Multiset.map_congr rfl _).trans (Multiset.map_id' c)
  intro i hi
  exact ite_eq_right (fun e : i=b => h (e ▸ hi))

lemma weight_cons (i : ℕ) (c : Row) :
    weight (i ::ₘ c) = reciprocal i + weight c := by
  simp [weight]

lemma merge_weight (a b : ℕ) (c : Row) :
    weight (merge a b c) = weight c + (c.count b : ℚ) * (reciprocal a - reciprocal b) := by
  induction c using Multiset.induction_on with
  | empty => simp [merge,weight]
  | cons i c ih =>
    rw [merge,Multiset.map_cons,←merge,weight_cons,weight_cons,ih,Multiset.count_cons]
    by_cases he : i=b
    · simp [he]
      ring
    · simp [he,Ne.symm he]
      ring

lemma smaller {a b : ℕ} (ha : 0<a) (hb : a<b) {c d : Row} (hn : c ≠ d)
    (he : merge a b c = merge a b d) (hc : b ∉ c) : weight d < weight c := by
  rw [merge_unchanged _ hc] at he
  have hd : b ∈ d := by
    by_contra h
    rw [merge_unchanged _ h] at he
    exact hn he
  rw [he,merge_weight]
  refine lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr hd)) ?_)
  apply sub_pos.mpr
  exact (inv_lt_inv₀ (Nat.cast_pos.mpr (ha.trans hb)) (Nat.cast_pos.mpr ha)).mpr
    (Nat.cast_lt.mpr hb)

lemma cancel_records {α : Type*} {A B : Side} {f : Row → α}
    (h : A.map f=B.map f) : (A-B).map f=(B-A).map f := by
  apply add_right_cancel (b:=(A∩B).map f)
  rw [←Multiset.map_add,←Multiset.map_add,Multiset.sub_add_inter,
    Multiset.inter_comm,Multiset.sub_add_inter,h]

lemma no_common {A B : Side} {c : Row} (h : c ∈ A-B) : c ∉ B-A := by
  intro e
  have hc := Multiset.count_pos.mpr h
  have hd := Multiset.count_pos.mpr e
  rw [Multiset.count_sub] at hc hd
  omega

lemma partner {α : Type*} {A B : Side} {f : Row → α}
    (h : A.map f = B.map f) {c : Row} (hc : c ∈ (A-B)+(B-A)) :
    ∃ d ∈ (A-B)+(B-A), c ≠ d ∧ f c = f d := by
  have one {U V : Side} (e : U.map f = V.map f) (hU : c ∈ U-V) :
      ∃ d ∈ V-U, c ≠ d ∧ f c = f d := by
    have hm : f c ∈ (V-U).map f := by
      rw [←cancel_records e]
      exact Multiset.mem_map.mpr ⟨c,hU,rfl⟩
    obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hm
    exact ⟨d,hd,fun eq => no_common hU (eq.symm ▸ hd),he.symm⟩
  rcases Multiset.mem_add.mp hc with hA|hB
  · obtain ⟨d,hd,ne,he⟩ := one h hA
    exact ⟨d,Multiset.mem_add.mpr (Or.inr hd),ne,he⟩
  · obtain ⟨d,hd,ne,he⟩ := one h.symm hB
    exact ⟨d,Multiset.mem_add.mpr (Or.inl hd),ne,he⟩

lemma residual_nonempty {A B : Side} (ne : A ≠ B) : (A-B)+(B-A) ≠ 0 := by
  intro e
  have ec := congrArg Multiset.card e
  rw [Multiset.card_add,Multiset.card_zero] at ec
  have ea := Multiset.sub_add_inter A B
  have eb := Multiset.sub_add_inter B A
  rw [Multiset.card_eq_zero.mp (show (A-B).card=0 by omega),zero_add] at ea
  rw [Multiset.card_eq_zero.mp (show (B-A).card=0 by omega),zero_add,Multiset.inter_comm] at eb
  exact ne (ea.symm.trans eb)

/-- The two observations are *separate* multisets. No pairing of the
merged records with the deleted-constant records is assumed. -/
theorem merger {a b p : ℕ} (ha : 0<a) (hb : a<b) (hp : 2≤p) {A B : Side}
    (size : ∀ c ∈ A+B, c.card=p) (rows : A.map N=B.map N)
    (merged : A.map (merge a b)=B.map (merge a b)) : A=B := by
  by_contra ne
  let T := (A-B)+(B-A)
  have card (c : Row) (hc : c ∈ T) : c.card=p := by
    apply size
    exact Multiset.mem_of_le (add_le_add (Multiset.sub_le_self _ _) (Multiset.sub_le_self _ _)) hc
  obtain ⟨c,hc,hle⟩ := Multiset.exists_min_image weight (residual_nonempty ne)
  have force (d : Row) (hd : d ∈ T) (eq : weight c=weight d) : b ∈ d := by
    by_contra hm
    obtain ⟨e,he,hne,hg⟩ := partner merged hd
    exact (not_lt_of_ge (hle e he)) (eq.symm ▸ smaller ha hb hne hg hm)
  obtain ⟨d,hd,hne,hn⟩ := partner rows hc
  have eq := weight_eq hn (by rw [card c hc]; exact hp) ((card c hc).trans (card d hd).symm)
  exact hne (shared_root hn (force c hc rfl) (force d hd eq))

end D7.RowRec
