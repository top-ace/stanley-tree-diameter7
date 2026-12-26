import D7.ZeroPairDecode

/-!
# Descent on the encoded parent degree

Every lowered edge has strictly smaller maximum endpoint than the
corresponding high edge. The largest remaining high edge therefore
has the same multiplicity in both tables. Removing it also removes
its lower image and yields equality by induction.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

lemma strict_image_eq {α : Type} [DecidableEq α] (h : α → ℕ) (f : α → α)
    {l k : Multiset α} (low : ∀ a ∈ l+k, h (f a)<h a)
    (e : l+k.map f=k+l.map f) : l=k := by
  induction l using Multiset.strongInductionOn generalizing k with
  | _ l ih =>
    by_cases hen : l+k=0
    · have r := congrArg Multiset.card hen
      rw [Multiset.card_add,Multiset.card_zero] at r
      rw [Multiset.card_eq_zero.mp (show l.card=0 by omega),
        Multiset.card_eq_zero.mp (show k.card=0 by omega)]
    obtain ⟨a,ha,top⟩ := Multiset.exists_max_image h hen
    have hn : a ∉ l.map f + k.map f := by
      rw [←Multiset.map_add]
      intro hm
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hm
      exact (low b hb).not_ge (top b hb)
    rw [Multiset.mem_add,not_or] at hn
    have c := congrArg (Multiset.count a) e
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr hn.1,
      Multiset.count_eq_zero.mpr hn.2,add_zero,add_zero] at c
    have both : a ∈ l ∧ a ∈ k := by
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,c,or_self] at ha
      rw [←Multiset.count_pos,←Multiset.count_pos,c,and_self]
      exact ha
    obtain ⟨l',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem both.2
    simp only [Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,
      Multiset.cons_inj_right] at e
    rw [Multiset.cons_add,Multiset.add_cons] at low
    refine congrArg (a ::ₘ ·) (ih l' (Multiset.lt_cons_self _ _) ?_ e)
    exact fun b hb => low b (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hb))

def parentDown (m : ℕ) (e : Ends) := ends (e.2-m) e.1

def unpackEdge (m : ℕ) (e : Ends) : Kind × ℕ := ((e.2 / m, e.2 % m),e.1)

variable {m : ℕ} {l k : TypedTable}

lemma packed_high (hl : Packed m l) {e : Kind × ℕ} (he : e ∈ l) :
    encodeEdge m e = (e.2,encodeType m e.1) := by
  have ht := (hl e he).2.2.trans_le (parent_large (hl e he).1 m)
  simp [encodeEdge,ends,ht.not_ge]

lemma packed_low (hl : Packed m l) {e : Kind × ℕ} (he : e ∈ l) :
    (parentDown m (encodeEdge m e)).2 < (encodeEdge m e).2 := by
  have hh := (hl e he).2.2
  have hp := parent_large (hl e he).1 m
  rw [packed_high hl he,parentDown,ends]
  split <;> simp only <;> omega

lemma pack_split (hl : Packed m l) :
    (l.map (encodeEdge m)).map (parentDown m) = l.map (lowerEdge m) := by
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e he
  rw [Function.comp_apply,packed_high hl he]
  rfl

lemma unpack_table (hl : Packed m l) : (l.map (encodeEdge m)).map (unpackEdge m) = l := by
  rw [Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  apply Multiset.map_congr rfl
  intro e he
  have h := (hl e he).2.1
  have hm : 0<m := by omega
  rw [Function.comp_apply,packed_high hl he,unpackEdge,encodeType]
  simp only [add_comm (m*_),Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt h,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,id_eq,Prod.mk.eta]

theorem packed_injective (hl : Packed m l) (hk : Packed m k)
    (e : l.map (encodeEdge m) + k.map (lowerEdge m) =
      k.map (encodeEdge m) + l.map (lowerEdge m)) : l=k := by
  rw [←pack_split hk,←pack_split hl] at e
  have h : ∀ a ∈ l.map (encodeEdge m) + k.map (encodeEdge m), (parentDown m a).2 < a.2 := by
    intro a ha
    rcases Multiset.mem_add.mp ha with ha|ha
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact packed_low hl hb
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    exact packed_low hk hb
  have q := strict_image_eq Prod.snd (parentDown m) h e
  rw [←unpack_table hl,←unpack_table hk,q]

end D7.Zero
