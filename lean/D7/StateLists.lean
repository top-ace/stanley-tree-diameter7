import D7.StatePadding

/-!
# Centre terminal lists without their labels

On the regular locus the unpadded packet, the padded monic row and
the recovered zero-row multiset determine the two direct terminal
lists up to interchange. The remaining rows are the positive children
with the original-leaf label temporarily forgotten.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N)

def directPair (s t : Side) := ({direct s} + {direct t} : Multiset Row)
def monicPair (s t : Side) := ({N (centralRow s)} + {N (centralRow t)} : Multiset Uni)

variable {s t u w : Side}

lemma padding_pair (m : Match s t u w) :
    monicPair s t + (directPair u w).map padded = monicPair u w + (directPair s t).map padded := by
  have aux {a b c d : Side} (ha : Alive a) (hb : Alive b)
      (e : matchedSide a c) (f : matchedSide b d) :
      monicPair a b + (directPair c d).map padded =
        monicPair c d + (directPair a b).map padded := by
    simp only [monicPair,directPair,Multiset.map_add,Multiset.map_singleton]
    rw [add_add_add_comm,add_add_add_comm ({N (centralRow c)} : Multiset Uni) {N (centralRow d)}]
    simp only [Multiset.singleton_add]
    exact congrArg₂ (· + ·) (one_padding ha e) (one_padding hb f)
  rcases branching_centres m with ⟨e,f⟩|⟨e,f⟩
  · exact aux m.left m.right e f
  have h := aux m.left m.right e f
  rw [show monicPair w u = monicPair u w from add_comm _ _,
    show directPair w u = directPair u w from add_comm _ _] at h
  exact h

lemma monic_part (s t : Side) :
    (rows s + rows t).map N = (zeroRows s + zeroRows t).map N +
      (monicPair s t + (unpadded s + unpadded t).map N) := by
  simp only [rows_split,Multiset.map_add,Multiset.map_singleton,monicPair]
  ac_rfl

lemma direct_part (s t : Side) :
    (packet s + packet t).map Prod.snd = directPair s t + (unpadded s + unpadded t) := by
  rw [Multiset.map_add,packet_sum,packet_sum,directPair,add_add_add_comm]

lemma cancel_padding {a b c d : Multiset Row} {p q : Multiset Uni}
    (h : a+c=b+d) (k : p+c.map N=q+d.map N)
    (e : p+b.map padded=q+a.map padded) : a=b := by
  have u := congrArg (Multiset.map N) h
  rw [Multiset.map_add,Multiset.map_add] at u
  apply padding_injective
  apply add_left_cancel (a:=q+c.map N)
  calc
    _ = (q+a.map padded)+(c.map N+b.map N) := by ac_rfl
    _ = (p+c.map N)+(b.map padded+b.map N) := by rw [←e]; ac_rfl
    _ = (q+b.map padded)+(b.map N+d.map N) := by rw [k]; ac_rfl
    _ = _ := by rw [←u]; ac_rfl

theorem regular_lists (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    directPair s t = directPair u w ∧ unpadded s + unpadded t = unpadded u + unpadded w := by
  have e := congrArg (Multiset.map Prod.snd) (positive_packets m h hs ht)
  rw [direct_part,direct_part] at e
  have k := monic_rows m
  rw [monic_part,monic_part,regular_zero_rows m h hs ht] at k
  have r := cancel_padding e (add_left_cancel k) (padding_pair m)
  rw [r] at e
  exact ⟨r,add_left_cancel e⟩

end D7.State

