import D7.ZeroFlipLinear

/-!
# Recovery of the active factors before subtraction of the correction

The factor for the side with no positive children absorbs neither an
irreducible zero-row polynomial nor a linear label factor. These tests
recover the entire contribution of the opposite side. The remaining
polynomial is then determined on its own.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

structure Passive (s : Trunk.Side) : Prop where
  empty : positive s = 0
  present : 0 < (zeroRows s).card
  corrected : 1 < (zeroRows s).card ∨ direct s ≠ 0

def passivePart (s : Trunk.Side) := passiveCode (zeroRows s) (direct s)
def activePart (s : Trunk.Side) := rowPack (zeroRows s) (packetLabels s)
def coupledCode (s t : Trunk.Side) := activePart s * passivePart t

lemma packet_positive (s : Trunk.Side) : ∀ i ∈ packetLabels s, 0 < i := by
  intro i hi
  obtain ⟨c,hc,hi⟩ := Lock.mem_sum _ hi
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
  rw [packet,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · exact State.direct_pos s hi
  obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hk
  exact row_pos b i hi

variable {s t u v : Trunk.Side}

lemma passive_exclude (ht : Passive t) {c : Row} (hc : validRow c) :
    ¬ crest c ∣ passivePart t :=
  crest_not_passive hc (fun _ h => valid_zero h) ht.present (fun _ h => State.direct_pos t h)
    ht.corrected

lemma crest_with_passive {l k : Multiset Row} (a b : Multiset Uni)
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c) (hv : Passive v)
    (he : crests l * RowRec.product a * passivePart t =
      crests k * RowRec.product b * passivePart v) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons c l ih =>
    have h := hl c (Multiset.mem_cons_self ..)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests k * RowRec.product b * passivePart v := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc,mul_assoc]
      exact dvd_mul_right _ _
    have ht := (p.dvd_or_dvd hd).resolve_right (passive_exclude hv h)
    have hm := crest_hit h hk ((p.dvd_or_dvd ht).resolve_right (crest_not_linear h _))
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    have hnext := mul_left_cancel₀ p.ne_zero he
    rw [←mul_assoc,←mul_assoc] at hnext
    exact Multiset.cons_le_cons c (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) hnext)

lemma active_extracted (ht : Passive t) (hv : Passive v) (e : coupledCode s t = coupledCode u v) :
    zeroRows s = zeroRows u ∧ packetLabels s = packetLabels u ∧ passivePart t = passivePart v := by
  unfold coupledCode activePart rowPack at e
  have h (s : Trunk.Side) : ∀ c ∈ zeroRows s, validRow c := fun _ hc => valid_zero hc
  have eq := le_antisymm (crest_with_passive _ _ (h s) (h u) hv e)
    (crest_with_passive _ _ (h u) (h s) ht e.symm)
  rw [eq,mul_assoc,mul_assoc] at e
  have el := mul_left_cancel₀ (crests_monic _).ne_zero e
  have hl := le_antisymm (labels_compare_passive (packet_positive s) (h v) hv.present el)
    (labels_compare_passive (packet_positive u) (h t) ht.present el.symm)
  rw [hl] at el
  exact ⟨eq,hl,mul_left_cancel₀ (RowRec.product_monic _).ne_zero el⟩

lemma passive_extracted (h : passivePart t = passivePart v) (es : widths t = widths v)
    (ha : (direct t).card = (direct v).card) :
    zeroRows t = zeroRows v ∧ direct t = direct v := by
  have hr := congrArg Multiset.card es
  rw [zero_widths,zero_widths] at hr
  have hm : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum es
  rw [passivePart,passivePart,passiveCode,passiveCode,hr,hm,ha] at h
  have e := add_right_cancel h
  unfold rowPack at e
  have k (s : Trunk.Side) : ∀ c ∈ zeroRows s, validRow c := fun _ hc => valid_zero hc
  have he := le_antisymm (crest_compare_linear _ _ (k t) (k v) e)
    (crest_compare_linear _ _ (k v) (k t) e.symm)
  rw [he] at e
  have eq := RowRec.product_injective (mul_left_cancel₀ (crests_monic _).ne_zero e)
  refine ⟨he,Multiset.map_injective (f:=fun i : ℕ => (1+X : Uni)^i) ?_ eq⟩
  intro i j h
  have H := congrArg (fun p : Uni => p.coeff 1) h
  simpa [coeff_one_add_X_pow] using H

end D7.Zero
