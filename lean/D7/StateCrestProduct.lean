import D7.StateMass

/-!
# From equal cut tables to equal products of the irreducible factors

The terminal-label variable is 1+D, and the x variable is 1/T.
Clearing a factor D T^(p+1) at every zero child depends only on
its size, already known from the type list.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma regular_product {s t : Side} (hs : 0 < effective s) (ht : 0 < effective t)
    (x z a : ℚ) :
    flipped x z a 0 s * flipped x z a 0 t =
      (positiveMass x z s * positiveMass x z t) *
        terminalMass x z (packet s + packet t) * darkFactors x z a (zeroRows s + zeroRows t) := by
  rw [flipped_regular _ _ _ hs,flipped_regular _ _ _ ht,terminalMass,terminalMass,terminalMass,
    darkFactors,darkFactors,darkFactors,Multiset.map_add,Multiset.map_add,
    Multiset.prod_add,Multiset.prod_add]
  ring

theorem darkFactors_eq (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (x z a : ℚ) (hx : 0 < x) (hz : 0 < z) (ha : (z-1)*a=1+x) :
    darkFactors x z a (zeroRows s + zeroRows t) = darkFactors x z a (zeroRows u + zeroRows w) := by
  obtain ⟨hu,hw⟩ := (effective_iff m h).mp ⟨hs,ht⟩
  have e := high_product m h x z a ha
  rw [regular_product hs ht,regular_product hu hw,positiveMass_eq _ _ m h,
    positive_packets m h hs ht] at e
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (positiveMass_pos x z hx hz u).ne'
    (positiveMass_pos x z hx hz w).ne') (terminalMass_pos x z hx hz _).ne') e

lemma powers_sample (d v : ℚ) (c : Row) :
    atPair d v (RowRec.product (powers c)) = (c.map fun i => v + (1+d)^i).prod := by
  have e (p : Uni) : atPair d v (C p) = eval d p := eval₂_C _ _
  have f : atPair d v X = v := eval₂_X _ _
  simp [RowRec.product,powers,map_multiset_prod,Multiset.map_map,e,f]

lemma clear_terminals {v : ℚ} (hv : 0 < v) (z : ℚ) (c : Row) :
    (c.map fun i => v+z^i).prod = v^c.card * terminalProd v⁻¹ z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons i c ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ,terminalProd,
      terminalProd,Multiset.map_cons,Multiset.prod_cons]
    field_simp

lemma crest_sample {v : ℚ} (hv : 0 < v) {d : ℚ} (hd : 0 < d) (c : Row) :
    atPair d v (crest c) = (d*v^(c.card+1)) *
      darkMass v⁻¹ (1+d) ((1+v⁻¹)/d) c := by
  have e : atPair d v (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d v X=v := eval₂_X _ _
  rw [crest,_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_pow,
    _root_.map_add,_root_.map_one,e,f,powers_sample,clear_terminals hv,darkMass,pow_succ]
  field_simp
  ring

def crests (l : Multiset Row) := (l.map crest).prod

lemma crests_sample {v : ℚ} (hv : 0 < v) {d : ℚ} (hd : 0 < d) (l : Multiset Row) :
    atPair d v (crests l) =
      ((l.map Multiset.card).map fun n => d*v^(n+1)).prod *
      darkFactors v⁻¹ (1+d) ((1+v⁻¹)/d) l := by
  rw [crests,map_multiset_prod,Multiset.map_map,
    show (atPair d v ∘ crest) =
        fun c => (d*v^(c.card+1))*darkMass v⁻¹ (1+d) ((1+v⁻¹)/d) c from
      funext (crest_sample hv hd),Multiset.prod_map_mul,Multiset.map_map]
  rfl

theorem crests_eq (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    crests (zeroRows s + zeroRows t) = crests (zeroRows u + zeroRows w) := by
  apply positive_ext
  intro d v hd hv
  have h0 := zero_lt_one.trans hv
  have he : (1+d-1)*((1+v⁻¹)/d) = 1+v⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hw := packet_weights m h
  unfold widths at hw
  rw [←Multiset.map_add,←Multiset.map_add] at hw
  rw [crests_sample h0 hd,crests_sample h0 hd,
    hw,darkFactors_eq m h hs ht _ _ _ (inv_pos.mpr h0) (by positivity) he]

end D7.State

