import D7.ZeroFlipExtract

/-!
# Clearing the highest coefficient with a passive side

The exponents cleared at a side depend only on the number of zero
children and the number of terminals, including all direct terminals.
Thus their joint value does not require an orientation in advance.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {b d : ℚ}

def scaleCode (d b : ℚ) (s : Trunk.Side) :=
  d^(zeroRows s).card * b^((terminals s).card+(zeroRows s).card)

def rootCode (z : ℚ) (s : Trunk.Side) := ((positive s).map fun p => z^p.1).prod

lemma terminal_exponent (s : Trunk.Side) :
    (terminals s).card = rowTotal (zeroRows s) + (packetLabels s).card := by
  rw [packet_parts,Multiset.card_add,State.dark_size]
  rfl

lemma scale_clear (d b : ℚ) (L : Multiset Row) :
    ((L.map Multiset.card).map fun n => d*b^(n+1)).prod = d^L.card*b^(rowTotal L+L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [rowTotal]
  | cons c L ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,
      rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,pow_succ,
      pow_add,pow_add,pow_add,pow_succ]
    ring

lemma selected_scale (hb : 0 < b) (hd : 0 < d) (s : Trunk.Side) :
    rootCode (1+d) s * atPair d b (activePart s) =
      scaleCode d b s * selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) s := by
  rw [activePart,rowPack,_root_.map_mul,crests_sample hb hd,scale_clear,powers_sample,
    clear_terminals hb,scaleCode,terminal_exponent,selectedMass,packet_terminals,←packetLabels,
    rootCode,darkFactors]
  unfold darkMass
  simp only [pow_add]
  ring

lemma extra_scale (hb : 0 < b) (hd : 0 < d) {r : ℕ} (hr : 0 < r) (m p : ℕ) :
    atPair d b (extraCode r m p) = b * (d^r*b^(m+p+r)) *
      ((if p=0 then ((1+b⁻¹)/d)^r else 0) + ((1+b⁻¹)/d)*(-1)^r) := by
  have e : atPair d b (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d b X=b := eval₂_X _ _
  have g : d^(r-1)=d^r/d := by rw [eq_div_iff hd.ne',←pow_succ,Nat.sub_add_cancel hr]
  have k : (1+b⁻¹)/d = (b+1)/(b*d) := by field_simp
  unfold extraCode
  split_ifs with hp
  · subst p
    simp only [_root_.map_add,_root_.map_mul,_root_.map_neg,_root_.map_one,_root_.map_pow,
      e,f,g,k,div_pow,mul_pow,pow_add,pow_succ]
    field_simp
    ring
  simp only [_root_.map_add,_root_.map_mul,_root_.map_neg,_root_.map_one,_root_.map_pow,
    _root_.map_zero,e,f,g,k,pow_add]
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma labels_passive (h : positive t = 0) : packetLabels t = direct t := by
  simp [packetLabels,packet,h]

lemma passive_scale (hb : 0 < b) (hd : 0 < d) (ht : Passive t) :
    atPair d b (passivePart t) = b * scaleCode d b t *
      (b⁻¹ * selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) t + adjustment ((1+b⁻¹)/d) t) := by
  have a := selected_scale hb hd t
  rw [rootCode,ht.empty,Multiset.map_zero,Multiset.prod_zero,one_mul,activePart,
    labels_passive ht.empty] at a
  have he : effective t = (direct t).card := by simp [effective,ht.empty]
  rw [passivePart,passiveCode,_root_.map_add,a,extra_scale hb hd ht.present,adjustment,
    ite_eq_left ht.empty,he,scaleCode,terminal_exponent,labels_passive ht.empty]
  field_simp

lemma coupled_sample (hb : 0 < b) (hd : 0 < d) (hs : positive s ≠ 0) (ht : Passive t) :
    rootCode (1+d) s * atPair d b (coupledCode s t) =
      b * (scaleCode d b s * scaleCode d b t) *
        testMass b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [coupledCode,_root_.map_mul,←mul_assoc,selected_scale hb hd,passive_scale hb hd ht,
    testMass,clean_lit hs _]
  ring

end D7.Zero
