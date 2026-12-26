import D7.ZeroStarActive
import D7.ZeroStarExclude

/-!
# The positive centre has only zero children

The common terminal and positive-child product cancels directly.
Real-root exclusion separates the remaining ordinary crests from the
corrected opposite factor. The latter has a known additive term.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma crest_with_marked {A B U V : Multiset Row} {b : ℕ}
    (ha : ∀ c ∈ A, validRow c) (hu : ∀ c ∈ U, validRow c)
    (hv : ∀ c ∈ V, validRow c) (hb : b≠0)
    (he : crests A*markedPack b B=crests U*markedPack b V) : A≤U := by
  induction A using Multiset.induction_on generalizing U with
  | empty => exact Multiset.zero_le _
  | cons c A ih =>
    have h := ha c (Multiset.mem_cons_self ..)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests U*markedPack b V := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
      exact dvd_mul_right _ _
    have hm := crest_hit h hu ((p.dvd_or_dvd hd).resolve_right (crest_not_marked h hv hb))
    obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    exact Multiset.cons_le_cons c (ih (fun i hi => ha i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hu i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ p.ne_zero he))

def markedTest (x z a : ℚ) (s t : Trunk.Side) :=
  darkFactors x z a (zeroRows s) *
    (a^(zeroRows t).card + x*z^leaves t*darkFactors x z a (zeroRows t))

lemma marked_scale {b d : ℚ} (hd : 0<d) (hb : 0<b) (t : Trunk.Side) :
    atPair d b (markedPack (leaves t) (zeroRows t)) =
      b*(d^(zeroRows t).card*b^(rowTotal (zeroRows t)+(zeroRows t).card)) *
        (((1+b⁻¹)/d)^(zeroRows t).card +
          b⁻¹*(1+d)^leaves t*darkFactors b⁻¹ (1+d) ((1+b⁻¹)/d) (zeroRows t)) := by
  have e : atPair d b (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d b X=b := eval₂_X _ _
  have k : (1+b⁻¹)/d = (b+1)/(b*d) := by field_simp
  rw [markedPack,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_add,_root_.map_one,e,
    crests_sample hb hd,scale_clear,_root_.map_mul,_root_.map_pow,f,_root_.map_pow,
    _root_.map_add,f,_root_.map_one,k,div_pow,mul_pow,pow_add,pow_add,pow_succ]
  field_simp
  ring

lemma marked_sample {b d : ℚ} (hd : 0<d) (hb : 0<b) (s t : Trunk.Side) :
    atPair d b (crests (zeroRows s)*markedPack (leaves t) (zeroRows t)) =
      (d^(zeroRows s).card*b^(rowTotal (zeroRows s)+(zeroRows s).card)) *
        (b*(d^(zeroRows t).card*b^(rowTotal (zeroRows t)+(zeroRows t).card))) *
          markedTest b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [_root_.map_mul,marked_scale hd hb,crests_sample hb hd,scale_clear,markedTest]
  ring

lemma marked_read (ht : effective t=0) (x z a : ℚ) :
    singleTest x z a s t =
      ((((litKinds s).map fun p => z^p.2).prod * terminalProd x z (packetLabels s)) *
        markedTest x z a s t) := by
  obtain ⟨p,d⟩ := effective_zero ht
  rw [singleTest,singleCorrection,ite_eq_left ht,selectedMass,packet_terminals,selectedMass,
    packet_terminals,←packetLabels,←packetLabels,labels_passive p,d,p,markedTest,litKinds,
    Multiset.map_map]
  unfold darkFactors darkMass
  simp only [Multiset.map_zero,Multiset.prod_zero,terminalProd,mul_one,one_mul,
    Function.comp_def,childType]
  ring

theorem Spoked.marked (e : Spoked s t u v) (hp : positive s≠0) (ht : effective t=0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have hv := e.right_empty ht
  have hc : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  have r : packetLabels s=packetLabels u := by
    have k := e.packets
    obtain ⟨p,d⟩ := effective_zero ht
    obtain ⟨p',d'⟩ := effective_zero hv
    rw [labels_passive p,labels_passive p',d,d',add_zero,add_zero] at k
    exact k
  have m : rowTotal (zeroRows s)=rowTotal (zeroRows u) := congrArg Multiset.sum e.spokes
  have n : rowTotal (zeroRows t)=rowTotal (zeroRows v) := congrArg Multiset.sum e.isolates
  have eq : crests (zeroRows s)*markedPack (leaves t) (zeroRows t) =
      crests (zeroRows u)*markedPack (leaves v) (zeroRows v) := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have ha : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have k := e.test hp _ _ _ (inv_ne_zero h0.ne') ha
    rw [marked_read ht,marked_read hv,r,e.passive_inner ht] at k
    have p : 0<((litKinds u).map fun p => (1+d)^p.2).prod :=
      rational_prod_pos _ _ (by intros;positivity)
    have l := mul_left_cancel₀ (mul_pos p (terminal_positive b⁻¹ (1+d)
      (inv_pos.mpr h0) (by positivity) (packetLabels u))).ne' k
    rw [marked_sample hd h0,marked_sample hd h0,l,e.count,e.other_count,m,n]
  rw [hc] at eq
  have h (w : Trunk.Side) : ∀ c ∈ zeroRows w, validRow c := fun _ h => valid_zero h
  have a := le_antisymm (crest_with_marked (h s) (h u) (h v) e.lit' eq)
    (crest_with_marked (h u) (h s) (h t) e.lit' eq.symm)
  rw [a] at eq
  have k := mul_left_cancel₀ (crests_monic _).ne_zero eq
  rw [markedPack,markedPack,n,e.other_count] at k
  have hz : (1+C X : Bi)≠0 := by
    intro he
    have f := congrArg (atPair 1 1) he
    have l : atPair 1 1 (C X)=1 := (eval₂_C _ _).trans (show evalRingHom 1 X=1 from eval_X)
    rw [_root_.map_add,_root_.map_one,l,_root_.map_zero] at f
    norm_num at f
  have hq := mul_left_cancel₀ (pow_ne_zero _ hz) (add_right_cancel k)
  have l := congrArg (fun p => p * RowRec.product (0 : Multiset Uni)) hq
  exact ⟨a,le_antisymm (crest_compare_linear _ _ (h t) (h v) l)
    (crest_compare_linear _ _ (h v) (h t) l.symm)⟩

end D7.Zero
