import D7.ZeroFlipCheck

/-!
# Removing the terminal labels in a double-centre leading coefficient

At a clean pair the product has three kinds of factors. The labels of
positive children contribute a known power of z. The remaining ordinary
terminal factors and zero-row factors can be distinguished by degree.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def packetLabels (s : Trunk.Side) : Row := ((packet s).map Prod.snd).sum

lemma packet_parts (s : Trunk.Side) : terminals s = (zeroRows s).sum + packetLabels s := by
  rw [terminals,tip_split,packetLabels,packet,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map]
  simp only [Function.comp_def]
  ac_rfl

lemma packet_labels_card (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    (packetLabels s + packetLabels t).card = (packetLabels u + packetLabels v).card := by
  have k := congrArg Multiset.card m.tips
  simp only [packet_parts,Multiset.card_add,State.dark_size,e.sizesA,e.sizesB] at k
  rw [Multiset.card_add,Multiset.card_add]
  omega

lemma terminal_join (x z : ℚ) (l k : Row) :
    terminalProd x z (l+k) = terminalProd x z l * terminalProd x z k := by
  simp [terminalProd]

lemma packet_terminals (x z : ℚ) (l : Multiset Tag) :
    ((l.map fun p => terminalProd x z p.2).prod) = terminalProd x z ((l.map Prod.snd).sum) := by
  induction l using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ih,terminal_join]

lemma selected_joint (x z a : ℚ) (s t : Trunk.Side) :
    selectedMass x z a s * selectedMass x z a t =
      (((positive s+positive t).map fun p => z^p.1).prod) *
        (darkFactors x z a (zeroRows s+zeroRows t) *
          terminalProd x z (packetLabels s+packetLabels t)) := by
  simp only [selectedMass,packet_terminals,terminal_join,packetLabels,darkFactors,
    Multiset.map_add,Multiset.prod_add]
  unfold darkMass
  ring

lemma clean_terms (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t)
    (x z a : ℚ) (hx : 0 < x) (hz : 0 < z) (ha : (z-1)*a=1+x) :
    darkFactors x z a (zeroRows s+zeroRows t) * terminalProd x z (packetLabels s+packetLabels t) =
      darkFactors x z a (zeroRows u+zeroRows v) * terminalProd x z (packetLabels u+packetLabels v) := by
  have hk := clean_transfer m e h hp
  have k := mass_equation m e h _ _ _ hx.ne' ha
  have hl := congrArg (fun l => (l.map fun p => z^p.2).prod) (m.positive_types (aligned_centres e))
  simp only [Multiset.map_map,Function.comp_def,childType] at hl
  simp only [testMass,hp.1 _,hp.2 _,hk.1 _,hk.2 _,mul_zero,zero_mul,add_zero,selected_joint,hl] at k
  exact mul_left_cancel₀ (rational_prod_pos _ _ (by intros; positivity)).ne' (mul_left_cancel₀ hx.ne' k)

def codeTerms (s t : Trunk.Side) :=
  crests (zeroRows s+zeroRows t) * RowRec.product (powers (packetLabels s+packetLabels t))

theorem clean_code (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) :
    codeTerms s t = codeTerms u v := by
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have eq := clean_terms m e h hp _ _ _ (inv_pos.mpr h0) (by positivity) he
  have hw := congrArg₂ (·+·) e.sizesA e.sizesB
  unfold widths at hw
  rw [←Multiset.map_add,←Multiset.map_add] at hw
  rw [codeTerms,codeTerms,_root_.map_mul,_root_.map_mul,crests_sample h0 hd,crests_sample h0 hd,
    powers_sample,powers_sample,clear_terminals h0,clear_terminals h0,hw,packet_labels_card m e,
    mul_mul_mul_comm,mul_mul_mul_comm _ (darkFactors _ _ _ (zeroRows u+zeroRows v)),eq]

end D7.Zero
