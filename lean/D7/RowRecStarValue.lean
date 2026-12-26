import D7.RowRecStarPath

/-!
# Separating the degree of the positive head

At y=1 the coordinate of a selected zero star has a zero for every
spoke. Factoring one of them suffices for the degree test. The terms
attached to the bare centre agree there by the known star degree.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (formalZ varY RatY constY posStars chosen onFactor centreSum)
open Trunk (zeroRows widths degree leaves)

abbrev HeadField := D7.Zero.LabelField

lemma formal_powers (p : ℕ) (hp : 0<p) : formalZ^p≠1 :=
  fun e => hp.ne' ((D7.Zero.independent_powers ℚ) (e.trans (pow_zero _).symm))

lemma degree_base : AtValue (1:ℚ) formalZ 1 := at_var 1

lemma at_natural (n : ℕ) : AtValue (1:ℚ) (n:HeadField) n := by
  simpa [constY] using at_literal (1:ℚ) n

lemma at_geo (p : ℕ) : AtValue (1:ℚ) (geo formalZ p) p := geo_at degree_base p

lemma head_total (s : Trunk.Side) : AtValue (1:ℚ) (centreSum formalZ 1 s)
    ((D7.Zero.neighbours s).card:ℚ) := by
  rw [D7.Zero.centre_value]
  have h := at_sum (D7.Zero.neighbours s)
    (fun a => formalZ^a.1) (fun a => (1:ℚ)^a.1) (fun a _ => degree_base.pow a.1)
  simpa [D7.Zero.typeValue,Multiset.map_const'] using h

variable {s t u v : Trunk.Side}

lemma head_difference (e : StarData s t u v) :
    AtValue (1:ℚ) (centreSum formalZ 1 s-centreSum formalZ 1 u) 0 := by
  have h := (head_total s).sub (head_total u)
  rwa [D7.Zero.neighbours_card,D7.Zero.neighbours_card,e.radius,e.spokes,sub_self] at h

lemma chosen_split (s : Trunk.Side) :
    ∃ f : HeadField, ∃ a : ℚ, chosen formalZ s=(formalZ-1)^(widths s).card*f ∧ AtValue 1 f a := by
  let T := widths s
  refine ⟨formalZ^degree s*(T.map (fun p => -geo formalZ p)).prod,
    1^degree s*(T.map (fun p : ℕ => -(p:ℚ))).prod,?_,
    (degree_base.pow _).mul (at_product _ _ _ fun p _ => (at_geo p).neg)⟩
  have h (p : ℕ) : onFactor formalZ p=(formalZ-1)*(-geo formalZ p) := by
    rw [onFactor,mul_neg,geo_identity]
    ring
  unfold chosen D7.Zero.onWeight T
  rw [funext h,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  ring

lemma pick_div (s : Trunk.Side) (k i : ℕ) (bound : i≤(zeroRows s).card) :
    ∃ f : HeadField, ∃ a : ℚ, (0:HeadField)^k*chosen formalZ s=(formalZ-1)^i*f ∧ AtValue 1 f a := by
  obtain ⟨f,a,h,e⟩ := chosen_split s
  let m := (zeroRows s).card-i
  refine ⟨0^k*(formalZ-1)^m*f,0^k*(1-1)^m*a,?_,
    (((at_zero 1).pow k).mul ((degree_base.sub (at_one 1)).pow m)).mul e⟩
  rw [h,Trunk.zero_widths]
  conv => lhs; rhs; lhs; rhs; rw [←Nat.add_sub_of_le bound]
  rw [pow_add]
  unfold m
  ring

lemma leading_vanish (hs : zeroRows s≠0) :
    AtValue (1:ℚ) (leadingPick formalZ s) 0 := by
  obtain ⟨f,a,h,e⟩ := pick_div s ((zeroRows s).card-1) 1 (Multiset.card_pos.mpr hs)
  rw [leadingPick,h,pow_one]
  simpa only [sub_self,zero_mul] using (degree_base.sub (at_one 1)).mul e

lemma slot_base_value (hs : zeroRows s≠0) (t : Trunk.Side) :
    AtValue (1:ℚ) (slotBase formalZ (formalZ^(widths s).sum) (leadingPick formalZ s)
      (widths t).card) (widths t).card := by
  have h := ((degree_base.mul (degree_base.pow (widths s).sum)).mul (at_geo (widths t).card)).add
    ((leading_vanish hs).mul (at_geo ((widths t).card+1)))
  simpa only [slotBase,one_pow,one_mul,zero_mul,add_zero] using h

theorem StarData.head_count (e : StarData s t u v) (ht : zeroRows t≠0) :
    (posStars t).card=(posStars v).card := by
  have h := degree_test formalZ e (D7.Zero.varY_ne _) formal_powers
  obtain ⟨f,a,hf,hv⟩ := pick_div s ((zeroRows s).card-1) 1 (Multiset.card_pos.mpr e.present)
  rw [leadingPick,hf,pow_one,geo_difference formalZ (posStars t).card] at h
  have z := (hv.mul (head_difference e)).add
    (((at_geo (posStars t).card).sub (at_geo (posStars v).card)).mul (slot_base_value e.present t))
  have cancel {Q : HeadField} {r : ℚ} (h : AtValue 1 Q r) (eq : (formalZ-1)*Q=0) : r=0 := by
    rw [(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr D7.Zero.formalZ_ne)] at h
    exact h.unique (at_zero _)
  have w := cancel z (by
    rw [leadingPick,hf,pow_one]
    linear_combination h)
  rw [mul_zero,zero_add] at w
  have pos : 0<(widths t).card := by rw [Trunk.zero_widths];exact Multiset.card_pos.mpr ht
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    ((mul_eq_zero.mp w).resolve_right (Nat.cast_ne_zero.mpr pos.ne')))

theorem StarData.head_degree (e : StarData s t u v) (ht : zeroRows t≠0) : degree t=degree v := by
  rw [D7.Zero.active_count,D7.Zero.active_count,e.head_count ht,e.isolates]

end D7.RowRec
