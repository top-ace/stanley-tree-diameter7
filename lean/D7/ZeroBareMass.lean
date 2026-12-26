import D7.ZeroSoloRecover

/-!
# The highest coefficient before recognizing either centre weight

At two zero centres one may remove exactly the zero-labelled types
from the interior table. This fixes the list of all positive child
types and the total count of zero children. The proof applies to a
single star as well as a double star.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

structure BareMatch (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  first : BarePair s t
  second : BarePair u v

variable {s t u v : Trunk.Side}

lemma bare_interior {s t : Trunk.Side} (a : BarePair s t) :
    ((inner s t).filter fun p => p.2 ≠ 0) = (positive s+positive t).map childType := by
  rw [inner,Multiset.filter_add,allChildren,Multiset.map_add,Multiset.filter_add,
    Trunk.positive_types,Trunk.positive_types,Multiset.map_add]
  simp [centres,centreType,a.1,a.2]

lemma BareMatch.roots (m : BareMatch s t u v) :
    (positive s+positive t).map childType=(positive u+positive v).map childType := by
  rw [←bare_interior m.first,←bare_interior m.second,m.compare.interior]

lemma BareMatch.count (m : BareMatch s t u v) : countBright s t = countBright u v := by
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using congrArg Multiset.card m.roots

lemma BareMatch.dark (m : BareMatch s t u v) :
    (zeroRows s).card+(zeroRows t).card = (zeroRows u).card+(zeroRows v).card := by
  have e := m.compare.count
  have h := m.count
  simp only [allChildren,Multiset.card_add,child_profile,zero_widths] at e
  unfold countBright at h
  omega

lemma BareMatch.flip (m : BareMatch s t u v) : BareMatch t s v u :=
  ⟨exchange_left (exchange_right m.compare),m.first.symm,m.second.symm⟩

lemma BareMatch.symm (m : BareMatch s t u v) : BareMatch u v s t :=
  ⟨m.compare.symm,m.second,m.first⟩

lemma BareMatch.reversed (m : BareMatch s t u v) (h : 0 < countBright s t)
    (x z a r : ℚ) (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    barPair x z (a*(1-z*r)) r s t = barPair x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := m.compare.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  apply mul_left_cancel₀ hr
  rw [←hg,bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) m.first h,
    bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) m.second (h.trans_eq m.count),
    exponent_total m.compare,k]

lemma BareMatch.high (m : BareMatch s t u v) (h : 0 < countBright s t)
    (x z a : ℚ) (ha : (z-1)*a=1+x) :
    barPair x z a 0 s t = barPair x z a 0 u v := by
  have k : barPair (C x) (C z) (C a*(1-C z*X)) X s t =
      barPair (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [pair_evaluation,pair_evaluation]
    exact m.reversed h _ _ _ _ ha hr.ne'
  simpa only [pair_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

lemma BareMatch.mass_pair (m : BareMatch s t u v) (h : 2 ≤ countBright s t) :
    MassPair s t u v := by
  refine ⟨m.compare,m.dark,m.roots,?_⟩
  intro x z a hx ha
  have k := m.high (by omega) x z a ha
  rw [mass_limit _ _ _ m.first h,mass_limit _ _ _ m.second (h.trans_eq m.count),m.count] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

lemma BareMatch.clean (m : BareMatch s t u v) (h : 2 ≤ countBright s t) (a : CleanPair s t) :
    CleanPair u v := by
  have k : sampleMass s t = sampleMass u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0 < x at hx
    change eval x _ = eval x _
    rw [mass_sample,mass_sample]
    exact (m.mass_pair h).mass _ _ _ hx.ne' (by ring)
  have q := congrArg (eval 0) k
  simp only [mass_sample,add_zero,mul_one] at q
  apply clean_converse (h.trans_eq m.count)
  rw [←q,testMass,a.1 _,a.2 _]
  ring

end D7.Zero
