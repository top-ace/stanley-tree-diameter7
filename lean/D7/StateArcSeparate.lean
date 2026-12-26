import D7.StateArcFresh

/-!
# Independence and unequal centre shares

For independent parameters a normalized row equality forces equality
of two monic polynomials. Equality of the exchanged centre shares
would identify a full-degree polynomial with a difference of monic
polynomials of the same degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L} {c : Row}
  {p : Tag} {s t u w : Side} (f : Fresh K y)

lemma Fresh.distinct [CharZero K] (hx : x.Generic) (a : x.hit c) (b : y.hit c)
    (hc : validRow c) (d : Row) (n : ℕ)
    (h : (f.lift x).A d * y.b^n = y.A d * (f.lift x).b^n) :
    d.card = n ∧ d.card • c = c.card • d := by
  have q : C (x.A d ^ c.card) * axes K (n • c) =
      axes K (c.card • d) * C (x.A c ^ n) := by
    apply f.inj
    rw [_root_.map_mul,_root_.map_mul,f.constant,f.constant,f.read,f.read,
      Arc.row_pow,Arc.row_pow,show y.A c = _ from b,show x.A c = _ from a,
      _root_.map_pow,_root_.map_pow,←f.lift_A,_root_.map_pow,←pow_mul,
      ←pow_mul,mul_comm c.card n,pow_mul,pow_mul,←mul_pow,←mul_pow]
    exact congrArg (fun z => z^c.card) h
  have hr := congrArg Polynomial.leadingCoeff q
  simp only [leadingCoeff_mul,leadingCoeff_C,(axes_monic _ _).leadingCoeff,
    one_mul,mul_one] at hr
  rw [hr,mul_comm (axes K _)] at q
  have e := axes_inj K (mul_left_cancel₀ (C_ne_zero.mpr
    (pow_ne_zero n (x.A_nonzero hx.away _))) q)
  have m := congrArg Multiset.card e
  rw [Multiset.card_nsmul,Multiset.card_nsmul,mul_comm n] at m
  have hn := Nat.eq_of_mul_eq_mul_left hc.1 m
  exact ⟨hn.symm,by rw [hn] at e; exact e⟩

lemma Fresh.cross [CharZero K] (hx : x.Generic) (a : x.hit c) (b : y.hit c)
    (hc : validRow c) : Cross (f.lift x) y c :=
  ⟨hc,f.lift_generic hx,f.generic,f.lift_hit a,b,f.distinct hx a b hc⟩

def leafColumn (s : Side) := (positive s).map Prod.fst

lemma push_zero (y : Arc K) (s : Side) : y.push 0 s = y.A (leafColumn s) := by
  simp [Arc.push,Arc.A,leafColumn,Multiset.map_map]

lemma monic_gap (K : Type) [Field K] {c d : Row} (e : c.card = d.card)
    (hn : axes K c-axes K d ≠ 0) : (axes K c-axes K d).natDegree < c.card := by
  have g : (axes K c).degree = (axes K d).degree := by
    rw [degree_eq_natDegree (axes_monic _ _).ne_zero,
      degree_eq_natDegree (axes_monic _ _).ne_zero,axes_degree,axes_degree,e]
  have h := natDegree_lt_natDegree hn (degree_sub_lt_left g (axes_monic _ _).ne_zero
    ((axes_monic _ _).leadingCoeff.trans (axes_monic _ _).leadingCoeff.symm))
  rwa [axes_degree] at h

lemma Fresh.lower (a : K) (ha : a ≠ 0) (b : y.hit c) (hc : validRow c)
    (v : (positive s).card = (positive u).card)
    (e : y.A (leafColumn s)-y.A (leafColumn u) = f.up a * y.cost s)
    (ne : y.A (leafColumn s)-y.A (leafColumn u) ≠ 0) : False := by
  let P := axes K (leafColumn s)-axes K (leafColumn u)
  have t : f.poly P = y.A (leafColumn s)-y.A (leafColumn u) := by
    unfold P
    rw [_root_.map_sub,f.read,f.read]
  have hp : P ≠ 0 := fun h => ne (by rw [←t,h,map_zero])
  have hn := monic_gap K (by simpa only [leafColumn,Multiset.card_map] using v) hp
  change P.natDegree < (leafColumn s).card at hn
  rw [show (leafColumn s).card = (positive s).card from Multiset.card_map _ _] at hn
  have hg : y.A (direct s) ≠ 0 := by
    rw [←f.read]
    exact fun h => (axes_monic K _).ne_zero (f.inj (h.trans (map_zero _).symm))
  have k : (P * axes K (direct s))^c.card = C (a^c.card) * axes K (effective s • c) := by
    apply f.inj
    rw [_root_.map_pow,_root_.map_mul,t,e,f.read,_root_.map_mul,f.constant,f.read,
      Arc.row_pow,show y.A c = _ from b,_root_.map_pow,Arc.cost,mul_assoc,
      div_mul_cancel₀ _ hg,mul_pow,←pow_mul,←pow_mul,mul_comm (effective s)]
  have i := congrArg Polynomial.natDegree k
  rw [natDegree_pow,natDegree_mul hp (axes_monic _ _).ne_zero,axes_degree,
    natDegree_C_mul (pow_ne_zero _ ha),axes_degree,Multiset.card_nsmul,mul_comm (effective s)] at i
  have m := Nat.eq_of_mul_eq_mul_left hc.1 i
  unfold effective at m
  omega

lemma normal_gaps {a b A B : L} (ha : a ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : a/A=b/B) : A-B = ((a-b)/a)*A := by
  field_simp at h ⊢
  linear_combination -h

lemma Fresh.unequal [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    transferCost (f.lift x) y s ≠ transferCost (f.lift x) y u := by
  intro e
  let b := (x.cost s-x.cost u)/x.cost s
  have h : x.cost s ≠ 0 := hx.cost m.change.valid a _
  have hb : b ≠ 0 := by
    have i : (f.lift x).cost s ≠ (f.lift x).cost u := m.cost_ne k.first k.left
    rw [f.lift_cost,f.lift_cost] at i
    exact div_ne_zero (sub_ne_zero.mpr (fun he => i (congrArg f.up he))) h
  have eq := m.diff k.other k.right 0
  rw [push_zero,push_zero] at eq
  apply f.lower b hb k.right k.valid m.card.1
  · unfold b
    rw [eq,map_div₀,_root_.map_sub,←f.lift_cost,←f.lift_cost]
    exact normal_gaps (k.cost_left s) (k.cost_right s) (k.cost_right u) e
  rw [eq]
  exact sub_ne_zero.mpr (m.cost_ne k.other k.right)

end D7.State
