import D7.StateArcJoin

/-!
# Choosing a generic root

Use an algebraic closure of the rational function field in a. An
arbitrary root of b^p = ∏(a−ℓ) suffices. Any row hit by this root
must be proportional to the target, by unique recovery of the monic
terminal polynomial. This also calibrates the two correction terms.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {c d : Row}

def Arc.Generic (r : Arc K) : Prop :=
  ∃ f : Uni →+* K, Function.Injective f ∧ f X = r.a

lemma Arc.lift_row {f : Uni →+* K} (hf : f X = r.a) (c : Row) :
    f (terminalPolynomial c) = r.A c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalPolynomial,Arc.A]
  | cons i c ih =>
    rw [terminalPolynomial,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      ←terminalPolynomial,_root_.map_mul,ih,_root_.map_sub,hf,
      show (C (i:ℚ) : Uni) = i from map_natCast C _,map_natCast,
      Arc.A,Arc.A,Multiset.map_cons,Multiset.prod_cons]

lemma Arc.Generic.away (h : r.Generic) (i : ℕ) : r.a ≠ i := by
  obtain ⟨f,hf,he⟩ := h
  rw [←he,←map_natCast f i]
  intro e
  apply X_ne_C (i:ℚ)
  rw [map_natCast]
  exact hf e

lemma Arc.Generic.inj (h : r.Generic) : Function.Injective r.A := by
  obtain ⟨f,hf,he⟩ := h
  intro c d h
  rw [←Arc.lift_row he,←Arc.lift_row he] at h
  exact terminal_injective (hf h)

lemma Arc.row_pow (r : Arc K) (c : Row) (n : ℕ) : r.A (n • c) = r.A c ^ n := by
  rw [Arc.A,Multiset.map_nsmul,Multiset.prod_nsmul]
  rfl

lemma Arc.Generic.ratio (h : r.Generic) (hc : r.hit c) (hd : r.hit d) :
    d.card • c = c.card • d := by
  apply h.inj
  unfold Arc.hit at *
  rw [r.row_pow,r.row_pow,hc,hd,←pow_mul,←pow_mul,mul_comm]

lemma Arc.Generic.distinct (h : r.Generic) (hc : validRow c) (e : r.hit c) : r.b ≠ r.a := by
  intro eq
  have hz : r.hit {0} := by simp [Arc.hit,Arc.A,eq]
  have hh := h.ratio hz e
  rw [Multiset.card_singleton,one_smul] at hh
  have k : 0 ∈ c := by
    rw [←hh]
    apply Multiset.count_pos.mp
    rw [Multiset.count_nsmul]
    simpa using hc.1
  exact lt_irrefl _ (hc.2 _ k)

def Arc.cal (r : Arc K) (c : Row) (z : K) : Arc K :=
  ⟨r.a, r.b, c.sum / (c.card:K), (r.E c - c.sum) / (c.card:K) + z⟩

lemma Arc.cal_bias (r : Arc K) (c : Row) (z : K) : (r.cal c z).bias = r.bias := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp only [Arc.bias,ih]; rfl

lemma Arc.cal_E (r : Arc K) (c : Row) (z : K) (d : Row) :
    (r.cal c z).E d = r.E d := by
  rw [Arc.E,r.cal_bias]
  rfl

lemma Arc.Generic.ready [CharZero K] (h : r.Generic) (hc : validRow c)
    (e : r.hit c) (z : K) : (r.cal c z).Ready z := by
  have hn : (c.card:K) ≠ 0 := Nat.cast_ne_zero.mpr hc.1.ne'
  have hb : r.b ≠ 0 := by
    intro hb
    apply r.A_nonzero h.away c
    rw [show r.A c = _ from e,hb,zero_pow hc.1.ne']
  refine ⟨h.away,h.distinct hc e,hb,fun d hd => ?_⟩
  have p := h.ratio e hd
  have a := congrArg Multiset.sum p
  rw [Multiset.sum_nsmul,Multiset.sum_nsmul,smul_eq_mul,smul_eq_mul] at a
  have b := congrArg r.E p
  simp only [Arc.E,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul] at b
  have ha : (d.card:K)*c.sum = c.card*(d.sum:K) := by exact_mod_cast a
  have hb' : (d.card:K)*r.E c = c.card*r.E d := b
  rw [r.cal_E]
  simp only [Arc.cal]
  constructor
  · field_simp
    linear_combination ha
  field_simp
  linear_combination hb' - ha

abbrev MovingField := AlgebraicClosure (FractionRing Uni)

theorem moving_root (hc : validRow c) :
    ∃ r : Arc MovingField, r.Generic ∧ r.hit c := by
  let f := (algebraMap (FractionRing Uni) MovingField).comp
    (algebraMap Uni (FractionRing Uni))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing Uni) MovingField).injective.comp
      (IsFractionRing.injective Uni (FractionRing Uni))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (f (terminalPolynomial c)) hc.1
  refine ⟨⟨f X,b,0,0⟩,⟨f,hf,rfl⟩,?_⟩
  unfold Arc.hit
  rw [←Arc.lift_row (f:=f) rfl]
  exact hb.symm

end D7.State
