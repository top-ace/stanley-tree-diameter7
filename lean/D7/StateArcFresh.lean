import D7.StateArcPair

/-!
# An indeterminate over the first coefficient field

The second parameter is free even over the algebraic closure used
for the first root. All coefficient comparisons below take place in
the polynomial ring of that second parameter.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L]

def rootForm (l : Multiset K) := (l.map fun a => X-C a).prod

lemma rootForm_inj : Function.Injective (rootForm (K:=K)) := by
  intro c d h
  simpa only [rootForm,roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots h

lemma rootForm_cons (a : K) (l : Multiset K) :
    rootForm (a ::ₘ l) = (X-C a)*rootForm l := by simp [rootForm]

lemma rootForm_mul (n : ℕ) (l : Multiset K) : rootForm (n • l) = rootForm l ^ n := by
  rw [rootForm,Multiset.map_nsmul,Multiset.prod_nsmul]
  rfl

def axes (K : Type) [Field K] (l : Row) : K[X] := rootForm (l.map Nat.cast)

lemma axes_monic (K : Type) [Field K] (l : Row) : (axes K l).Monic :=
  monic_multisetProd_X_sub_C _

lemma axes_degree (K : Type) [Field K] (l : Row) : (axes K l).natDegree = l.card := by
  rw [axes,rootForm,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma axes_add (K : Type) [Field K] (l m : Row) :
    axes K (l+m) = axes K l*axes K m := by simp [axes,rootForm]

lemma axes_nsmul (K : Type) [Field K] (n : ℕ) (l : Row) :
    axes K (n • l) = axes K l^n := by rw [axes,Multiset.map_nsmul,rootForm_mul,axes]

lemma axes_inj (K : Type) [Field K] [CharZero K] : Function.Injective (axes K) := by
  intro c d e
  exact Multiset.map_injective Nat.cast_injective (rootForm_inj e)

structure Fresh (K : Type) [Field K] (y : Arc L) where
  poly : K[X] →+* L
  inj : Function.Injective poly
  axis : poly X = y.a

variable {y : Arc L} (f : Fresh K y)

def Fresh.up : K →+* L := f.poly.comp C
def Fresh.lift (x : Arc K) : Arc L := ⟨f.up x.a,f.up x.b,0,0⟩

lemma Fresh.constant (a : K) : f.poly (C a) = f.up a := rfl

lemma Fresh.read (c : Row) : f.poly (axes K c) = y.A c := by
  induction c using Multiset.induction_on with
  | empty => simp [axes,rootForm,Arc.A]
  | cons i c ih =>
    rw [axes,Multiset.map_cons,rootForm_cons,←axes,_root_.map_mul,ih,
      _root_.map_sub,f.axis,f.constant,_root_.map_natCast]
    simp [Arc.A]

lemma Fresh.lift_A (x : Arc K) (c : Row) : (f.lift x).A c = f.up (x.A c) := by
  induction c using Multiset.induction_on with
  | empty => simp [Arc.A]
  | cons i c ih =>
    unfold Arc.A at *
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      _root_.map_mul,_root_.map_sub,_root_.map_natCast]
    rfl

lemma Fresh.lift_cost (x : Arc K) (s : Side) : (f.lift x).cost s = f.up (x.cost s) := by
  rw [Arc.cost,Arc.cost,map_div₀,_root_.map_pow,f.lift_A]
  rfl

lemma Fresh.lift_push (x : Arc K) (z : K) (s : Side) :
    (f.lift x).push (f.up z) s = f.up (x.push z s) := by
  unfold Arc.push
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      _root_.map_mul,_root_.map_sub,_root_.map_sub,_root_.map_mul,
      _root_.map_natCast,_root_.map_natCast]
    rfl

lemma Fresh.lift_generic {x : Arc K} (h : x.Generic) : (f.lift x).Generic := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨f.up.comp g,f.up.injective.comp hg,by rw [RingHom.comp_apply,he]; rfl⟩

lemma Fresh.lift_hit {x : Arc K} {c : Row} (h : x.hit c) : (f.lift x).hit c := by
  unfold Arc.hit at *
  rw [f.lift_A,h,_root_.map_pow]
  rfl

include f in
lemma Fresh.generic [CharZero K] : y.Generic := by
  let g := algebraMap ℚ K
  refine ⟨f.poly.comp (mapRingHom g),f.inj.comp (map_injective g g.injective),?_⟩
  change f.poly (Polynomial.map g X) = _
  rw [map_X,f.axis]

abbrev NextField (K : Type) [Field K] := AlgebraicClosure (FractionRing K[X])

lemma fresh_root (K : Type) [Field K] {c : Row} (h : validRow c) :
    ∃ y : Arc (NextField K), Nonempty (Fresh K y) ∧ y.hit c := by
  let g := (algebraMap (FractionRing K[X]) (NextField K)).comp
    (algebraMap K[X] (FractionRing K[X]))
  have hg : Function.Injective g :=
    (algebraMap (FractionRing K[X]) (NextField K)).injective.comp
      (IsFractionRing.injective K[X] (FractionRing K[X]))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g (axes K c)) h.1
  let y : Arc (NextField K) := ⟨g X,b,0,0⟩
  let f : Fresh K y := ⟨g,hg,rfl⟩
  exact ⟨y,⟨f⟩,(f.read c).symm.trans hb.symm⟩

end D7.State
