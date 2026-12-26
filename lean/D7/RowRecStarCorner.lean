import D7.RowRecStarLabel

/-!
# A single spoke and one isolate

The unrecovered part of the leading product records the isolate's
row with the head label adjoined. The first variation determines
which label was adjoined.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (widths degree leaves zeroRows)
open D7.Zero (posStars labelSum)

structure EdgePoint (s t u v : Trunk.Side) : Prop extends StarData s t u v where
  edge : (zeroRows s).card=1
  single : (zeroRows t).card=1

def oneRow (s : Trunk.Side) := (zeroRows s).sum
def spoke (s : Trunk.Side) := (oneRow s).card

variable {s t u v : Trunk.Side} {K : Type} [Field K]

lemma one_row (h : (zeroRows s).card=1) : zeroRows s={oneRow s} := by
  obtain ⟨a,e⟩ := Multiset.card_eq_one.mp h
  rw [oneRow,e,Multiset.sum_singleton]

lemma one_width (h : (zeroRows s).card=1) : widths s={spoke s} := by
  rw [widths,one_row h,Multiset.map_singleton]
  rfl

lemma spoke_positive (h : (zeroRows s).card=1) : 0<spoke s :=
  Trunk.widths_positive s _ (by rw [one_width h];simp)

lemma simple_head (b : ℕ) (c : Row) (x : ℕ → K) :
    (F b x {c}).coeff 0=x b+form x c := by
  rw [F_formula]
  have he : ({form x c}: Multiset K).esymm 1=form x c := by
    simpa [product] using (product_coeff ({form x c}:Multiset K) 0 (by simp)).symm
  simp [rising,coeff_zero_eq_eval_zero,Finset.sum_range_succ,he,add_comm]

lemma EdgePoint.fst (e : EdgePoint s t u v) : (zeroRows u).card=1 := e.count.symm.trans e.edge

lemma EdgePoint.snd (e : EdgePoint s t u v) : (zeroRows v).card=1 := e.other_count.symm.trans e.single

lemma EdgePoint.leftWidth (e : EdgePoint s t u v) : spoke s=spoke u := by
  have h := e.spokes
  rwa [one_width e.edge,one_width e.fst,Multiset.singleton_inj] at h

lemma EdgePoint.rightWidth (e : EdgePoint s t u v) : spoke t=spoke v := by
  have h := e.isolates
  rwa [one_width e.single,one_width e.snd,Multiset.singleton_inj] at h

lemma EdgePoint.other_degree (e : EdgePoint s t u v) : degree t=degree v :=
  e.head_degree (Multiset.card_pos.mp (by rw [e.single];decide))

lemma EdgePoint.neighbours (e : EdgePoint s t u v) :
    (posStars t).card=(posStars v).card :=
  e.head_count (Multiset.card_pos.mp (by rw [e.single];decide))

lemma EdgePoint.far (e : EdgePoint s t u v) : degree t=(posStars t).card+1 := by
  rw [D7.Zero.active_count,one_width e.single,Multiset.card_singleton]

lemma EdgePoint.augmented [Algebra ℚ K] (e : EdgePoint s t u v) (z : K) :
    labelSum z (oneRow t)-labelSum z (oneRow v)= -(z^leaves t-z^leaves v) := by
  have h := star_single_factor e.toOne e.edge e.fst
  rw [one_row e.single,one_row e.snd] at h
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun i : ℕ => z^i)
  have he : φ ∘ labels=fun i => z^i := funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _
  have k := congrArg (Polynomial.map φ) h
  rw [specialize_F,specialize_F,he] at k
  have a := congrArg (fun P : K[X] => P.coeff 0) k
  rw [simple_head,simple_head] at a
  change z^leaves t+labelSum z (oneRow t)=z^leaves v+labelSum z (oneRow v) at a
  linear_combination a

end D7.RowRec
