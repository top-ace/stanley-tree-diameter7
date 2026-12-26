import D7.StateRegularRecover
import D7.PrimitiveRow

/-!
# Projective zero rows from the positive star product

Identify the two centre coordinates and evaluate the star variable
at their negative. Every nonconstant rising term disappears. A fresh
linear coordinate then recovers all merged proportions, with their
multiplicities. Equal centre labels require no merger.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge N F)

def patch (a b i : ℕ) := if i=b then a else i
def dialRow (a b i : ℕ) : Bi := X+C (curve (patch a b i))
def proportion (c : Row) : Uni := C ((c.card:ℚ)⁻¹)*form curve c
def collapsed (a b : ℕ) (c : Row) := proportion (merge a b c)

lemma F_ground {R : Type} [CommRing R] (x : ℕ → R) (h : ℕ) (l : Multiset Row) :
    eval (-(x h)) (F h x l) = (l.map (form x)).prod := by
  have f (p : R[X]) : eval (-(x h)) (RowRec.transform x h p) = eval 0 p := by
    rw [RowRec.transform_apply,eval_sum,eval_eq_sum (x:=0),sum_def,sum_def]
    apply Finset.sum_congr rfl
    intro n _
    rw [eval_mul,eval_C]
    by_cases hn : n=0
    · simp [hn,RowRec.rising]
    rw [zero_pow hn,mul_zero]
    have he : eval (-(x h)) (RowRec.rising x h n) = 0 := by
      rw [RowRec.rising,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
      simp
    rw [he,mul_zero]
  rw [RowRec.F,f,RowRec.full,RowRec.product,eval_multiset_prod]
  simp [Multiset.map_map]

lemma dial_product (a b : ℕ) (c : Row) :
    form (dialRow a b) c = C (c.card:Uni)*X + C (form curve (merge a b c)) := by
  induction c using Multiset.induction_on with
  | empty => simp [form,merge]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons]
    simp only [merge,form,dialRow,patch,Multiset.map_cons,Multiset.sum_cons,map_add,
      Nat.cast_succ,map_one]
    ring

lemma dial_factor (a b : ℕ) {c : Row} (hc : 0<c.card) :
    form (dialRow a b) c = C (c.card:Uni)*(X+C (collapsed a b c)) := by
  rw [dial_product,mul_add,←map_mul,collapsed,proportion,merge,Multiset.card_map]
  have e : (c.card:Uni)*C ((c.card:ℚ)⁻¹) = 1 := by
    rw [←_root_.map_natCast C,←map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc.ne'),map_one]
  rw [←mul_assoc,e,one_mul]

def widthFactor (l : Multiset Row) : Bi :=
  ((l.map Multiset.card).map fun n : ℕ => C (n:Uni)).prod

lemma dial_all (a b : ℕ) {l : Multiset Row} (h : ∀ c ∈ l, validRow c) :
    (l.map (form (dialRow a b))).prod =
      widthFactor l * RowRec.product (l.map (collapsed a b)) := by
  have eq : l.map (form (dialRow a b)) =
      l.map (fun c => C (c.card:Uni)*(X+C (collapsed a b c))) :=
    Multiset.map_congr rfl fun c hc => dial_factor a b (h c hc).1
  rw [eq,Multiset.prod_map_mul,widthFactor,RowRec.product,Multiset.map_map,Multiset.map_map]
  rfl

lemma width_nonzero {l : Multiset Row} (h : ∀ c ∈ l, validRow c) : widthFactor l ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨n,hn,hz⟩ := Multiset.mem_map.mp e
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hn
  exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr (h c hc).1.ne') hz

variable {s t u w : Side}

theorem collapsed_rows (m : Match s t u w) (h : bothLit s t)
    (a b : ℕ) (hs : Trunk.leaves s=a ∨ Trunk.leaves s=b)
    (ht : Trunk.leaves t=a ∨ Trunk.leaves t=b) (hu : Trunk.leaves u=a ∨ Trunk.leaves u=b)
    (hw : Trunk.leaves w=a ∨ Trunk.leaves w=b) :
    (zeroRows s+zeroRows t).map (collapsed a b) =
      (zeroRows u+zeroRows w).map (collapsed a b) := by
  obtain ⟨ku,kw⟩ := (recognize m).mp h
  let x := dialRow a b
  have f (v : Side) (e : Trunk.leaves v=a ∨ Trunk.leaves v=b) :
      eval (-x a) (F (Trunk.leaves v) x (zeroRows v)) =
        ((zeroRows v).map (form x)).prod := by
    have k : x a=x (Trunk.leaves v) := by
      rcases e with e|e
      · rw [e]
      simp [x,dialRow,patch,e]
    rw [k,F_ground]
  have g := congrArg (eval (-x a)) (Hub.positive_product x m h.1 h.2 ku kw)
  rw [eval_mul,eval_mul,f s hs,f t ht,f u hu,f w hw,←Multiset.prod_add,←Multiset.map_add,
    ←Multiset.prod_add,←Multiset.map_add] at g
  have we : widthFactor (zeroRows s+zeroRows t) = widthFactor (zeroRows u+zeroRows w) := by
    have k := packet_weights m h
    unfold widths at k
    rw [widthFactor,widthFactor,Multiset.map_add,Multiset.map_add Multiset.card,k]
  rw [dial_all _ _ (valid_joint s t),dial_all _ _ (valid_joint u w),we] at g
  exact RowRec.product_injective (mul_left_cancel₀ (width_nonzero (valid_joint u w)) g)

end D7.State
