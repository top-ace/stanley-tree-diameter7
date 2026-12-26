import D7.StateSizeSample

/-!
# Reading exactly the negative marker roots

The selected product at a width has one negative root for every
row of that width. Scalar units, powers of the marker, and linear
factors with nonnegative roots are immaterial.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

def Reads (f : ℚ → ℚ) (a : Multiset ℚ) : Prop :=
  ∃ (k : ℚ) (b : Multiset ℚ), k ≠ 0 ∧ b.filter (fun q => 0<q) = a ∧
    ∀ w, f w = k*eval w (RowRec.product b)

variable {f g : ℚ → ℚ} {a b : Multiset ℚ}

lemma Reads.mul (h : Reads f a) (k : Reads g b) : Reads (fun w => f w*g w) (a+b) := by
  obtain ⟨x,l,hx,hl,he⟩ := h
  obtain ⟨y,m,hy,hm,hg⟩ := k
  refine ⟨x*y,l+m,mul_ne_zero hx hy,by rw [Multiset.filter_add,hl,hm],fun w => ?_⟩
  dsimp only
  rw [he,hg,RowRec.product_add,eval_mul]
  ring

lemma Reads.change (h : Reads f a) (e : ∀ w, f w=g w) : Reads g a := funext e ▸ h

lemma Reads.equal (h : Reads f a) (k : Reads g b) (e : ∀ w, f w=g w) : a=b := by
  obtain ⟨x,l,hx,hl,he⟩ := h
  obtain ⟨y,m,hy,hm,hg⟩ := k
  have i : C x*RowRec.product l = C y*RowRec.product m := by
    apply Polynomial.funext
    intro w
    rw [eval_mul,eval_mul,eval_C,eval_C,←he,←hg,e]
  have j := (associated_unit_mul_left (RowRec.product l) (C x)
    ((isUnit_iff_ne_zero.mpr hx).map C)).symm
  rw [i] at j
  have eq := RowRec.product_injective (eq_of_monic_of_associated
    (RowRec.product_monic l) (RowRec.product_monic m)
    (j.trans (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hy).map C))))
  rw [←hl,eq,hm]

lemma reads_fixed {x : ℚ} (h : x ≠ 0) : Reads (fun _ => x) 0 :=
  ⟨x,0,h,by simp,fun _ => by simp [RowRec.product]⟩

lemma reads_rise {x : ℚ} (h : 0 < x) : Reads (fun w => w+x) {x} :=
  ⟨1,{x},one_ne_zero,by simp [h],fun _ => by simp [RowRec.product]⟩

lemma reads_linear {x y : ℚ} (h : 0<x) (i : 0≤y) : Reads (fun w => x*w-y) 0 := by
  have k : -y/x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr i) h.le
  refine ⟨x,{-y/x},h.ne',by simpa using k,fun w => ?_⟩
  simp [RowRec.product]
  field_simp
  ring

lemma reads_power (n : ℕ) : Reads (fun w => w^n) 0 :=
  ⟨1,Multiset.replicate n 0,one_ne_zero,by simp [Multiset.mem_replicate],fun _ => by simp [RowRec.product]⟩

def payload (p : ℕ) (l : ℚ) (A : Multiset Row) := (group A p).map (cutLoss l)

lemma payload_add (p : ℕ) (l : ℚ) (A B : Multiset Row) :
    payload p l (A+B) = payload p l A + payload p l B := by
  simp [payload,group]

variable {p : ℕ} {l : ℚ} {s : Side}

lemma reads_pieces (p : ℕ) {A : Multiset Row} (h : ∀ c ∈ A, 0<cutLoss l c) :
    Reads (fun w => (A.map (piece p l w)).prod) (payload p l A) := by
  induction A using Multiset.induction_on with
  | empty => simpa [payload,group] using reads_fixed (x:=1) one_ne_zero
  | cons c A ih =>
    have k := ih fun d hd => h d (Multiset.mem_cons_of_mem hd)
    have g := h c (Multiset.mem_cons_self _ _)
    have e : Reads (fun w => piece p l w c) (payload p l {c}) := by
      rw [payload,group,show ({c} : Multiset Row) = c ::ₘ 0 from rfl,Multiset.filter_cons]
      rcases lt_trichotomy c.card p with i|i|i
      · simpa [piece,i,i.ne'] using reads_fixed g.ne'
      · simpa [piece,i] using reads_rise g
      simpa [piece,i.ne',i.not_gt,i.ne] using reads_power 1
    have eq : payload p l {c}+payload p l A=payload p l (c ::ₘ A) := by
      rw [←payload_add,Multiset.singleton_add]
    simpa only [Multiset.map_cons,Multiset.prod_cons,←eq] using e.mul k

lemma reads_selected (p : ℕ) (h : rich l s) :
    Reads (fun w => visibleR p l w s) (payload p l (zeroRows s)) := by
  simpa only [visibleR,zero_add] using
    (reads_fixed h.positive.ne').mul (reads_pieces p h.2.2.2.1)

lemma reads_short (h : rich l s) (i : ¬tall p s) :
    Reads (fun w => visibleR p l w s-visibleL p l w s) (payload p l (zeroRows s)) :=
  (reads_selected p h).change fun _ => by rw [visibleL,ite_eq_right i,sub_zero]

end D7.State
